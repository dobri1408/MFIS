#include <algorithm>
#include <cmath>
#include <deque>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr int INF = 10000;

using Context = std::map<std::string, int>;
using Params = std::map<std::string, int>;

struct CounterRequirement {
    std::string variable;
    std::string initializer_transition;
    std::string updater_transition;
    int required_updates = 0;
};

// Expr is the generic representation of a value used in guards and assignments.
// It can be a constant, a context variable, an input parameter, or a computed value.
struct Expr {
    enum class Kind { Const, Context, Param, Call };

    Kind kind;
    int const_value = 0;
    std::string key;
    std::function<int(const Context&, const Params&)> fn;
    std::vector<std::string> refs_context;
    std::vector<std::string> refs_params;

    int eval(const Context& context, const Params& params) const {
        switch (kind) {
            case Kind::Const:
                return const_value;
            case Kind::Context: {
                auto it = context.find(key);
                if (it == context.end()) {
                    throw std::runtime_error("Missing context key: " + key);
                }
                return it->second;
            }
            case Kind::Param: {
                auto it = params.find(key);
                if (it == params.end()) {
                    throw std::runtime_error("Missing param key: " + key);
                }
                return it->second;
            }
            case Kind::Call:
                return fn(context, params);
        }
        throw std::runtime_error("Unsupported expression kind");
    }
};

Expr constant(int value) {
    Expr expr;
    expr.kind = Expr::Kind::Const;
    expr.const_value = value;
    return expr;
}

Expr ctx(const std::string& name) {
    Expr expr;
    expr.kind = Expr::Kind::Context;
    expr.key = name;
    expr.refs_context = {name};
    return expr;
}

Expr param(const std::string& name) {
    Expr expr;
    expr.kind = Expr::Kind::Param;
    expr.key = name;
    expr.refs_params = {name};
    return expr;
}

Expr call_expr(
    std::function<int(const Context&, const Params&)> fn,
    std::vector<std::string> refs_context = {},
    std::vector<std::string> refs_params = {}
) {
    Expr expr;
    expr.kind = Expr::Kind::Call;
    expr.fn = std::move(fn);
    expr.refs_context = std::move(refs_context);
    expr.refs_params = std::move(refs_params);
    return expr;
}

std::vector<std::string> merge_unique(const std::vector<std::string>& a, const std::vector<std::string>& b) {
    std::vector<std::string> merged = a;
    for (const auto& value : b) {
        if (std::find(merged.begin(), merged.end(), value) == merged.end()) {
            merged.push_back(value);
        }
    }
    return merged;
}

struct Clause {
    Expr left;
    std::string op;
    Expr right;

    std::vector<std::string> refs_context() const {
        return merge_unique(left.refs_context, right.refs_context);
    }

    bool eval(const Context& context, const Params& params) const {
        int lhs = left.eval(context, params);
        int rhs = right.eval(context, params);
        if (op == "==") return lhs == rhs;
        if (op == "!=") return lhs != rhs;
        if (op == "<") return lhs < rhs;
        if (op == "<=") return lhs <= rhs;
        if (op == ">") return lhs > rhs;
        if (op == ">=") return lhs >= rhs;
        throw std::runtime_error("Unsupported clause operator: " + op);
    }
};

Clause clause(const Expr& left, const std::string& op, const Expr& right) {
    return Clause{left, op, right};
}

using GuardTerm = std::vector<Clause>;

struct GuardExpr {
    std::vector<GuardTerm> groups;

    GuardExpr() = default;

    GuardExpr(std::initializer_list<Clause> clauses) {
        if (!clauses.size()) return;
        groups.emplace_back(clauses);
    }

    bool empty() const {
        return groups.empty();
    }
};

GuardTerm guard_term(std::initializer_list<Clause> clauses) {
    return GuardTerm(clauses);
}

GuardExpr guard_or(std::initializer_list<GuardTerm> groups) {
    GuardExpr expr;
    expr.groups.assign(groups.begin(), groups.end());
    return expr;
}

enum class GuardKind { GPV, GVV, GVC, GPC, GPP, UNKNOWN };

GuardKind classify_guard(const Clause& clause) {
    bool left_ctx = !clause.left.refs_context.empty();
    bool right_ctx = !clause.right.refs_context.empty();
    bool left_param = !clause.left.refs_params.empty();
    bool right_param = !clause.right.refs_params.empty();

    if ((left_param || right_param) && (left_ctx || right_ctx)) return GuardKind::GPV;
    if (!left_param && !right_param && (left_ctx || right_ctx)) {
        bool has_const_side = clause.left.kind == Expr::Kind::Const || clause.right.kind == Expr::Kind::Const;
        return has_const_side ? GuardKind::GVC : GuardKind::GVV;
    }
    if ((left_param || right_param) && !left_ctx && !right_ctx) {
        bool has_const_side = clause.left.kind == Expr::Kind::Const || clause.right.kind == Expr::Kind::Const;
        return has_const_side ? GuardKind::GPC : GuardKind::GPP;
    }
    return GuardKind::UNKNOWN;
}

std::string operator_bucket(const std::string& op) {
    if (op == "==") return "=";
    if (op == "!=") return "!=";
    if (op == "<" || op == ">") return "<>";
    if (op == "<=" || op == ">=") return "<=>=";
    return op;
}

bool clauses_oppose(const Clause& a, const Clause& b) {
    if (a.left.refs_context != b.left.refs_context) return false;
    if (a.right.refs_context != b.right.refs_context) return false;
    if (a.left.refs_params != b.left.refs_params) return false;
    if (a.right.refs_params != b.right.refs_params) return false;
    if (a.left.kind != b.left.kind || a.right.kind != b.right.kind) return false;
    if (a.left.key != b.left.key || a.right.key != b.right.key) return false;
    if (a.left.const_value != b.left.const_value || a.right.const_value != b.right.const_value) return false;
    return (a.op == "==" && b.op == "!=") || (a.op == "!=" && b.op == "==") ||
           (a.op == "<" && b.op == ">=") || (a.op == ">=" && b.op == "<") ||
           (a.op == ">" && b.op == "<=") || (a.op == "<=" && b.op == ">");
}

struct Assignment {
    std::string target;
    Expr expr;

    void apply(Context& context, const Params& params) const {
        context[target] = expr.eval(context, params);
    }
};

int assignment_type(const Assignment* assignment) {
    if (assignment == nullptr) return 0;
    if (!assignment->expr.refs_context.empty()) return static_cast<int>(assignment->expr.refs_context.size());
    if (!assignment->expr.refs_params.empty()) return -1;
    return -2;
}

int guard_only_penalty(GuardKind kind, const std::string& op) {
    std::string bucket = operator_bucket(op);
    if (kind == GuardKind::GPC) {
        if (bucket == "=") return 12;
        if (bucket == "<>") return 8;
        if (bucket == "<=>=") return 4;
        if (bucket == "!=") return 1;
    }
    if (kind == GuardKind::GPP) {
        if (bucket == "=") return 6;
        if (bucket == "<>") return 4;
        if (bucket == "<=>=") return 2;
        if (bucket == "!=") return 1;
    }
    return 0;
}

int dependency_penalty(GuardKind kind, const std::string& op, int assignment_kind) {
    std::string bucket = operator_bucket(op);
    if (kind == GuardKind::GPV) {
        if (bucket == "=") {
            if (assignment_kind == 0) return 4;
            if (assignment_kind == -1) return 8;
            if (assignment_kind > 0) return 16;
            if (assignment_kind == -2) return 24;
        }
        if (bucket == "<>") {
            if (assignment_kind == 0) return 3;
            if (assignment_kind == -1) return 6;
            if (assignment_kind > 0) return 12;
            if (assignment_kind == -2) return 18;
        }
        if (bucket == "<=>=") {
            if (assignment_kind == 0) return 2;
            if (assignment_kind == -1) return 4;
            if (assignment_kind > 0) return 8;
            if (assignment_kind == -2) return 12;
        }
        if (bucket == "!=") {
            if (assignment_kind == 0) return 1;
            if (assignment_kind == -1) return 2;
            if (assignment_kind > 0) return 4;
            if (assignment_kind == -2) return 6;
        }
    }
    if (kind == GuardKind::GVV) {
        if (bucket == "=") {
            if (assignment_kind == 0) return 16;
            if (assignment_kind == -1) return 20;
            if (assignment_kind > 0) return 40;
            if (assignment_kind == -2) return 60;
        }
        if (bucket == "<>") {
            if (assignment_kind == 0) return 12;
            if (assignment_kind == -1) return 16;
            if (assignment_kind > 0) return 32;
            if (assignment_kind == -2) return 48;
        }
        if (bucket == "<=>=") {
            if (assignment_kind == 0) return 8;
            if (assignment_kind == -1) return 12;
            if (assignment_kind > 0) return 24;
            if (assignment_kind == -2) return 36;
        }
        if (bucket == "!=") {
            if (assignment_kind == 0) return 4;
            if (assignment_kind == -1) return 8;
            if (assignment_kind > 0) return 16;
            if (assignment_kind == -2) return 24;
        }
    }
    if (kind == GuardKind::GVC) {
        if (bucket == "=") {
            if (assignment_kind == 0) return 40;
            if (assignment_kind == -1) return 30;
            if (assignment_kind > 0) return 60;
        }
        if (bucket == "<>") {
            if (assignment_kind == 0) return 32;
            if (assignment_kind == -1) return 24;
            if (assignment_kind > 0) return 48;
        }
        if (bucket == "<=>=") {
            if (assignment_kind == 0) return 24;
            if (assignment_kind == -1) return 18;
            if (assignment_kind > 0) return 36;
        }
        if (bucket == "!=") {
            if (assignment_kind == 0) return 16;
            if (assignment_kind == -1) return 12;
            if (assignment_kind > 0) return 24;
        }
    }
    return INF;
}

// Transition models one EFSM edge together with its guard, state updates and input generator.
struct Transition {
    std::string name;
    std::string source;
    std::string target;
    std::vector<std::string> input_params;
    GuardExpr guard;
    std::vector<Assignment> assignments;
    std::function<std::optional<Params>(const Context&, std::mt19937&)> input_generator;

    bool is_enabled(const Context& context, const Params& params) const {
        if (guard.empty()) return true;
        for (const auto& group : guard.groups) {
            if (std::all_of(group.begin(), group.end(), [&](const Clause& item) { return item.eval(context, params); })) {
                return true;
            }
        }
        return false;
    }

    void execute(Context& context, const Params& params) const {
        for (const auto& assignment : assignments) {
            assignment.apply(context, params);
        }
    }
};

// EFSM stores the model and precomputes helper indexes used by the numeric path encoding.
struct EFSM {
    std::vector<std::string> states;
    std::string initial_state;
    std::vector<Transition> transitions;
    Context initial_context;
    std::vector<std::vector<std::string>> seed_paths;
    bool require_executable_paths_for_coverage = false;
    bool disable_shorten = false;
    int omitted_transition_penalty = 0;
    std::unordered_set<std::string> omitted_transition_names;

    std::unordered_map<std::string, std::vector<int>> by_state;
    std::unordered_map<std::string, int> by_name;
    std::unordered_map<std::string, int> ranges;
    std::unordered_map<std::string, std::vector<CounterRequirement>> counter_requirements_by_transition;
    int lcm = 1;

    void finalize() {
        by_state.clear();
        by_name.clear();
        for (std::size_t i = 0; i < transitions.size(); ++i) {
            by_state[transitions[i].source].push_back(static_cast<int>(i));
            by_name[transitions[i].name] = static_cast<int>(i);
        }
        std::vector<int> counts;
        for (const auto& state : states) {
            auto it = by_state.find(state);
            if (it != by_state.end() && !it->second.empty()) {
                counts.push_back(static_cast<int>(it->second.size()));
            }
        }
        lcm = counts.empty() ? 1 : counts.front();
        for (std::size_t i = 1; i < counts.size(); ++i) {
            lcm = std::lcm(lcm, counts[i]);
        }
        // Each state's outgoing transitions are mapped to equal numeric buckets in [1, lcm].
        for (const auto& [state, outgoing] : by_state) {
            if (!outgoing.empty()) {
                ranges[state] = lcm / static_cast<int>(outgoing.size());
            }
        }
    }
};

using EdgeSpec = std::tuple<std::string, std::string, std::string>;

const std::vector<std::string>& class2_paper_states() {
    static const std::vector<std::string> states = {"s1", "s2", "s3", "s4", "s5", "s6"};
    return states;
}

const std::vector<EdgeSpec>& class2_paper_edges() {
    // Topology reconstructed from Figure 2 / Table I in SYNASC 2017 and
    // corroborated with Table 3 from SEFM 2012 for the omitted transitions.
    static const std::vector<EdgeSpec> edges = {
        {"t0", "s1", "s2"},
        {"t1", "s1", "s3"},
        {"t2", "s2", "s4"},
        {"t3", "s2", "s5"},
        {"t4", "s2", "s1"},
        {"t5", "s3", "s4"},
        {"t6", "s3", "s6"},
        {"t7", "s4", "s4"},
        {"t8", "s4", "s4"},
        {"t9", "s4", "s4"},
        {"t10", "s4", "s4"},
        {"t11", "s4", "s4"},
        {"t12", "s4", "s4"},
        {"t13", "s4", "s4"},
        {"t14", "s4", "s4"},
        {"t15", "s4", "s4"},
        {"t16", "s4", "s5"},
        {"t17", "s4", "s6"},
        {"t18", "s6", "s1"},
        {"t19", "s5", "s1"},
        {"t20", "s5", "s1"}
    };
    return edges;
}

void assert_topology_matches(const std::vector<Transition>& transitions, const std::vector<EdgeSpec>& expected, const std::string& model_name) {
    if (transitions.size() != expected.size()) {
        throw std::runtime_error("Topology mismatch for " + model_name + ": unexpected transition count");
    }
    for (std::size_t i = 0; i < expected.size(); ++i) {
        const auto& [name, source, target] = expected[i];
        const auto& transition = transitions[i];
        if (transition.name != name || transition.source != source || transition.target != target) {
            throw std::runtime_error(
                "Topology mismatch for " + model_name + " at " + name +
                ": expected " + source + "->" + target +
                ", got " + transition.name + " " + transition.source + "->" + transition.target
            );
        }
    }
}

int randint(std::mt19937& rng, int low, int high) {
    std::uniform_int_distribution<int> dist(low, high);
    return dist(rng);
}

EFSM make_atm_efsm() {
    EFSM efsm;
    efsm.states = {"s0", "s1", "s2", "s3", "s4", "s5", "s6", "s7", "s8", "s9"};
    efsm.initial_state = "s0";
    efsm.transitions = {
        Transition{
            "t1", "s0", "s1", {"p", "s", "c"}, {}, {
                {"pin", param("p")},
                {"sb", param("s")},
                {"cb", param("c")},
                {"attempts", constant(0)}
            },
            [](const Context&, std::mt19937& rng) {
                return std::optional<Params>(Params{
                    {"p", randint(rng, 1000, 9999)},
                    {"s", randint(rng, 150, 700)},
                    {"c", randint(rng, 150, 700)}
                });
            }
        },
        Transition{
            "t2", "s1", "s1", {"p"},
            {clause(param("p"), "!=", ctx("pin")), clause(ctx("attempts"), "<", constant(3))},
            {{"attempts", call_expr([](const Context& c, const Params&) { return c.at("attempts") + 1; }, {"attempts"}, {})}},
            [](const Context& c, std::mt19937& rng) {
                return std::optional<Params>(Params{{"p", c.at("pin") + randint(rng, 1, 9)}});
            }
        },
        Transition{
            "t3", "s1", "s0", {"p"},
            {clause(param("p"), "!=", ctx("pin")), clause(ctx("attempts"), "==", constant(3))},
            {},
            [](const Context& c, std::mt19937& rng) {
                return std::optional<Params>(Params{{"p", c.at("pin") + randint(rng, 1, 9)}});
            }
        },
        Transition{
            "t4", "s1", "s2", {"p"},
            {clause(param("p"), "==", ctx("pin")), clause(ctx("attempts"), "<=", constant(3))},
            {},
            [](const Context& c, std::mt19937&) {
                return std::optional<Params>(Params{{"p", c.at("pin")}});
            }
        },
        Transition{"t5", "s2", "s3", {"id"}, {clause(param("id"), "==", constant(1))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 1}}); }},
        Transition{"t6", "s2", "s3", {"id"}, {clause(param("id"), "==", constant(2))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 2}}); }},
        Transition{"t7", "s3", "s4", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t8", "s3", "s6", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t9", "s4", "s3", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t10", "s6", "s3", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t11", "s4", "s5", {"id"}, {clause(param("id"), "==", constant(1))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 1}}); }},
        Transition{"t12", "s4", "s5", {"id"}, {clause(param("id"), "==", constant(2))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 2}}); }},
        Transition{
            "t13", "s4", "s5", {"d"},
            {clause(param("d"), ">", constant(0))},
            {{"cb", call_expr([](const Context& c, const Params& p) { return c.at("cb") + p.at("d"); }, {"cb"}, {"d"})}},
            [](const Context&, std::mt19937& rng) { return std::optional<Params>(Params{{"d", randint(rng, 1, 150)}}); }
        },
        Transition{
            "t14", "s4", "s5", {"w"},
            {clause(param("w"), ">", constant(0)), clause(param("w"), "<=", constant(200)), clause(param("w"), "<", ctx("cb"))},
            {{"cb", call_expr([](const Context& c, const Params& p) { return c.at("cb") - p.at("w"); }, {"cb"}, {"w"})}},
            [](const Context& c, std::mt19937&) -> std::optional<Params> {
                if (c.at("cb") <= 1) return std::nullopt;
                return Params{{"w", std::max(1, std::min(100, c.at("cb") - 1))}};
            }
        },
        Transition{"t15", "s5", "s4", {"id"}, {clause(param("id"), "==", constant(1))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 1}}); }},
        Transition{"t16", "s5", "s4", {"id"}, {clause(param("id"), "==", constant(2))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 2}}); }},
        Transition{
            "t17", "s6", "s7", {"w"},
            {clause(param("w"), ">", constant(0)), clause(param("w"), "<=", constant(200)), clause(param("w"), "<", ctx("sb"))},
            {{"sb", call_expr([](const Context& c, const Params& p) { return c.at("sb") - p.at("w"); }, {"sb"}, {"w"})}},
            [](const Context& c, std::mt19937&) -> std::optional<Params> {
                if (c.at("sb") <= 1) return std::nullopt;
                return Params{{"w", std::max(1, std::min(100, c.at("sb") - 1))}};
            }
        },
        Transition{
            "t18", "s6", "s7", {"d"},
            {clause(param("d"), ">", constant(0))},
            {{"sb", call_expr([](const Context& c, const Params& p) { return c.at("sb") + p.at("d"); }, {"sb"}, {"d"})}},
            [](const Context&, std::mt19937& rng) { return std::optional<Params>(Params{{"d", randint(rng, 1, 150)}}); }
        },
        Transition{"t19", "s6", "s7", {"id"}, {clause(param("id"), "==", constant(1))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 1}}); }},
        Transition{"t20", "s6", "s7", {"id"}, {clause(param("id"), "==", constant(2))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 2}}); }},
        Transition{"t21", "s7", "s6", {"id"}, {clause(param("id"), "==", constant(1))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 1}}); }},
        Transition{"t22", "s7", "s6", {"id"}, {clause(param("id"), "==", constant(2))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 2}}); }},
        Transition{"t23", "s3", "s0", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t24", "s2", "s0", {"id"}, {clause(param("id"), "==", constant(0))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 0}}); }},
        Transition{"t25", "s3", "s8", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t26", "s8", "s3", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{
            "t27", "s8", "s9", {"id1", "id2", "amnt"},
            {
                clause(param("id1"), "==", constant(1)),
                clause(param("id2"), "==", constant(2)),
                clause(param("amnt"), ">", constant(0)),
                clause(param("amnt"), "<", ctx("cb"))
            },
            {
                {"cb", call_expr([](const Context& c, const Params& p) { return c.at("cb") - p.at("amnt"); }, {"cb"}, {"amnt"})},
                {"sb", call_expr([](const Context& c, const Params& p) { return c.at("sb") + p.at("amnt"); }, {"sb"}, {"amnt"})}
            },
            [](const Context& c, std::mt19937&) -> std::optional<Params> {
                if (c.at("cb") <= 1) return std::nullopt;
                return Params{{"id1", 1}, {"id2", 2}, {"amnt", std::max(1, std::min(80, c.at("cb") - 1))}};
            }
        },
        Transition{
            "t28", "s8", "s9", {"id1", "id2", "amnt"},
            {
                clause(param("id1"), "==", constant(2)),
                clause(param("id2"), "==", constant(1)),
                clause(param("amnt"), ">", constant(0)),
                clause(param("amnt"), "<", ctx("sb"))
            },
            {
                {"sb", call_expr([](const Context& c, const Params& p) { return c.at("sb") - p.at("amnt"); }, {"sb"}, {"amnt"})},
                {"cb", call_expr([](const Context& c, const Params& p) { return c.at("cb") + p.at("amnt"); }, {"cb"}, {"amnt"})}
            },
            [](const Context& c, std::mt19937&) -> std::optional<Params> {
                if (c.at("sb") <= 1) return std::nullopt;
                return Params{{"id1", 2}, {"id2", 1}, {"amnt", std::max(1, std::min(80, c.at("sb") - 1))}};
            }
        },
        Transition{"t29", "s9", "s8", {"id"}, {clause(param("id"), "==", constant(2))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 2}}); }},
        Transition{"t30", "s9", "s8", {"id"}, {clause(param("id"), "==", constant(1))}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{{"id", 1}}); }}
    };
    efsm.counter_requirements_by_transition["t3"] = {
        CounterRequirement{"attempts", "t1", "t2", 3}
    };
    efsm.seed_paths = {
        {"t1", "t4", "t24"}, {"t1", "t2"}, {"t1", "t2", "t2", "t2", "t3"},
        {"t1", "t4", "t5", "t23"}, {"t1", "t4", "t6"}, {"t1", "t4", "t5", "t7", "t9"},
        {"t1", "t4", "t5", "t7", "t11", "t15"}, {"t1", "t4", "t5", "t7", "t12", "t16"},
        {"t1", "t4", "t5", "t7", "t13"}, {"t1", "t4", "t5", "t7", "t14"},
        {"t1", "t4", "t5", "t8", "t10"}, {"t1", "t4", "t5", "t8", "t17"},
        {"t1", "t4", "t5", "t8", "t18"}, {"t1", "t4", "t5", "t8", "t19", "t21"},
        {"t1", "t4", "t5", "t8", "t20", "t22"}, {"t1", "t4", "t5", "t25", "t26"},
        {"t1", "t4", "t5", "t25", "t27", "t29"}, {"t1", "t4", "t5", "t25", "t28", "t30"}
    };
    efsm.finalize();
    return efsm;
}

EFSM make_class2_efsm() {
    EFSM efsm;
    efsm.states = class2_paper_states();
    efsm.initial_state = "s1";
    efsm.require_executable_paths_for_coverage = true;
    efsm.disable_shorten = false;
    efsm.omitted_transition_penalty = 8;
    efsm.omitted_transition_names = {"t4", "t6", "t16", "t17", "t18", "t19", "t20"};
    efsm.transitions = {
        Transition{
            "t0", "s1", "s2", {"prop_opt"}, {},
            {
                {"opt", param("prop_opt")},
                {"R_credit", constant(0)}
            },
            [](const Context&, std::mt19937& rng) {
                return std::optional<Params>(Params{{"prop_opt", randint(rng, 5, 20)}});
            }
        },
        Transition{
            "t1", "s1", "s3", {"opt_ind", "cr"}, {},
            {
                {"opt", param("opt_ind")},
                {"S_credit", param("cr")},
                {"R_credit", constant(0)}
            },
            [](const Context&, std::mt19937& rng) {
                return std::optional<Params>(Params{{"opt_ind", randint(rng, 5, 20)}, {"cr", randint(rng, 0, 15)}});
            }
        },
        Transition{
            "t2", "s2", "s4", {"opt_ind", "cr"},
            {clause(param("opt_ind"), "<", ctx("opt"))},
            {
                {"T_Rsq", constant(0)},
                {"T_Ssq", constant(0)},
                {"opt", param("opt_ind")},
                {"S_credit", param("cr")}
            },
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto it = c.find("opt");
                if (it == c.end() || it->second <= 1) return std::nullopt;
                return Params{{"opt_ind", randint(rng, 0, it->second - 1)}, {"cr", randint(rng, 0, 15)}};
            }
        },
        Transition{
            "t3", "s2", "s5", {"opt_ind", "cr"},
            {clause(param("opt_ind"), ">", ctx("opt"))},
            {},
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto it = c.find("opt");
                if (it == c.end()) return std::nullopt;
                return Params{{"opt_ind", it->second + randint(rng, 1, 10)}, {"cr", randint(rng, 0, 15)}};
            }
        },
        Transition{"t4", "s2", "s1", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{
            "t5", "s3", "s4", {"accpt_opt"},
            {clause(param("accpt_opt"), "<", ctx("opt"))},
            {
                {"opt", param("accpt_opt")},
                {"T_Rsq", constant(0)},
                {"T_Ssq", constant(0)}
            },
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto it = c.find("opt");
                if (it == c.end() || it->second <= 1) return std::nullopt;
                return Params{{"accpt_opt", randint(rng, 0, it->second - 1)}};
            }
        },
        Transition{"t6", "s3", "s6", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{
            "t7", "s4", "s4", {"Udata"},
            {clause(ctx("S_credit"), ">", constant(0))},
            {
                {"S_credit", call_expr([](const Context& c, const Params&) { return c.at("S_credit") - 1; }, {"S_credit"}, {})},
                {"T_Ssq", call_expr([](const Context& c, const Params&) { return (c.at("T_Ssq") + 1) % 128; }, {"T_Ssq"}, {})}
            },
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto it = c.find("S_credit");
                if (it == c.end() || it->second <= 0) return std::nullopt;
                return Params{{"Udata", randint(rng, 0, 255)}};
            }
        },
        Transition{
            "t8", "s4", "s4", {"Send_sq"},
            {clause(ctx("R_credit"), "!=", constant(0)), clause(param("Send_sq"), "==", ctx("T_Rsq"))},
            {
                {"T_Rsq", call_expr([](const Context& c, const Params&) { return (c.at("T_Rsq") + 1) % 128; }, {"T_Rsq"}, {})},
                {"R_credit", call_expr([](const Context& c, const Params&) { return c.at("R_credit") - 1; }, {"R_credit"}, {})}
            },
            [](const Context& c, std::mt19937&) -> std::optional<Params> {
                auto credit = c.find("R_credit");
                auto seq = c.find("T_Rsq");
                if (credit == c.end() || seq == c.end() || credit->second == 0) return std::nullopt;
                return Params{{"Send_sq", seq->second}};
            }
        },
        Transition{
            "t9", "s4", "s4", {"Send_sq"},
            guard_or({
                guard_term({clause(ctx("R_credit"), "==", constant(0))}),
                guard_term({clause(param("Send_sq"), "!=", ctx("T_Rsq"))})
            }),
            {},
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto credit = c.find("R_credit");
                auto seq = c.find("T_Rsq");
                if (credit == c.end() || seq == c.end()) return std::nullopt;
                if (credit->second == 0) return Params{{"Send_sq", seq->second}};
                return Params{{"Send_sq", seq->second + randint(rng, 1, 5)}};
            }
        },
        Transition{
            "t10", "s4", "s4", {"cr"}, {},
            {
                {"R_credit", call_expr([](const Context& c, const Params& p) { return c.at("R_credit") + p.at("cr"); }, {"R_credit"}, {"cr"})}
            },
            [](const Context&, std::mt19937& rng) {
                return std::optional<Params>(Params{{"cr", randint(rng, 1, 15)}});
            }
        },
        Transition{
            "t11", "s4", "s4", {"XpSsq", "cr"},
            {
                clause(ctx("T_Ssq"), ">=", param("XpSsq")),
                clause(call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq"); }, {"T_Ssq"}, {"cr", "XpSsq"}), ">=", constant(0)),
                clause(call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq"); }, {"T_Ssq"}, {"cr", "XpSsq"}), "<=", constant(15))
            },
            {
                {"S_credit", call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq"); }, {"T_Ssq"}, {"cr", "XpSsq"})}
            },
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto it = c.find("T_Ssq");
                if (it == c.end()) return std::nullopt;
                int x = randint(rng, 0, it->second);
                int cr = randint(rng, it->second - x, it->second - x + 15);
                return Params{{"XpSsq", x}, {"cr", cr}};
            }
        },
        Transition{
            "t12", "s4", "s4", {"XpSsq", "cr"},
            guard_or({
                guard_term({
                    clause(ctx("T_Ssq"), ">=", param("XpSsq")),
                    clause(call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq"); }, {"T_Ssq"}, {"cr", "XpSsq"}), "<", constant(0))
                }),
                guard_term({
                    clause(ctx("T_Ssq"), ">=", param("XpSsq")),
                    clause(call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq"); }, {"T_Ssq"}, {"cr", "XpSsq"}), ">", constant(15))
                })
            }),
            {},
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto it = c.find("T_Ssq");
                if (it == c.end()) return std::nullopt;
                int x = randint(rng, 0, it->second);
                int cr = (it->second - x) + randint(rng, 16, 25);
                return Params{{"XpSsq", x}, {"cr", cr}};
            }
        },
        Transition{
            "t13", "s4", "s4", {"XpSsq", "cr"},
            {
                clause(ctx("T_Ssq"), "<", param("XpSsq")),
                clause(call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq") - 128; }, {"T_Ssq"}, {"cr", "XpSsq"}), ">=", constant(0)),
                clause(call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq") - 128; }, {"T_Ssq"}, {"cr", "XpSsq"}), "<=", constant(15))
            },
            {
                {"S_credit", call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq") - 128; }, {"T_Ssq"}, {"cr", "XpSsq"})}
            },
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto it = c.find("T_Ssq");
                if (it == c.end()) return std::nullopt;
                int x = randint(rng, it->second + 1, it->second + 16);
                int cr = randint(rng, 128 + it->second - x, 143 + it->second - x);
                return Params{{"XpSsq", x}, {"cr", cr}};
            }
        },
        Transition{
            "t14", "s4", "s4", {"XpSsq", "cr"},
            guard_or({
                guard_term({
                    clause(ctx("T_Ssq"), "<", param("XpSsq")),
                    clause(call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq") - 128; }, {"T_Ssq"}, {"cr", "XpSsq"}), "<", constant(0))
                }),
                guard_term({
                    clause(ctx("T_Ssq"), "<", param("XpSsq")),
                    clause(call_expr([](const Context& c, const Params& p) { return p.at("cr") + p.at("XpSsq") - c.at("T_Ssq") - 128; }, {"T_Ssq"}, {"cr", "XpSsq"}), ">", constant(15))
                })
            }),
            {},
            [](const Context& c, std::mt19937& rng) -> std::optional<Params> {
                auto it = c.find("T_Ssq");
                if (it == c.end()) return std::nullopt;
                int x = randint(rng, it->second + 1, it->second + 16);
                int cr = std::max(0, 127 + it->second - x - randint(rng, 1, 10));
                return Params{{"XpSsq", x}, {"cr", cr}};
            }
        },
        Transition{
            "t15", "s4", "s4", {},
            {clause(ctx("S_credit"), ">", constant(0))},
            {},
            [](const Context& c, std::mt19937&) -> std::optional<Params> {
                auto it = c.find("S_credit");
                if (it == c.end() || it->second <= 0) return std::nullopt;
                return Params{};
            }
        },
        Transition{"t16", "s4", "s5", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t17", "s4", "s6", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t18", "s6", "s1", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t19", "s5", "s1", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }},
        Transition{"t20", "s5", "s1", {}, {}, {}, [](const Context&, std::mt19937&) { return std::optional<Params>(Params{}); }}
    };
    assert_topology_matches(efsm.transitions, class2_paper_edges(), "class2-efsm");
    efsm.finalize();
    return efsm;
}

using Path = std::vector<int>;

Path decode_gene(const std::vector<int>& gene, const EFSM& efsm) {
    std::string state = efsm.initial_state;
    Path path;
    for (int value : gene) {
        auto it = efsm.by_state.find(state);
        if (it == efsm.by_state.end() || it->second.empty()) {
            break;
        }
        int bucket = efsm.ranges.at(state);
        // Convert the numeric gene value into one outgoing transition of the current state.
        int index = std::min((value - 1) / bucket, static_cast<int>(it->second.size()) - 1);
        int transition_index = it->second[index];
        path.push_back(transition_index);
        state = efsm.transitions[transition_index].target;
    }
    return path;
}

std::vector<int> random_gene(const EFSM& efsm, std::mt19937& rng, int max_path_length) {
    std::vector<int> gene(max_path_length);
    for (int& value : gene) {
        value = randint(rng, 1, efsm.lcm);
    }
    return gene;
}

std::vector<int> encode_transition_path(const EFSM& efsm, const std::vector<std::string>& path_names) {
    std::string state = efsm.initial_state;
    std::vector<int> gene;
    for (const auto& transition_name : path_names) {
        const auto& outgoing = efsm.by_state.at(state);
        auto found = std::find_if(outgoing.begin(), outgoing.end(), [&](int idx) { return efsm.transitions[idx].name == transition_name; });
        if (found == outgoing.end()) {
            throw std::runtime_error("Transition not reachable from state in path encoding: " + transition_name);
        }
        int bucket = efsm.ranges.at(state);
        int index = static_cast<int>(std::distance(outgoing.begin(), found));
        gene.push_back(index * bucket + 1);
        state = efsm.transitions[*found].target;
    }
    return gene;
}

std::vector<std::string> shortest_prefix_to_state(const EFSM& efsm, const std::string& target_state) {
    if (efsm.initial_state == target_state) return {};
    std::deque<std::pair<std::string, std::vector<std::string>>> queue;
    queue.push_back({efsm.initial_state, {}});
    std::unordered_set<std::string> seen{efsm.initial_state};
    while (!queue.empty()) {
        auto [state, path] = queue.front();
        queue.pop_front();
        const auto& outgoing = efsm.by_state.at(state);
        for (int transition_index : outgoing) {
            const auto& transition = efsm.transitions[transition_index];
            auto next_path = path;
            next_path.push_back(transition.name);
            if (transition.target == target_state) {
                return next_path;
            }
            if (!seen.count(transition.target)) {
                seen.insert(transition.target);
                queue.push_back({transition.target, next_path});
            }
        }
    }
    throw std::runtime_error("State not reachable: " + target_state);
}

std::vector<std::vector<std::string>> covering_seed_paths(const EFSM& efsm) {
    if (!efsm.seed_paths.empty()) {
        return efsm.seed_paths;
    }
    // For pure graphs, create simple seed paths that reach each transition at least once.
    std::vector<std::vector<std::string>> suite;
    std::set<std::vector<std::string>> seen;
    for (const auto& transition : efsm.transitions) {
        auto path = shortest_prefix_to_state(efsm, transition.source);
        path.push_back(transition.name);
        if (!seen.count(path)) {
            suite.push_back(path);
            seen.insert(path);
        }
    }
    return suite;
}

struct ValidationPath {
    std::vector<std::string> path;
    bool feasible = false;
    std::vector<Params> inputs;
    Context final_context;
    int penalty = 0;
};

struct Individual {
    std::vector<std::vector<int>> genes;
    std::vector<Path> decoded_paths;
    int objective_feasibility = INF;
    int objective_coverage = INF;
    std::unordered_set<std::string> covered_transitions;
    int rank = 0;
    double crowding = 0.0;

    std::pair<int, int> objectives() const {
        return {objective_feasibility, objective_coverage};
    }

    Individual clone() const {
        return *this;
    }
};

const Assignment* find_latest_assignment(const Path& path, int before_index, const std::string& variable, const EFSM& efsm, int* assignment_index = nullptr) {
    for (int candidate_index = before_index - 1; candidate_index >= 0; --candidate_index) {
        const auto& transition = efsm.transitions[path[candidate_index]];
        for (const auto& assignment : transition.assignments) {
            if (assignment.target == variable) {
                if (assignment_index != nullptr) *assignment_index = candidate_index;
                return &assignment;
            }
        }
    }
    return nullptr;
}

int evaluate_constant_guard_dependency(const Clause& clause, const Assignment* assignment) {
    if (assignment == nullptr || assignment->expr.kind != Expr::Kind::Const) return INF;
    Context context;
    Params params;
    for (const auto& ref : clause.refs_context()) context[ref] = assignment->expr.const_value;
    return clause.eval(context, params) ? 0 : INF;
}

int check_dependency_chain(const Path& path, int affecting_index, const std::string& variable, std::set<std::pair<int, std::string>>& visited, const EFSM& efsm) {
    auto key = std::make_pair(affecting_index, variable);
    if (visited.count(key)) return 0;
    visited.insert(key);

    int earlier_index = -1;
    const Assignment* earlier_assignment = find_latest_assignment(path, affecting_index, variable, efsm, &earlier_index);
    int kind = assignment_type(earlier_assignment);
    if (kind == -2) return 60;
    if (kind == -1) return 20;
    if (kind == 0) return 60;

    int penalty = 40;
    for (const auto& ref : earlier_assignment->expr.refs_context) {
        penalty += check_dependency_chain(path, earlier_index, ref, visited, efsm);
        if (penalty >= INF) return INF;
    }
    return penalty;
}

int guard_term_penalty(const GuardTerm& group, const Path& path, int path_index, const EFSM& efsm) {
    for (std::size_t left = 0; left < group.size(); ++left) {
        for (std::size_t right = left + 1; right < group.size(); ++right) {
            if (clauses_oppose(group[left], group[right])) return INF;
        }
    }

    int total = 0;
    for (const auto& guard_clause : group) {
        GuardKind kind = classify_guard(guard_clause);
        if (kind == GuardKind::GPC || kind == GuardKind::GPP) {
            total += guard_only_penalty(kind, guard_clause.op);
            if (total >= INF) return INF;
            continue;
        }
        if (kind == GuardKind::UNKNOWN) continue;

        for (const auto& variable : guard_clause.refs_context()) {
            int affecting_index = -1;
            const Assignment* affecting_assignment = find_latest_assignment(path, path_index, variable, efsm, &affecting_index);
            int a_type = assignment_type(affecting_assignment);
            int penalty = (kind == GuardKind::GVC && a_type == -2)
                ? evaluate_constant_guard_dependency(guard_clause, affecting_assignment)
                : dependency_penalty(kind, guard_clause.op, a_type);
            total += penalty;
            if (total >= INF) return INF;
            if (a_type > 0 && penalty > 0) {
                std::set<std::pair<int, std::string>> visited{{affecting_index, variable}};
                for (const auto& ref : affecting_assignment->expr.refs_context) {
                    total += check_dependency_chain(path, affecting_index, ref, visited, efsm);
                    if (total >= INF) return INF;
                }
            }
        }
    }
    return total;
}

bool satisfies_counter_requirement(const Path& path, int target_index, const CounterRequirement& requirement, const EFSM& efsm) {
    int initializer_index = -1;
    for (int index = target_index - 1; index >= 0; --index) {
        const auto& transition = efsm.transitions[path[index]];
        if (transition.name == requirement.initializer_transition) {
            initializer_index = index;
            break;
        }
    }
    if (initializer_index < 0) return false;

    int updater_count = 0;
    for (int index = initializer_index + 1; index < target_index; ++index) {
        const auto& transition = efsm.transitions[path[index]];
        for (const auto& assignment : transition.assignments) {
            if (assignment.target == requirement.variable && transition.name != requirement.updater_transition) {
                return false;
            }
        }
        if (transition.name == requirement.updater_transition) updater_count += 1;
    }
    return updater_count == requirement.required_updates;
}

// The feasibility metric follows the paper: penalties come from guard/assignment types and
// recursive dataflow propagation via the check subroutine.
int path_feasibility_score(const Path& path, const EFSM& efsm) {
    int total = 0;
    for (std::size_t index = 0; index < path.size(); ++index) {
        const auto& transition = efsm.transitions[path[index]];

        if (efsm.omitted_transition_names.count(transition.name)) {
            total += efsm.omitted_transition_penalty;
            if (total >= INF) return INF;
        }

        auto counter_it = efsm.counter_requirements_by_transition.find(transition.name);
        if (counter_it != efsm.counter_requirements_by_transition.end()) {
            for (const auto& requirement : counter_it->second) {
                if (!satisfies_counter_requirement(path, static_cast<int>(index), requirement, efsm)) {
                    return INF;
                }
            }
        }

        if (transition.guard.empty()) continue;

        int best_guard_penalty = INF;
        for (const auto& group : transition.guard.groups) {
            best_guard_penalty = std::min(best_guard_penalty, guard_term_penalty(group, path, static_cast<int>(index), efsm));
        }
        total += best_guard_penalty;
        if (total >= INF) return INF;
    }
    return total;
}

bool simulate_path_recursive(
    const Path& path,
    std::size_t step,
    const std::string& state,
    const Context& context,
    std::vector<Params>& inputs_used,
    Context& final_context,
    std::mt19937& rng,
    const EFSM& efsm
) {
    if (step == path.size()) {
        final_context = context;
        return true;
    }

    const auto& transition = efsm.transitions[path[step]];
    if (transition.source != state) return false;

    auto generated = transition.input_generator(context, rng);
    if (!generated.has_value()) return false;
    const Params& params = *generated;
    if (!transition.is_enabled(context, params)) return false;

    Context next_context = context;
    transition.execute(next_context, params);
    inputs_used.push_back(params);
    if (simulate_path_recursive(path, step + 1, transition.target, next_context, inputs_used, final_context, rng, efsm)) {
        return true;
    }
    inputs_used.pop_back();
    return false;
}

// Replay one path and search a full input sequence from guards/domains, without oracle generators.
std::tuple<bool, std::vector<Params>, Context> simulate_path(const Path& path, std::mt19937& rng, const EFSM& efsm) {
    std::vector<Params> inputs_used;
    Context final_context = efsm.initial_context;
    bool feasible = simulate_path_recursive(path, 0, efsm.initial_state, efsm.initial_context, inputs_used, final_context, rng, efsm);
    return {feasible, inputs_used, final_context};
}

unsigned int stable_path_seed(const Path& path) {
    unsigned int seed = 2166136261u;
    for (int value : path) {
        seed ^= static_cast<unsigned int>(value + 1);
        seed *= 16777619u;
    }
    return seed;
}

void evaluate(Individual& individual, const EFSM& efsm) {
    std::vector<Path> decoded;
    for (const auto& gene : individual.genes) {
        Path path = decode_gene(gene, efsm);
        if (!path.empty()) decoded.push_back(path);
    }
    individual.decoded_paths = decoded;
    int objective_feasibility = 0;
    std::unordered_set<std::string> covered;
    for (const auto& path : decoded) {
        int penalty = path_feasibility_score(path, efsm);
        bool executable = true;
        if (penalty < INF && efsm.require_executable_paths_for_coverage) {
            std::mt19937 validation_rng(stable_path_seed(path));
            auto [feasible, inputs, final_context] = simulate_path(path, validation_rng, efsm);
            (void)inputs;
            (void)final_context;
            executable = feasible;
            if (!executable) penalty = INF;
        }
        objective_feasibility += penalty;
        if (penalty < INF && executable) {
            for (int transition_index : path) {
                covered.insert(efsm.transitions[transition_index].name);
            }
        }
    }
    individual.objective_feasibility = objective_feasibility;
    individual.covered_transitions = covered;
    int total_used = 0;
    for (const auto& path : decoded) total_used += static_cast<int>(path.size());
    int uncovered = static_cast<int>(efsm.transitions.size()) - static_cast<int>(covered.size());
    // As in the paper, the second objective matters only for full transition coverage.
    individual.objective_coverage = (uncovered == 0) ? total_used : INF;
}

Individual covering_seed_individual(const EFSM& efsm) {
    Individual individual;
    auto suite = covering_seed_paths(efsm);
    for (const auto& path_names : suite) {
        individual.genes.push_back(encode_transition_path(efsm, path_names));
    }
    evaluate(individual, efsm);
    return individual;
}

bool dominates(const Individual& left, const Individual& right) {
    auto lhs = left.objectives();
    auto rhs = right.objectives();
    bool better_or_equal = lhs.first <= rhs.first && lhs.second <= rhs.second;
    bool strictly_better = lhs.first < rhs.first || lhs.second < rhs.second;
    return better_or_equal && strictly_better;
}

std::vector<std::vector<int>> fast_nondominated_sort_indices(std::vector<Individual>& population) {
    std::vector<std::vector<int>> fronts(1);
    std::vector<int> domination_count(population.size(), 0);
    std::vector<std::vector<int>> dominated(population.size());
    for (std::size_t i = 0; i < population.size(); ++i) {
        for (std::size_t j = 0; j < population.size(); ++j) {
            if (i == j) continue;
            if (dominates(population[i], population[j])) dominated[i].push_back(static_cast<int>(j));
            else if (dominates(population[j], population[i])) domination_count[i] += 1;
        }
        if (domination_count[i] == 0) {
            population[i].rank = 0;
            fronts[0].push_back(static_cast<int>(i));
        }
    }
    std::size_t current = 0;
    while (current < fronts.size() && !fronts[current].empty()) {
        std::vector<int> next_front;
        for (int i : fronts[current]) {
            for (int j : dominated[i]) {
                domination_count[j] -= 1;
                if (domination_count[j] == 0) {
                    population[j].rank = static_cast<int>(current) + 1;
                    next_front.push_back(j);
                }
            }
        }
        if (!next_front.empty()) fronts.push_back(next_front);
        current += 1;
    }
    return fronts;
}

void assign_crowding(std::vector<Individual*>& front) {
    if (front.empty()) return;
    for (auto* individual : front) individual->crowding = 0.0;
    // Crowding distance keeps diverse solutions inside the same Pareto front.
    for (int objective_index = 0; objective_index < 2; ++objective_index) {
        std::sort(front.begin(), front.end(), [&](const Individual* a, const Individual* b) {
            return (objective_index == 0) ? a->objective_feasibility < b->objective_feasibility : a->objective_coverage < b->objective_coverage;
        });
        front.front()->crowding = std::numeric_limits<double>::infinity();
        front.back()->crowding = std::numeric_limits<double>::infinity();
        int min_value = (objective_index == 0) ? front.front()->objective_feasibility : front.front()->objective_coverage;
        int max_value = (objective_index == 0) ? front.back()->objective_feasibility : front.back()->objective_coverage;
        if (max_value == min_value) continue;
        for (std::size_t i = 1; i + 1 < front.size(); ++i) {
            int prev_value = (objective_index == 0) ? front[i - 1]->objective_feasibility : front[i - 1]->objective_coverage;
            int next_value = (objective_index == 0) ? front[i + 1]->objective_feasibility : front[i + 1]->objective_coverage;
            front[i]->crowding += static_cast<double>(next_value - prev_value) / static_cast<double>(max_value - min_value);
        }
    }
}

Individual& tournament(std::vector<Individual>& population, std::mt19937& rng) {
    int a = randint(rng, 0, static_cast<int>(population.size()) - 1);
    int b = randint(rng, 0, static_cast<int>(population.size()) - 1);
    while (b == a) b = randint(rng, 0, static_cast<int>(population.size()) - 1);
    if (population[a].rank != population[b].rank) return population[a].rank < population[b].rank ? population[a] : population[b];
    if (population[a].crowding != population[b].crowding) return population[a].crowding > population[b].crowding ? population[a] : population[b];
    return randint(rng, 0, 1) == 0 ? population[a] : population[b];
}

// Mutation follows the variable-length suite representation:
// add/remove genes, replace suffixes, change values, or exchange gene fragments.
void mutate(Individual& individual, const EFSM& efsm, std::mt19937& rng, int max_path_length) {
    int operation = randint(rng, 1, 5);
    if (operation == 1 && static_cast<int>(individual.genes.size()) < static_cast<int>(efsm.transitions.size())) {
        individual.genes.push_back(random_gene(efsm, rng, max_path_length));
        return;
    }
    if (operation == 2 && !individual.genes.empty()) {
        int gene_index = randint(rng, 0, static_cast<int>(individual.genes.size()) - 1);
        auto& gene = individual.genes[gene_index];
        int cut = randint(rng, 0, static_cast<int>(gene.size()) - 1);
        for (std::size_t i = cut; i < gene.size(); ++i) {
            gene[i] = randint(rng, 1, efsm.lcm);
        }
        return;
    }
    if (operation == 3 && individual.genes.size() > 1) {
        int index = randint(rng, 0, static_cast<int>(individual.genes.size()) - 1);
        individual.genes.erase(individual.genes.begin() + index);
        return;
    }
    if (operation == 4 && !individual.genes.empty()) {
        int gene_index = randint(rng, 0, static_cast<int>(individual.genes.size()) - 1);
        auto& gene = individual.genes[gene_index];
        gene[randint(rng, 0, static_cast<int>(gene.size()) - 1)] = randint(rng, 1, efsm.lcm);
        return;
    }
    if (operation == 5 && individual.genes.size() > 1) {
        int first = randint(rng, 0, static_cast<int>(individual.genes.size()) - 1);
        int second = randint(rng, 0, static_cast<int>(individual.genes.size()) - 1);
        while (second == first) second = randint(rng, 0, static_cast<int>(individual.genes.size()) - 1);
        auto gene_a = individual.genes[first];
        auto gene_b = individual.genes[second];
        int cut_a = randint(rng, 0, static_cast<int>(gene_a.size()) - 1);
        int cut_b = randint(rng, 0, static_cast<int>(gene_b.size()) - 1);
        std::vector<int> new_a(gene_a.begin(), gene_a.begin() + cut_a);
        new_a.insert(new_a.end(), gene_b.begin() + cut_b, gene_b.end());
        std::vector<int> new_b(gene_b.begin(), gene_b.begin() + cut_b);
        new_b.insert(new_b.end(), gene_a.begin() + cut_a, gene_a.end());
        individual.genes[first] = std::move(new_a);
        individual.genes[second] = std::move(new_b);
    }
}

std::pair<Individual, Individual> crossover(const Individual& parent_a, const Individual& parent_b, std::mt19937& rng, const EFSM&) {
    Individual child_a = parent_a.clone();
    Individual child_b = parent_b.clone();
    if (child_a.genes.empty() || child_b.genes.empty()) return {child_a, child_b};
    int operation = randint(rng, 1, 2);
    int max_shared_index = std::min(child_a.genes.size(), child_b.genes.size()) - 1;
    int gene_index = randint(rng, 0, static_cast<int>(max_shared_index));
    if (operation == 1) {
        std::swap(child_a.genes[gene_index], child_b.genes[gene_index]);
        return {child_a, child_b};
    }
    auto gene_a = child_a.genes[gene_index];
    auto gene_b = child_b.genes[gene_index];
    int limit = std::min(gene_a.size(), gene_b.size());
    int cut = (limit > 1) ? randint(rng, 1, static_cast<int>(limit) - 1) : 0;
    std::vector<int> new_a(gene_a.begin(), gene_a.begin() + cut);
    new_a.insert(new_a.end(), gene_b.begin() + cut, gene_b.end());
    std::vector<int> new_b(gene_b.begin(), gene_b.begin() + cut);
    new_b.insert(new_b.end(), gene_a.begin() + cut, gene_a.end());
    child_a.genes[gene_index] = std::move(new_a);
    child_b.genes[gene_index] = std::move(new_b);
    return {child_a, child_b};
}

// Shortening removes redundant path suffixes while trying to preserve coverage.
void shorten(Individual& individual, const EFSM& efsm) {
    if (efsm.disable_shorten) {
        evaluate(individual, efsm);
        return;
    }
    if (individual.decoded_paths.empty()) evaluate(individual, efsm);
    struct ScoredPath {
        std::vector<int> gene;
        Path path;
        int score;
    };
    std::vector<ScoredPath> scored;
    for (std::size_t i = 0; i < individual.decoded_paths.size(); ++i) {
        scored.push_back({individual.genes[i], individual.decoded_paths[i], path_feasibility_score(individual.decoded_paths[i], efsm)});
    }
    std::sort(scored.begin(), scored.end(), [](const ScoredPath& a, const ScoredPath& b) { return a.score < b.score; });
    std::vector<std::vector<int>> kept_genes;
    std::unordered_set<std::string> visited;
    for (const auto& item : scored) {
        int keep_until = static_cast<int>(item.path.size());
        auto local_visited = visited;
        for (int index = static_cast<int>(item.path.size()) - 1; index >= 0; --index) {
            const auto& name = efsm.transitions[item.path[index]].name;
            if (local_visited.count(name)) keep_until = index;
            else break;
        }
        if (keep_until <= 0) continue;
        Path trimmed_path(item.path.begin(), item.path.begin() + keep_until);
        for (int transition_index : trimmed_path) visited.insert(efsm.transitions[transition_index].name);
        kept_genes.push_back(std::vector<int>(item.gene.begin(), item.gene.begin() + keep_until));
    }
    if (!kept_genes.empty()) individual.genes = kept_genes;
    else if (!individual.genes.empty()) individual.genes = {individual.genes.front()};
    evaluate(individual, efsm);
}

std::vector<Individual> initial_population(const EFSM& efsm, std::mt19937& rng, int size, int max_path_length) {
    std::vector<Individual> population;
    // The article starts from a random population of test suites.
    for (int i = 0; i < size; ++i) {
        int num_genes = randint(rng, 1, static_cast<int>(efsm.transitions.size()));
        Individual individual;
        for (int j = 0; j < num_genes; ++j) {
            individual.genes.push_back(random_gene(efsm, rng, max_path_length));
        }
        evaluate(individual, efsm);
        population.push_back(individual);
    }
    return population;
}

std::vector<Individual> make_next_generation(std::vector<Individual> population, const EFSM& efsm, std::mt19937& rng, int max_path_length, double mutation_rate) {
    auto fronts_idx = fast_nondominated_sort_indices(population);
    for (const auto& front_indices : fronts_idx) {
        std::vector<Individual*> front;
        for (int index : front_indices) front.push_back(&population[index]);
        assign_crowding(front);
    }

    std::vector<Individual> offspring;
    while (offspring.size() < population.size()) {
        Individual parent_a = tournament(population, rng);
        Individual parent_b = tournament(population, rng);
        auto [child_a, child_b] = crossover(parent_a, parent_b, rng, efsm);
        std::uniform_real_distribution<double> dist(0.0, 1.0);
        if (dist(rng) < mutation_rate) mutate(child_a, efsm, rng, max_path_length);
        if (dist(rng) < mutation_rate) mutate(child_b, efsm, rng, max_path_length);
        evaluate(child_a, efsm);
        evaluate(child_b, efsm);
        shorten(child_a, efsm);
        shorten(child_b, efsm);
        offspring.push_back(std::move(child_a));
        if (offspring.size() < population.size()) offspring.push_back(std::move(child_b));
    }

    // NSGA-II merges parents and offspring, then keeps the best non-dominated individuals.
    std::vector<Individual> combined = population;
    combined.insert(combined.end(), offspring.begin(), offspring.end());
    auto combined_fronts = fast_nondominated_sort_indices(combined);
    std::vector<Individual> next_population;
    for (const auto& front_indices : combined_fronts) {
        std::vector<Individual*> front;
        for (int index : front_indices) front.push_back(&combined[index]);
        assign_crowding(front);
        std::sort(front.begin(), front.end(), [](const Individual* a, const Individual* b) {
            if (a->rank != b->rank) return a->rank < b->rank;
            return a->crowding > b->crowding;
        });
        for (auto* individual : front) {
            if (next_population.size() >= population.size()) break;
            next_population.push_back(*individual);
        }
        if (next_population.size() >= population.size()) break;
    }
    return next_population;
}

struct RunResult {
    int seed = 0;
    bool success = false;
    bool validated_success = false;
    int covered_transitions = 0;
    int total_transitions = 0;
    double coverage_ratio = 0.0;
    int best_feasibility = 0;
    int best_coverage_objective = 0;
    int num_paths = 0;
    std::vector<ValidationPath> paths;
};

RunResult run_search(const EFSM& efsm, int seed, int population_size, int generations, int max_path_length, double mutation_rate) {
    std::mt19937 rng(seed);
    auto population = initial_population(efsm, rng, population_size, max_path_length);
    for (int generation = 0; generation < generations; ++generation) {
        population = make_next_generation(population, efsm, rng, max_path_length, mutation_rate);
    }

    // From the final population we prefer solutions that cover all transitions.
    std::vector<Individual> best_covering;
    for (const auto& individual : population) {
        if (individual.covered_transitions.size() == efsm.transitions.size()) {
            best_covering.push_back(individual);
        }
    }
    auto better = [](const Individual& a, const Individual& b) {
        if (a.objective_coverage != b.objective_coverage) return a.objective_coverage < b.objective_coverage;
        return a.objective_feasibility < b.objective_feasibility;
    };
    auto validate_suite = [&](const Individual& individual) {
        std::vector<ValidationPath> validations;
        std::mt19937 validation_rng(seed);
        bool all_feasible = true;
        for (const auto& path : individual.decoded_paths) {
            auto [feasible, inputs, final_context] = simulate_path(path, validation_rng, efsm);
            ValidationPath validation;
            validation.feasible = feasible;
            validation.inputs = inputs;
            validation.final_context = final_context;
            validation.penalty = path_feasibility_score(path, efsm);
            for (int transition_index : path) validation.path.push_back(efsm.transitions[transition_index].name);
            validations.push_back(std::move(validation));
            if (!feasible) all_feasible = false;
        }
        return std::make_pair(all_feasible, validations);
    };

    Individual best;
    std::vector<ValidationPath> best_validations;
    if (!best_covering.empty()) {
        std::sort(best_covering.begin(), best_covering.end(), better);
        bool found_strict = false;
        for (const auto& candidate : best_covering) {
            auto [all_feasible, validations] = validate_suite(candidate);
            if (all_feasible) {
                best = candidate;
                best_validations = std::move(validations);
                found_strict = true;
                break;
            }
        }
        if (!found_strict) {
            best = best_covering.front();
            auto [all_feasible, validations] = validate_suite(best);
            (void)all_feasible;
            best_validations = std::move(validations);
        }
    } else {
        best = *std::min_element(population.begin(), population.end(), [&](const Individual& a, const Individual& b) {
            int a_uncovered = static_cast<int>(efsm.transitions.size() - a.covered_transitions.size());
            int b_uncovered = static_cast<int>(efsm.transitions.size() - b.covered_transitions.size());
            if (a_uncovered != b_uncovered) return a_uncovered < b_uncovered;
            return a.objective_feasibility < b.objective_feasibility;
        });
        auto [all_feasible, validations] = validate_suite(best);
        (void)all_feasible;
        best_validations = std::move(validations);
    }

    RunResult result;
    result.seed = seed;
    result.covered_transitions = static_cast<int>(best.covered_transitions.size());
    result.total_transitions = static_cast<int>(efsm.transitions.size());
    result.coverage_ratio = static_cast<double>(result.covered_transitions) / static_cast<double>(result.total_transitions);
    result.best_feasibility = best.objective_feasibility;
    result.best_coverage_objective = best.objective_coverage;
    result.num_paths = static_cast<int>(best.decoded_paths.size());
    result.paths = std::move(best_validations);
    result.success = !best_covering.empty();
    result.validated_success = (result.covered_transitions == result.total_transitions) && std::all_of(result.paths.begin(), result.paths.end(), [](const ValidationPath& path) {
        return path.feasible;
    });
    return result;
}

struct Summary {
    int runs = 0;
    double success_rate = 0.0;
    double validated_success_rate = 0.0;
    double mean_coverage_ratio = 0.0;
    double mean_num_paths = 0.0;
    double mean_feasibility = 0.0;
    double mean_num_paths_success = 0.0;
    double mean_feasibility_success = 0.0;
    bool has_success_means = false;
    RunResult best_run;
};

Summary summarize_runs(const std::vector<RunResult>& results) {
    Summary summary;
    summary.runs = static_cast<int>(results.size());
    int success_count = 0;
    int validated_success_count = 0;
    double coverage_sum = 0.0;
    double num_paths_sum = 0.0;
    double feasibility_sum = 0.0;
    double success_paths_sum = 0.0;
    double success_feasibility_sum = 0.0;
    for (const auto& result : results) {
        if (result.success) {
            success_count += 1;
            success_paths_sum += result.num_paths;
            success_feasibility_sum += result.best_feasibility;
        }
        if (result.validated_success) validated_success_count += 1;
        coverage_sum += result.coverage_ratio;
        num_paths_sum += result.num_paths;
        feasibility_sum += result.best_feasibility;
    }
    summary.success_rate = results.empty() ? 0.0 : static_cast<double>(success_count) / static_cast<double>(results.size());
    summary.validated_success_rate = results.empty() ? 0.0 : static_cast<double>(validated_success_count) / static_cast<double>(results.size());
    summary.mean_coverage_ratio = results.empty() ? 0.0 : coverage_sum / static_cast<double>(results.size());
    summary.mean_num_paths = results.empty() ? 0.0 : num_paths_sum / static_cast<double>(results.size());
    summary.mean_feasibility = results.empty() ? 0.0 : feasibility_sum / static_cast<double>(results.size());
    if (success_count > 0) {
        summary.has_success_means = true;
        summary.mean_num_paths_success = success_paths_sum / static_cast<double>(success_count);
        summary.mean_feasibility_success = success_feasibility_sum / static_cast<double>(success_count);
    }
    summary.best_run = *std::min_element(results.begin(), results.end(), [](const RunResult& a, const RunResult& b) {
        auto key = [](const RunResult& result) {
            return std::make_tuple(result.success ? 0 : 1, -result.coverage_ratio, result.best_coverage_objective, result.best_feasibility);
        };
        return key(a) < key(b);
    });
    return summary;
}

struct Config {
    std::string model = "atm-efsm";
    int runs = 40;
    int population = 60;
    int generations = 80;
    int max_path_length = 12;
    double mutation_rate = 0.7;
    int seed = 20260327;
};

Config parse_args(int argc, char** argv) {
    Config config;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        auto next = [&](const std::string& name) -> std::string {
            if (i + 1 >= argc) throw std::runtime_error("Missing value for " + name);
            return argv[++i];
        };
        if (arg == "--model") config.model = next(arg);
        else if (arg == "--runs") config.runs = std::stoi(next(arg));
        else if (arg == "--population") config.population = std::stoi(next(arg));
        else if (arg == "--generations") config.generations = std::stoi(next(arg));
        else if (arg == "--max-path-length") config.max_path_length = std::stoi(next(arg));
        else if (arg == "--mutation-rate") config.mutation_rate = std::stod(next(arg));
        else if (arg == "--seed") config.seed = std::stoi(next(arg));
        else throw std::runtime_error("Unknown argument: " + arg);
    }
    return config;
}

EFSM build_model(const std::string& name) {
    if (name == "class2-efsm") return make_class2_efsm();
    if (name == "atm-efsm") return make_atm_efsm();
    throw std::runtime_error("Unknown model: " + name);
}

std::string join_strings(const std::vector<std::string>& values, const std::string& separator) {
    std::ostringstream out;
    for (std::size_t i = 0; i < values.size(); ++i) {
        if (i) out << separator;
        out << values[i];
    }
    return out.str();
}

void print_human_report(const Config& config, const EFSM& efsm, const Summary& summary) {
    std::cout << "Model: " << config.model << "\n";
    std::cout << "States: " << efsm.states.size() << " | Transitions: " << efsm.transitions.size() << " | LCM: " << efsm.lcm << "\n";
    std::cout << "Runs: " << config.runs
              << " | Population: " << config.population
              << " | Generations: " << config.generations
              << " | Max path length: " << config.max_path_length
              << " | Mutation rate: " << std::fixed << std::setprecision(2) << config.mutation_rate << "\n\n";

    std::cout << "Summary\n";
    std::cout << "Success rate: " << std::fixed << std::setprecision(2) << (summary.success_rate * 100.0) << "%\n";
    std::cout << "Validated success rate: " << std::fixed << std::setprecision(2) << (summary.validated_success_rate * 100.0) << "%\n";
    std::cout << "Mean coverage ratio: " << std::setprecision(4) << summary.mean_coverage_ratio << "\n";
    std::cout << "Mean number of paths: " << std::setprecision(2) << summary.mean_num_paths << "\n";
    std::cout << "Mean feasibility: " << std::setprecision(2) << summary.mean_feasibility << "\n";
    if (summary.has_success_means) {
        std::cout << "Mean number of paths on successful runs: " << std::setprecision(2) << summary.mean_num_paths_success << "\n";
        std::cout << "Mean feasibility on successful runs: " << std::setprecision(2) << summary.mean_feasibility_success << "\n";
    }

    const auto& best = summary.best_run;
    std::cout << "\nBest run\n";
    std::cout << "Seed: " << best.seed
              << " | Success: " << (best.success ? "yes" : "no")
              << " | Coverage: " << best.covered_transitions << "/" << best.total_transitions
              << " | Coverage objective: " << best.best_coverage_objective
              << " | Feasibility: " << best.best_feasibility
              << " | Paths: " << best.num_paths << "\n";

    for (std::size_t i = 0; i < best.paths.size(); ++i) {
        const auto& path = best.paths[i];
        std::cout << "\nPath " << (i + 1) << "\n";
        std::cout << "Transitions: " << join_strings(path.path, " -> ") << "\n";
        std::cout << "Feasible: " << (path.feasible ? "yes" : "no") << " | Penalty: " << path.penalty << "\n";
        if (!path.final_context.empty()) {
            std::cout << "Final context: ";
            bool first = true;
            for (const auto& [key, value] : path.final_context) {
                if (!first) std::cout << ", ";
                first = false;
                std::cout << key << "=" << value;
            }
            std::cout << "\n";
        }
    }
}

}  // namespace

int main(int argc, char** argv) {
    try {
        Config config = parse_args(argc, argv);
        EFSM efsm = build_model(config.model);
        std::vector<RunResult> results;
        for (int run_id = 0; run_id < config.runs; ++run_id) {
            results.push_back(run_search(
                efsm,
                config.seed + run_id,
                config.population,
                config.generations,
                config.max_path_length,
                config.mutation_rate
            ));
        }
        Summary summary = summarize_runs(results);
        print_human_report(config, efsm, summary);
    } catch (const std::exception& ex) {
        std::cerr << "Error: " << ex.what() << "\n";
        return 1;
    }
    return 0;
}
