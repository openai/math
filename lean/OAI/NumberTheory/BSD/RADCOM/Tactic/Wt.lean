module
public import Mathlib.Order.Lattice
public meta import OAI.NumberTheory.BSD.RADCOM.Tactic.WtCore

/-!
# `wt` (well typed)

A tactic to solve typing side conditions in untyped calculi.
Registers attribute `wt` for the rules of its proof search, with
instance-style priorities.

## Usage

The intended goals (and local hypotheses) are

* endpoint equations `f.src = X`, `f.tgt = g.src`, etc.;
* ambient membership or inclusion `x ∈ X.full`, `U ≤ X.full`;
* formulas like `f.On X Y` defined by pairs of endpoint equations;
* properties (like flatness) of objects or arrows, inferred
  syntax-directedly from the operations that constructed them.

The tactic is simply `wt`. `rwₒ [..]` is like `rw` but solves any
generated side goals by `wt`.

If a lemma has a last argument `(h : ... := by wt)`, this can help
when applying the lemma as a term. In a rewrite, you may need to use
`rw [lemma ..]` rather than `rw [lemma]`: with explicit parameters
before `h`, Lean tries `wt` under binders in the latter. For `simp
(disch := wt) only [..]`, note that it relies on `wt` for *all* the
subgoals. Also, like any simp, failure to apply a rewrite may not be
apparent. More robustly, one can use `rwₒ`.

`wt` is not intended to instantiate metavariables. If it fails, try
specifying more of the data.

`set_option trace.BSD.wt true` can help debug a `wt` failure. See also
`OAI.NumberTheory.BSD.RADCOM.Tactic.WtCore` for the search strategy.

## Rules

* Equations (syntactically Eq) as `wt` lemmas: oriented left to right;
  intended to be syntax-directed reductions, e.g.
  `(f ⊚ g).src = g.src`. Also intended for normalizations like
  `(a * b) * c = a * (b * c)` (strict associativity).
* Iff as `wt` lemma: intended to unfold predicates for the tactic, e.g.
  `f.On X Y ↔ f.src = X ∧ f.tgt = Y`. Use unconditional rules expanding
  to And and/or atoms.
* Otherwise, a `wt` lemma is used for backward chaining.
  E.g. `U ≤ W → V ≤ W → U ⊔ V ≤ W`.
  When its conclusion (syntactically) is a `≤` or `∈`, it supports
  chaining from left: given `U ≤ W`, use a rule yielding `U ≤ V`,
  then solve `V ≤ W` recursively. Composing lemmas should be marked
  `wt_comp` (we mark `le_trans` here); their penultimate premise must
  allow the composition with the rule. E.g.,
  `x ∈ U → U ≤ V → x ∈ V`.

Rule matching, and use of the local context:

* Data parameters of a rule must be determined by syntactic matching
  or by TC inference (for instance parameters). Match equations
  and Iff on LHS, backward rules on conclusion, chaining from left as
  described (`U` determines parameters in that example). See WtCore
  for exact definitional equality behavior and indexing.
* Assumptions of rules can be discharged recursively, except for Iff.

* Local hypotheses (even quantified ones) after Iff-expansion (also
  splitting conjunctions to depth 8 incl Iff expansions) give rules (except Iff).
  E.g., local equations used in L→R direction/LHS-matched.
* `≤` uses `le_trans`, and `wt` tries reflexivity including after
  normalization of both sides by equation rules.
* Normalizes under explicit lambdas (but not in argument types
  or using the argument as a new assumption).
* There's a limited fallback for equations when these rewrites aren't
  confluent (e.g., two hypotheses giving different values for
  `f.src`), including using local equations backwards.
* To prove `x ≤ y`, the tactic (slower second pass) may try first
  inferring a bound of x (with same discrimination-tree head key as y)
  and proving it equals y. The inference may recursively infer bounds in
  hypothesis positions of a matched rule, e.g. type a tensor product
  by typing its factors.

## Forward expansion: wt_fwd

This attribute (also on proof rules) lets `wt` extract facts from
assumptions while still using the original assumptions. For instance
mark a projection from a structure-like predicate, such as
`Below X Y → Bundle X`. The first **explicit** propositional
argument of the rule is matched to a fact; all preceding parameters
(including instance parameters) must be inferable from this match alone.

Precisely, when gathering data from local hypotheses (after splitting
and introducing binders and expanding by Iff as above), try forward
expansion at each leaf by such rules. Recurse into the resulting
facts. Same depth limit 8 on all this expansion. Do *not* have cycles
or lots of rules matching one hypothesis, as this is an eager process
on the local context each time `wt` is called! Use on specific head
symbols. Don't overlap on a premise with Iff-expansion (the latter has
precedence).

## Limitations

This is deliberately limited, not trying full congruence closure or
E-matching. E.g., if the goal is `P X`, and we have hypotheses
`P Y` and `Y = X`, it may not work: the normalization rule `Y → X`
only helps for simplifying *queries*. For `∀` goals, the tactic can
introduce binders (retaining cache, so Prop binders of limited use). Also the size/depth of the search
is limited; keep goals simple, and note that a local hypothesis like
`∀ i, f i = f (i+1)` can interfere with the search.

Especially to keep this reliable under growing imports, please don't
register very general rules (like `le_trans` as a `wt` lemma), rules
that don't make progress towards leaf terms or rules that cause a lot
of irrelevant branching.
-/

attribute [wt] le_refl sup_le inf_le_left inf_le_right
attribute [wt_comp] le_trans

public meta section

open Lean Lean.Elab.Tactic Lean.Parser.Tactic

elab "wt_all_but_first" : tactic => do
  let g ← popMainGoal
  evalTactic (← `(tactic| all_goals wt))
  setGoals (g :: (← getGoals))

/-- As rw, requiring any side goals to be solved by wt. -/
macro "rwₒ" cfg:optConfig rules:rwRuleSeq loc:(location)? : tactic =>
  `(tactic| focus
      rewrite $cfg $rules:rwRuleSeq $[$loc:location]?
      wt_all_but_first
      try with_reducible rfl)
