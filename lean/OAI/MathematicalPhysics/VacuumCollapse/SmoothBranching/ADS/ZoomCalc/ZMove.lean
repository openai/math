module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove.ExteriorBaseZMoveCore

/-!
# `zmove`: lifts & arcs

Use `zmove` or `zmove [rules]` to prove `LiftsOn`, `Arc` and `Hol`. Supply
the facts about your variables explicitly, e.g. `zmove [hx, hy]`. In
particular it makes fairly free use of n-ary liftability declarations,
including the joint-lift rules common in this development; it can
compose them, nest them, pass through functional parameters. See the
end of file for examples. There can be remaining goals, e.g. conditions
to use rules on certain domains (for some of these, see `zside` below).

Comparison: if also working with specific models or readings from the
raw types, see instead `zread` (import `ZRead`). They have different
rulesets. `zmove` works directly at the K level.

* Rules are `∀ ..., LiftsOn ...`, `∀ ..., Arc ...`, `∀ ..., Hol ...`.
  In particular, you can specify domain conditions in the premises
  of your rules. Keep all parameters on the outside, i.e. use explicit
  ∀, not an abbreviation hiding it.
* Also accepts abbreviations of these conclusions, like `Lifts`, or
  joint liftability like `Pack.LiftPacket`. Other definitions must be
  unfolded first.
* Supply rules via tactic arguments (tried first, in the order
  given); holes and implicits can generalize. E.g.
  `zmove [ElemTheory.arc_log (p := ...), hx]`. To disable argument
  elaboration, use `@`, e.g. `zmove [@LiftsOn.integralZ_finite, ...]`
  with the corresponding imports.
* Or register rules via the `zmove` attribute. When doing this within
  the project, please prefer local or scoped attributes for stability.
* Some built-in rules e.g. arithmetic and sums (see below).
* Can also use ordinary rewrite lemmas `∀ ..., e = ...` to transform
  expressions with a particular head. These must be unconditional.
  E.g. uses `div_eq_mul_inv` and `Pi.add_apply`.
* The target can have leading binders. `Hol` expands to the arc test.
  Hypotheses introduced this way by the tactic (not arbitrary locals)
  can also serve as rules for liftability and arcs.

### Search notes

Deterministic after matching a rule; no backtracking through premises.
Goal shouldn't have metavariables. Rule arguments should be inferable
from the conclusion, instances, or independent proof goals.

Lookup by fixed **head and arity** (of the body of the expression moved;
expand `Function.uncurry` and composition there). Don't rely on unfolding
unrelated heads. Like `zread`, matching is heuristic; use the same
notation/instances in goal and pattern and try to arrange that
higher-order patterns match syntactically.

* On trying a rule, first try matching directly; then try composing.
  Composition works with lift rules and hol rules (applied on an arc),
  not arc rules (arcs can't in general be composed). Use apparent input
  projections, e.g. explicit `.1`, `.2`, on the rule side if taking
  multiple arguments.
* Especially supports lift rules for an operation (say, on functions)
  with joint lifts parametrized on any `s : Set P`, where the domain
  for the joint lift is `P × ...`. The tactic can compose such a rule
  at `P` := the current domain and `s` := the current set.
* No exact-arity application? Can also use shorter-prefix rewrites;
  project from shorter-prefix array rules (fixed indices; or for
  lifts, also moving `Fin` indices); η-expand towards longer rules
  or to handle lambdas. Note the arity priorities here can take
  precedence over rule order. Avoid λ itself as rule key if possible.
* Not intended for huge expressions. For speed on repeated patterns
  consider making larger rules (e.g. for a particular operation at a
  particular type where typeclass inference is expensive).

### `zside`

Optional, independent little tactic for some common side goals,
especially mapping into and out of product regions. E.g.
`zmove [hx, hy] <;> zside`, or `... <;> try zside [memX, memY]`.

`zside` or `zside [facts]` tries to close one goal by direct
applications of the facts left to right, also using hypotheses
it introduces (not arbitrary locals). No backtracking after
a match; put more specific facts first, and use consistent
spellings. Exposes function mapping (`Set.MapsTo`) and some
set memberships (`×ˢ`, preimage, univ, Set.ofPred),
and splits conjunctions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

open scoped ZMove ZMove.Side
open scoped ComplexConjugate

namespace LiftsOn

attribute [zmove] fst snd pair
attribute [zmove] add neg sub sum mul smul pow inv
attribute [zmove] abs max min sqrt sin cos phase wave
attribute [zmove] ofK mk re im «conj» norm normSq csqrt
attribute [zmove] exp cexp log rlog flatGlue smoothTransition
attribute [zmove] coord linear
attribute [zmove low] matMul mulVec

end LiftsOn

namespace Arc

attribute [zmove] fst snd pair
attribute [zmove] smul' smul add neg sub sum mul pow
attribute [zmove] linear
attribute [zmove] re im mk ofK

end Arc

namespace ElemTheory

attribute [zmove] arc_sin arc_cos arc_phase arc_wave arc_exp arc_cexp
attribute [zmove] arc_flatGlue arc_smoothTransition

end ElemTheory

attribute [zmove] Pi.add_apply Pi.neg_apply Pi.sub_apply Pi.mul_apply Pi.smul_apply Pi.pow_apply
attribute [zmove] Pi.inv_apply Pi.zero_apply Pi.one_apply Finset.sum_apply
attribute [zmove] Matrix.of_apply
attribute [zmove] div_eq_mul_inv

namespace ZMove

@[zmove] theorem arcConj [Zoom] {f : K → KC} (h : Arc f) : Arc (fun t => conj (f t)) := by
  simpa only [arc_kc_iff, KC.conj_re, KC.conj_im] using And.intro h.re h.im.neg

@[zmove] theorem arcNormSq [Zoom] {f : K → KC} (h : Arc f) : Arc (fun t => (f t).normSq) := by
  simp only [KC.normSq_apply]
  exact (h.re.pow 2).add (h.im.pow 2)

attribute [zmove] Matrix.transpose_apply Matrix.submatrix_apply

section
variable {X R A B ι : Type} [Reps X R] [Reps A B] {s : Set X}

@[zmove]
theorem liftCons {n : ℕ} {h : X → A} {v : X → Fin n → A}
    (a : LiftsOn h s) (b : LiftsOn v s) :
    LiftsOn (fun x => Matrix.vecCons (h x) (v x)) s := by
  apply LiftsOn.pi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Matrix.cons_val_zero] using a
  | succ i => simpa only [Matrix.cons_val_succ] using b.apply i

@[zmove]
theorem liftDot [Fintype ι] [AddCommGroup A] [AddCommGroup B] [RepsGroup A B]
    [Mul A] [Mul B] [RepsMul A B]
    {v w : X → ι → A} (a : LiftsOn v s) (b : LiftsOn w s) :
    LiftsOn (fun x => v x ⬝ᵥ w x) s :=
  LiftsOn.sum fun i _ => (a.apply i).mul (b.apply i)

@[zmove]
theorem liftIf (c : Prop) (d : Decidable c) {v w : X → A}
    (a : c → LiftsOn v s) (b : ¬ c → LiftsOn w s) :
    LiftsOn (fun x => if c then v x else w x) s := by
  by_cases h : c
  · simpa only [ite_eq_left h] using a h
  · simpa only [ite_eq_right h] using b h

end

section
variable [Zoom] {A ι : Type} [Arcs A]

@[zmove]
theorem arcCons {n : ℕ} {h : K → A} {v : K → Fin n → A}
    (a : Arc h) (b : Arc v) : Arc (fun t => Matrix.vecCons (h t) (v t)) := by
  apply arcPi
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Matrix.cons_val_zero] using a
  | succ i => simpa only [Matrix.cons_val_succ] using b.apply i

@[zmove]
theorem arcDot [Fintype ι] [Ring A] [Module K A] [Prices A] [Cart A]
    [IsScalarTower K A A] [SMulCommClass K A A]
    {v w : K → ι → A} (a : Arc v) (b : Arc w) :
    Arc (fun t => v t ⬝ᵥ w t) :=
  Arc.sum fun i _ => (a.apply i).mul (b.apply i)

@[zmove]
theorem arcIf (c : Prop) (d : Decidable c) {v w : K → A}
    (a : c → Arc v) (b : ¬ c → Arc w) :
    Arc (fun t => if c then v t else w t) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using a h
  · simpa only [ite_eq_right h] using b h

end

end ZMove

/-! ## Examples -/

variable [Zoom]

example {f : K → K} (hf : Arc f) : Arc (fun t => (f t ^ 2 + t) / 7) := by
  zmove [hf]

example {X R : Type} [Reps X R] {s : Set X} {v : X → K}
    {f : K → X → Fin 3 → K} (hv : LiftsOn v s)
    (hf : LiftsOn (Function.uncurry f) (Set.univ ×ˢ s)) :
    LiftsOn (fun x => ∑ i, f (v x) x i) s := by
  zmove [hf, hv]
  -- maps into the region for f
  zside

example {X R : Type} [Reps X R] {s : Set X}
    (Op : (K → K) → (K → K))
    (rule : ∀ {A B : Type} [Reps A B] {u : Set A} {f : A → K → K},
      LiftsOn (fun p : A × K => f p.1 p.2) (Prod.fst ⁻¹' u) →
      LiftsOn (fun p : A × K => Op (f p.1) p.2) (Prod.fst ⁻¹' u))
    {g : X → K → K} (hg : LiftsOn (Function.uncurry g) (Prod.fst ⁻¹' s))
    {v : X → K} (hv : LiftsOn v s) :
    LiftsOn (fun x => Op (Op (g x)) (v x)) s := by
  zmove [@rule, hg, hv]
  zside

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
