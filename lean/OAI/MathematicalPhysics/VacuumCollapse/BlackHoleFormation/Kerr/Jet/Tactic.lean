module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.AD
public meta import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.AD

/-!
# Field notation and differentiation

These tools are especially for a calculation involving several operations; for a
single step the lemmas in Jet.Deriv can be simpler.

* `jet% x => body` (or `jet% x : z => body` to specify zone) writes the field
  by a pointwise expression: `Jet.mk (fun x => body) ...`. Body elaborates with
  an instance of `UIdx` and `x : z.Loc`. `jet_smooth` tries to prove smoothness.
* `jet_diff` (or `jet_diff [defsToUnfold]`) tries to push directional derivatives
  `D` and partial derivatives `P` through operations. Works at **field level**:
  replaces a differentiated field with `Jet.mk` of the pointwise derivative formula.
  Also simplifies field evaluations (see `jet_eval`, a simp set). These are rewrites,
  using `simp only`. You can use `at h`. If you first want to reduce a field identity
  to a pointwise one, try `refine Jet.ext fun x => ?_`.

For example:

```lean
noncomputable section

open Ultra Jet
open scoped FastInstances FastInstances.Normed

variable {z : Zone}

def load (a u : Jet z ℝ) : Jet z (V 4) :=
  jet% x => fun i => a x * P i u x

example (a u : Jet z ℝ) (j : Fin 4) :
    P j (load a u) =
      jet% x => fun i => P j a x * P i u x + a x * P j (P i u) x := by
  jet_diff [load]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

example (v : Jet z E) (B : E →L[ℝ] E →L[ℝ] E)
    (Z : Jet z (V 4)) [UIdx] (x : z.Loc) :
    D Z (jet% y => B (v y) (v y)) x =
      B (D Z v x) (v x) + B (v x) (D Z v x) := by
  jet_diff
```

### Supported idioms

Use real normed spaces in Type with canonical, synthesizable instances. Write out
pointwise calculations in ordinary direct style.

* Constants (may depend on the index), `x.val`, evaluation `f x` on existing fields.
* Addition, subtraction, negation, pairing, projections, scalar multiplication (real;
  also nat/int when scalar independent of x), real multiplication, real powers (nat
  exponent independent of x), real division by denominator independent of x.
* Arrays (functions on finite index types, plain homogeneous): lambda and evaluation
  at index independent of x. Finite sum over a type with Fintype. Ordinary ite on
  an independent condition. Real dotProduct. `![...]`. Prefer plain functions to
  Matrix etc.
* Application of a continuous linear map (itself can vary).
* Custom operations: tag a lemma with `@[jet_rule]`. See Jet.Rules for forms and
  Jet.Operations for examples. E.g.
  `@[jet_rule] lemma ... : Jet.Bilinear (myOp params)` (or
  `IsBilinearMap ℝ (myOp params)` in finite dimensions). For a nonlinear smooth
  unary operation, use `ContDiff ℝ ∞ (myOp params)`; the derivative will be written
  with `fderiv`. Make sure any instances required by your lemma are reasonable
  (e.g., avoid a spurious `[UIdx]` parameter).
* Can tag a definition `@[jet_def]` so the tactics can look through it.
* In differentiating, a field may be:
  * built with `jet%` or field operations;
  * an uninterpreted atom, derivative left as-is;
  * a definition being unfolded.
  In particular, `Jet.of` and `Jet.post` are treated as atoms here: use separate
  lemmas when needed. E.g., one can use `Jet.D_post`. Only the two derivative
  operations `D` and `P` are recognized; reduce `Ds` etc. manually if desired.

### Limitations

Intended for controlled expressions, not arbitrary simp calls or difficult parsing.
* Use the FastInstances scopes (above). With deeply nested CLMs can still get
  expensive or need e.g. `set_option maxSynthPendingDepth 5`.
* Avoid very large expansions (especially many nested derivatives).
* Shape matters; e.g. `x.val` fine, `f x` fine, but not general use of `x`. Use small
  types with canonical instances and uncomplicated operations, no metavariables.
  As usual for `simp`, prefer a simple context (e.g. do intros before running the tactic;
  keep needed instances available outside binders).
* Unsupported calculations / unusual instance paths may get hard-to-read errors
  or slowdowns (including at the kernel).
* `jet_diff` inherits simp limitations, e.g. can skip some occurrences. Avoid looping
  simp/unfold rules. Full expansion is
  `simp only [Jet.AD.diffD, Jet.AD.diffP, jet_eval, ...]`, also usable in e.g. conv.
* `jet_eval` intentionally omits `run_of`, `run_post`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

open scoped AD Parse

attribute [jet_eval]
  run_const run_coord run_pair run_fst run_snd run_pi run_get run_ap run_map run_bilin
  run_zero run_add run_neg run_sub run_nsmul run_zsmul run_real_smul run_smul
  run_one run_mul run_pow run_natCast run_intCast run_ofNat run_algebraMap run_sum

attribute [jet_def] map bilin

public meta section

open Lean Parser Elab Tactic

/-- Solve a `Zone.Smooth` goal consisting of recognized operations. -/
scoped elab "jet_smooth" : tactic => liftMetaTactic fun g => do
  AD.solveSmooth g
  return []

/-- Build a `Jet` by a pointwise formula. -/
scoped syntax "jet% " binderIdent (" : " term)? " => " term : term
macro_rules
  | `(jet% $x $[: $z]? => $e) =>
    let x : Term := ⟨x.raw[0]⟩
    match z with
    | none => `(Jet.mk (fun $x => $e) (by jet_smooth))
    | some z => `(Jet.mk (z := $z) (fun $x => $e) (by jet_smooth))

open Lean.Parser.Tactic

/-- Push `Jet.D` and `Jet.P` through recognized operations. -/
scoped syntax "jet_diff" (" [" simpLemma,* "]")? (location)? : tactic
macro_rules
  | `(tactic| jet_diff $[[$ds,*]]? $[$loc]?) => do
    let ds := (ds.map (·.getElems)).getD #[]
    `(tactic| simp only [AD.diffD, AD.diffP, OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.AD.jet_eval, $ds,*] $[$loc]?)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
