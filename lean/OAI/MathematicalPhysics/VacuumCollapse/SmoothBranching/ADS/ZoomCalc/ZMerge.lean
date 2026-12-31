module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin

/-!
# Zoom integral tactic

`zmerge μ` tries to express each side as an integral in μ, combining
integrals where needed by linearity. The tactic works in scalar K and
handles:

* `x = y`: reduces to pointwise equality of the integrands on μ.set.
* `x ≤ y`, `|x| ≤ y`: when μ is `Pos` and `Finite` and we have
  `GenericTheory`, produces three goals: pointwise inequality (with abs
  in the second variant), `LiftsOn` of left integrand, `LiftsOn` of right.
* `Price p x`: just changes the argument x into one integral.

Use `zmerge μ with h`, given `h : μ.mass = 1`, to allow arbitrary
constants among the terms. See examples at end.

Conventions and limitations:

* Syntax-based, for ordinary small targets in standard K notation.
  Unfold target definitions first (integrals, mass and arithmetic should
  be visible; use the same expression μ). No metavariables.
* Pulls across addition/subtraction (both terms must work), multiplication
  (through one factor; prefers pulling a nontrivial integral on the left
  to pulling one on the right), division (through numerator), negation.
  Looks for integrals and `μ.mass` (integral of 1). Can also treat 0 as a
  zero integral in an additive slot.
* In a ≤ goal with LHS syntactically abs, always tries to bound by integrating
  abs of the integrand (even if one could absorb the LHS as a constant).

This file also has an optional `zread` rule for an integral in a fixed
finite measure, via samples.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge

set_option autoImplicit false

noncomputable section
section
open Ultra

variable [Zoom] [GenericTheory]
variable {A R : Type} [Reps A R]

open scoped ZRead

public theorem reads_sum
    {B S : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {μ : MeasureZ A} [h : μ.Finite] {f : A → B} {g : Hy (R → S)}
    (hfg : ModelsOn f g μ.set) :
    Reads (integralZ μ f) (Rule.eval h.exists_samples.choose g) :=
  h.exists_samples.choose_spec.reads hfg

attribute [local zread] reads_sum

example (μ ν : MeasureZ K) [μ.Finite] [ν.Finite] (f : K → K → K)
    (hf : LiftsOn (fun p => f p.1 p.2) (μ.set ×ˢ ν.set)) :
    LiftsOn (fun p => ∫ᶻ a, (∫ᶻ b, (a+b)^2*f p.1 b - f a p.2 ∂ν) ∂μ)
      (μ.set ×ˢ ν.set) := by
  zread [hf]
  · exact fun _ h _ g => ⟨h.1, g⟩
  · exact fun _ h _ g => ⟨g, h.2⟩

end

section

public section

variable {A : Type} [Zoom]

def Pull (μ : MeasureZ A) (x : K) (f : A → K) : Prop :=
  x = integralZ μ f

theorem leaf (μ : MeasureZ A) (f : A → K) : Pull μ (integralZ μ f) f := Eq.refl _
theorem mass (μ : MeasureZ A) : Pull μ μ.mass (fun _ => 1) := Eq.refl _
theorem zero (μ : MeasureZ A) : Pull μ 0 (fun _ => 0) := by simp [Pull]
theorem const (μ : MeasureZ A) (h : μ.mass = 1) (x : K) : Pull μ x (fun _ => x) := by
  rw [Pull, integralZ_const, h, one_smul]

variable {μ : MeasureZ A} {x y : K} {f g : A → K}

theorem add (h : Pull μ x f) (k : Pull μ y g) : Pull μ (x+y) (fun a => f a + g a) :=
  (congrArg₂ (·+·) h k).trans (integralZ_add μ f g).symm

theorem sub (h : Pull μ x f) (k : Pull μ y g) : Pull μ (x-y) (fun a => f a - g a) :=
  (congrArg₂ (·-·) h k).trans (integralZ_sub μ f g).symm

theorem neg (h : Pull μ x f) : Pull μ (-x) (fun a => -f a) :=
  (congrArg Neg.neg h).trans (integralZ_neg μ f).symm

theorem mul_left (x : K) (h : Pull μ y g) : Pull μ (x*y) (fun a => x*g a) :=
  (congrArg (x * ·) h).trans (integralZ_const_mul μ x g).symm

theorem mul_right (h : Pull μ x f) (y : K) : Pull μ (x*y) (fun a => f a*y) :=
  (congrArg (· * y) h).trans (integralZ_mul_const μ f y).symm

theorem div (h : Pull μ x f) (y : K) : Pull μ (x/y) (fun a => f a/y) := by
  simp only [div_eq_mul_inv]
  exact mul_right h _

theorem eq (h : Pull μ x f) (k : Pull μ y g)
    (e : ∀ a ∈ μ.set, f a = g a) : x = y :=
  Eq.trans h ((integralZ_congr e).trans (Eq.symm k))

theorem pullPrice (p : ℝ) (h : Pull μ x f)
    (e : Price p (integralZ μ f)) : Price p x :=
  Eq.mpr (congrArg (Price p) h) e

variable [GenericTheory] {R : Type} [Reps A R] [μ.Pos] [μ.Finite]

theorem le (h : Pull μ x f) (k : Pull μ y g)
    (e : ∀ a ∈ μ.set, f a ≤ g a)
    (hf : LiftsOn f μ.set) (hg : LiftsOn g μ.set) : x ≤ y :=
  Eq.trans_le h ((integralZ_mono hf.integrableZ hg.integrableZ e).trans_eq (Eq.symm k))

theorem abs_le (h : Pull μ x f) (k : Pull μ y g)
    (e : ∀ a ∈ μ.set, |f a| ≤ g a)
    (hf : LiftsOn f μ.set) (hg : LiftsOn g μ.set) : |x| ≤ y := by
  unfold Pull at *
  rw [h, k]
  exact (abs_integralZ_le_integralZ_abs hf.integrableZ).trans
    (integralZ_mono hf.abs.integrableZ hg.integrableZ e)

open Lean Meta Elab Tactic

meta section

structure ParserInput where
  meas : Expr
  unit : Option Expr

def fallback (c : ParserInput) (e : Expr) (p : Option Expr) : MetaM (Option Expr) := do
  if p.isSome then return p
  if e.nat? == some 0 then
    return some (← mkAppM ``zero #[c.meas])
  let some u := c.unit | return none
  return some (← mkAppM ``ZMerge.const #[c.meas, u, e])

/-- Return `none` if not expressible or if just constant. -/
partial def parse (c : ParserInput) (e : Expr) : MetaM (Option Expr) := withIncRecDepth do
  checkSystem "zmerge"
  match_expr e.headBeta with
  | integralZ _ _ _ _ _ _ _ _ m f =>
    if ← withReducible <| isDefEq c.meas m then
      return some (← mkAppM ``leaf #[c.meas, f])
    return none
  | MeasureZ.mass _ _ m =>
    if ← withReducible <| isDefEq c.meas m then
      return some (← mkAppM ``mass #[c.meas])
    return none
  | Neg.neg _ _ x =>
    let some p ← parse c x | return none
    return some (← mkAppM ``neg #[p])
  | HAdd.hAdd _ _ _ _ x y => addCase ``add x y
  | HSub.hSub _ _ _ _ x y => addCase ``sub x y
  | HMul.hMul _ _ _ _ x y =>
    if let some p ← parse c x then
      return some (← mkAppM ``mul_right #[p, y])
    if let some q ← parse c y then
      return some (← mkAppM ``mul_left #[x, q])
    return none
  | HDiv.hDiv _ _ _ _ x y =>
    let some p ← parse c x | return none
    return some (← mkAppM ``div #[p, y])
  | _ => return none
where
  addCase (n : Name) (x y : Expr) : MetaM (Option Expr) := do
    let p ← parse c x
    let q ← parse c y
    if p.isNone && q.isNone then return none
    let some a ← fallback c x p | return none
    let some b ← fallback c y q | return none
    return some (← mkAppM n #[a, b])

def parseTarget (c : ParserInput) (e : Expr) : MetaM Expr := do
  match_expr e with
  | Eq _ x y => rel ``eq x y
  | LE.le _ _ x y =>
    match_expr x with
    | abs _ _ _ x' => rel ``abs_le x' y
    | _ => rel ``le x y
  | Price _ _ p x =>
    if x.headBeta.consumeMData.isAppOf ``integralZ then throwError "already an integral"
    let some q ← parse c x | throwError "cannot combine"
    mkAppM ``pullPrice #[p, q]
  | _ => throwError "expected =, ≤, or Price"
where
  rel (n : Name) (x y : Expr) : MetaM Expr := do
    let p ← parse c x
    let q ← parse c y
    if p.isNone && q.isNone then throwError "cannot pull integral on either side"
    let some a ← fallback c x p | throwError "cannot pull integral: {x}"
    let some b ← fallback c y q | throwError "cannot pull integral: {y}"
    mkAppM n #[a, b]

/-- Combine terms into one integral and reduce to pointwise facts; see
module documentation. Targets: (=), (≤), Price on K. Optional
`zmerge μ with h` where `h : μ.mass = 1`, for absorbing constants. -/
scoped syntax "zmerge " term:max (" with " term)? : tactic

elab_rules : tactic
 | `(tactic| zmerge $m $[with $u]?) => withMainContext do
  let meas ← instantiateMVars (← elabTerm m none)
  let unit ← u.mapM fun u => do
    let mass ← mkAppM ``MeasureZ.mass #[meas]
    let one ← mkNumeral (← inferType mass) 1
    instantiateMVars (← elabTermEnsuringType u (← mkEq mass one))
  let target ← instantiateMVars (← getMainTarget)
  if target.hasExprMVar || meas.hasExprMVar || unit.any Expr.hasExprMVar then
    throwError "metavariables"
  let p ← parseTarget ⟨meas, unit⟩ target
  let goals ← (← getMainGoal).apply p
  replaceMainGoal (← goals.mapM fun g => do g.change (← Core.betaReduce (← g.getType)))

end
end
end

variable [Zoom] [GenericTheory] (μ : MeasureZ K) [μ.Pos] [μ.Finite]

example (h : μ.mass = 1) (b : K) (f : K → K) (hf : LiftsOn f μ.set) :
    |integralZ μ f - b| ≤ ∫ᶻ x, |f x - b| ∂μ := by
  zmerge μ with h
  · exact fun _ _ => le_rfl
  · exact hf.sub (.const _)
  · exact (hf.sub (.const _)).abs

example : (0:K) ≤ integralZ μ (fun _ => 0) := by
  zmerge μ
  · exact fun _ _ => le_rfl
  · exact .const _
  · exact .const _

omit [GenericTheory] [μ.Pos] [μ.Finite] in
example (b : K) (f g : K → K) :
    b * integralZ μ f - integralZ μ g =
      (∫ᶻ x, b * f x - g x - b ∂μ) + μ.mass * b := by
  zmerge μ
  intro x _
  rw [one_mul, sub_add_cancel]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
