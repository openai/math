module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Derivative on a vector

`OAI.MathematicalPhysics.NewtonianGravity.Dx x v f df`: the Fréchet derivative of `f` at `x` exists and carries
`v` to `df`. This is a convenience interface for computing explicit formulas.
We track the image of **one** vector instead of propagating CLMs through
long expressions. Often the end goal is just such a formula — or two
formulas if one is checking, say, symplecticity.

The intended use is to write proof terms like `(hx.mul hy).add ...`.
From the result `h`, use `h.eq` to extract the equation with `fderiv` on the left,
or `h.congr _` to change the right hand side by e.g. algebra.

Example:

```lean
open OAI.MathematicalPhysics.NewtonianGravity
example (x v : ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => y.1 * (y.2 + 1)) x v =
      v.1 * (x.2 + 1) + x.1 * v.2 := by
  have h := Dx.id x v
  exact (h.fst.mul (h.snd.add_const 1)).eq
```
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F G H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `f` is differentiable at `x`, with derivative taking `v` to the specified value. -/
inductive Dx (x v : E) (f : E → F) : F → Prop
  | intro {L : E →L[ℝ] F} (h : HasFDerivAt f L x) : Dx x v f (L v)

namespace Dx

variable {x v : E} {f : E → F} {df : F}

theorem diff (hf : Dx x v f df) : DifferentiableAt ℝ f x := by
  obtain ⟨h⟩ := hf
  exact h.differentiableAt

theorem eq (hf : Dx x v f df) : fderiv ℝ f x v = df := by
  obtain ⟨h⟩ := hf
  rw [h.fderiv]

theorem congr (hf : Dx x v f df) {df' : F} (e : df = df') : Dx x v f df' :=
  e ▸ hf

theorem congr_of_eventuallyEq (hf : Dx x v f df) {g : E → F}
    (h : Filter.EventuallyEq (nhds x) g f) : Dx x v g df := by
  obtain ⟨h'⟩ := hf
  exact .intro (h'.congr_of_eventuallyEq h)

protected theorem fderiv (hf : DifferentiableAt ℝ f x) (v : E) : Dx x v f (fderiv ℝ f x v) :=
  .intro hf.hasFDerivAt

theorem mk (hf : DifferentiableAt ℝ f x) (h : fderiv ℝ f x v = df) : Dx x v f df :=
  (Dx.fderiv hf v).congr h

theorem iff :
    Dx x v f df ↔ DifferentiableAt ℝ f x ∧ fderiv ℝ f x v = df :=
  ⟨fun h => ⟨h.diff, h.eq⟩, fun h => mk h.1 h.2⟩

theorem hasFDerivAt {L : E →L[ℝ] F} (h : ∀ v, Dx x v f (L v)) : HasFDerivAt f L x := by
  have he : fderiv ℝ f x = L := ContinuousLinearMap.ext (fun v => (h v).eq)
  rw [← he]
  exact (h 0).diff.hasFDerivAt

theorem comp {g : F → G} {dg : G} (hg : Dx (f x) df g dg) (hf : Dx x v f df) :
    Dx x v (fun y => g (f y)) dg := by
  obtain ⟨h⟩ := hf
  obtain ⟨k⟩ := hg
  exact .intro (k.comp x h)

theorem of_hasDerivAt {g : ℝ → F} {t : ℝ} {dg : F} (h : HasDerivAt g dg t)
    (u : ℝ) : Dx t u g (u • dg) :=
  .intro h.hasFDerivAt

theorem hasDerivAt {g : ℝ → F} {t : ℝ} {dg : F} (h : Dx t 1 g dg) :
    HasDerivAt g dg t := by
  obtain ⟨h'⟩ := h
  exact h'.hasDerivAt

protected theorem id (x v : E) : Dx x v (fun y => y) v :=
  .intro (hasFDerivAt_id x)

theorem const (x v : E) (c : F) : Dx x v (fun _ => c) 0 :=
  .intro (hasFDerivAt_const c x)

theorem clm (x v : E) (L : E →L[ℝ] F) : Dx x v L (L v) :=
  .intro L.hasFDerivAt

theorem clm_comp (hf : Dx x v f df) (L : F →L[ℝ] G) :
    Dx x v (fun y => L (f y)) (L df) :=
  (clm _ _ L).comp hf

section Add

variable {g : E → F} {dg : F}

theorem add (hf : Dx x v f df) (hg : Dx x v g dg) :
    Dx x v (fun y => f y + g y) (df + dg) := by
  obtain ⟨h⟩ := hf
  obtain ⟨k⟩ := hg
  exact .intro (h.add k)

theorem neg (hf : Dx x v f df) : Dx x v (fun y => -f y) (-df) := by
  obtain ⟨h⟩ := hf
  exact .intro h.neg

theorem sub (hf : Dx x v f df) (hg : Dx x v g dg) :
    Dx x v (fun y => f y - g y) (df - dg) := by
  obtain ⟨h⟩ := hf
  obtain ⟨k⟩ := hg
  exact .intro (h.sub k)

theorem add_const (hf : Dx x v f df) (c : F) :
    Dx x v (fun y => f y + c) df :=
  (hf.add (const _ _ c)).congr (add_zero df)

theorem const_add (hf : Dx x v f df) (c : F) :
    Dx x v (fun y => c + f y) df :=
  ((const _ _ c).add hf).congr (zero_add df)

theorem sub_const (hf : Dx x v f df) (c : F) :
    Dx x v (fun y => f y - c) df :=
  (hf.sub (const _ _ c)).congr (sub_zero df)

theorem const_sub (hf : Dx x v f df) (c : F) :
    Dx x v (fun y => c - f y) (-df) :=
  ((const _ _ c).sub hf).congr (zero_sub df)

theorem sum {ι : Type*} {s : Finset ι} {a : ι → E → F} {da : ι → F}
    (ha : ∀ i ∈ s, Dx x v (a i) (da i)) :
    Dx x v (fun y => ∑ i ∈ s, a i y) (∑ i ∈ s, da i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const x v (0 : F)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (Finset.mem_insert_self ..)).add
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

end Add

section Prod

variable {p : E → F × G} {dp : F × G}

theorem fst (hp : Dx x v p dp) : Dx x v (fun y => (p y).1) dp.1 :=
  hp.clm_comp (.fst ℝ F G)

theorem snd (hp : Dx x v p dp) : Dx x v (fun y => (p y).2) dp.2 :=
  hp.clm_comp (.snd ℝ F G)

theorem prodMk {g : E → G} {dg : G} (hf : Dx x v f df) (hg : Dx x v g dg) :
    Dx x v (fun y => (f y, g y)) (df, dg) := by
  obtain ⟨h⟩ := hf
  obtain ⟨k⟩ := hg
  exact .intro (h.prodMk k)

end Prod

section Pi

variable {ι : Type*} [Fintype ι] {Y : ι → Type*}
variable [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

theorem apply {p : E → ∀ i, Y i} {dp : ∀ i, Y i} (hp : Dx x v p dp) (i : ι) :
    Dx x v (fun y => p y i) (dp i) :=
  hp.clm_comp (.proj i)

theorem pi {a : ∀ i, E → Y i} {da : ∀ i, Y i} (ha : ∀ i, Dx x v (a i) (da i)) :
    Dx x v (fun y i => a i y) da :=
  (intro (hasFDerivAt_pi.mpr fun i => (ha i).diff.hasFDerivAt)).congr
    (funext fun i => (ha i).eq)

end Pi

section Bilinear

theorem clm_apply {a : E → F →L[ℝ] G} {da : F →L[ℝ] G}
    (ha : Dx x v a da) (hf : Dx x v f df) :
    Dx x v (fun y => a y (f y)) (da (f x) + a x df) := by
  obtain ⟨h⟩ := hf
  obtain ⟨k⟩ := ha
  rw [add_comm]
  exact .intro (k.clm_apply h)

theorem bilinear {g : E → G} {dg : G} (B : F →L[ℝ] G →L[ℝ] H)
    (hf : Dx x v f df) (hg : Dx x v g dg) :
    Dx x v (fun y => B (f y) (g y)) (B df (g x) + B (f x) dg) :=
  (hf.clm_comp B).clm_apply hg

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {a b : E → A} {da db : A}

theorem mul (ha : Dx x v a da) (hb : Dx x v b db) :
    Dx x v (fun y => a y * b y) (da * b x + a x * db) :=
  bilinear (.mul ℝ A) ha hb

theorem const_mul (ha : Dx x v a da) (c : A) :
    Dx x v (fun y => c * a y) (c * da) :=
  ha.clm_comp ((ContinuousLinearMap.mul ℝ A) c)

theorem mul_const (ha : Dx x v a da) (c : A) :
    Dx x v (fun y => a y * c) (da * c) :=
  ha.clm_comp ((ContinuousLinearMap.mul ℝ A).flip c)

variable [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]

theorem smul (ha : Dx x v a da) (hf : Dx x v f df) :
    Dx x v (fun y => a y • f y) (da • f x + a x • df) := by
  obtain ⟨h⟩ := ha
  obtain ⟨k⟩ := hf
  rw [add_comm]
  exact .intro (h.smul k)

theorem const_smul (hf : Dx x v f df) (c : A) :
    Dx x v (fun y => c • f y) (c • df) :=
  ((const _ _ c).smul hf).congr (by rw [zero_smul, zero_add])

theorem smul_const (ha : Dx x v a da) (c : F) :
    Dx x v (fun y => a y • c) (da • c) :=
  (ha.smul (const _ _ c)).congr (by rw [smul_zero, add_zero])

end Bilinear

theorem pow {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] {a : E → A} {da : A}
    (ha : Dx x v a da) (n : ℕ) :
    Dx x v (fun y => a y ^ n) (n * a x ^ (n - 1) * da) := by
  obtain ⟨h⟩ := ha
  rw [← nsmul_eq_mul]
  exact .intro (h.pow n)

section Field

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
variable {a b : E → K} {da db : K}

theorem postcomp (ha : Dx x v a da) {g : K → K} {g' : K} (hg : HasDerivAt g g' (a x)) :
    Dx x v (fun y => g (a y)) (g' * da) := by
  rw [mul_comm]
  exact (intro (hg.hasFDerivAt.restrictScalars ℝ)).comp ha

theorem inv (ha : Dx x v a da) (h : a x ≠ 0) :
    Dx x v (fun y => (a y)⁻¹) (-da / a x ^ 2) :=
  (ha.postcomp (hasDerivAt_inv h)).congr (by rw [div_eq_mul_inv, neg_mul, neg_mul, mul_comm])

theorem div_const (ha : Dx x v a da) (c : K) :
    Dx x v (fun y => a y / c) (da / c) := by
  simp only [div_eq_mul_inv]
  exact ha.mul_const _

theorem div (ha : Dx x v a da) (hb : Dx x v b db) (h : b x ≠ 0) :
    Dx x v (fun y => a y / b y) ((da * b x - a x * db) / b x ^ 2) := by
  simp only [div_eq_mul_inv]
  refine (ha.mul (hb.inv h)).congr ?_
  field_simp
  ring

end Field

section Real

variable {a : E → ℝ} {da : ℝ}

theorem exp (ha : Dx x v a da) :
    Dx x v (fun y => Real.exp (a y)) (Real.exp (a x) * da) :=
  ha.postcomp (Real.hasDerivAt_exp _)

theorem log (ha : Dx x v a da) (h : a x ≠ 0) :
    Dx x v (fun y => Real.log (a y)) (da / a x) :=
  (ha.postcomp (Real.hasDerivAt_log h)).congr (by rw [div_eq_mul_inv, mul_comm])

theorem sin (ha : Dx x v a da) :
    Dx x v (fun y => Real.sin (a y)) (Real.cos (a x) * da) :=
  ha.postcomp (Real.hasDerivAt_sin _)

theorem cos (ha : Dx x v a da) :
    Dx x v (fun y => Real.cos (a y)) (-Real.sin (a x) * da) :=
  ha.postcomp (Real.hasDerivAt_cos _)

theorem sqrt (ha : Dx x v a da) (h : a x ≠ 0) :
    Dx x v (fun y => Real.sqrt (a y)) (da / (2 * Real.sqrt (a x))) :=
  (ha.postcomp (Real.hasDerivAt_sqrt h)).congr (by rw [one_div, div_eq_mul_inv, mul_comm])

theorem rpow_const (ha : Dx x v a da) {p : ℝ} (h : a x ≠ 0 ∨ 1 ≤ p) :
    Dx x v (fun y => a y ^ p) (p * a x ^ (p - 1) * da) :=
  ha.postcomp (Real.hasDerivAt_rpow_const h)

theorem ofReal (ha : Dx x v a da) :
    Dx x v (fun y => (a y : ℂ)) (da : ℂ) :=
  ha.clm_comp Complex.ofRealCLM

end Real

section Complex

open scoped ComplexConjugate
variable {a : E → ℂ} {da : ℂ}

theorem re (ha : Dx x v a da) : Dx x v (fun y => (a y).re) da.re :=
  ha.clm_comp Complex.reCLM

theorem im (ha : Dx x v a da) : Dx x v (fun y => (a y).im) da.im :=
  ha.clm_comp Complex.imCLM

theorem «conj» (ha : Dx x v a da) : Dx x v (fun y => conj (a y)) (conj da) :=
  ha.clm_comp Complex.conjCLE.toContinuousLinearMap

theorem cexp (ha : Dx x v a da) :
    Dx x v (fun y => Complex.exp (a y)) (Complex.exp (a x) * da) :=
  ha.postcomp (Complex.hasDerivAt_exp _)

end Complex

section Inner

open scoped RealInnerProductSpace
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {a b : E → Y} {da db : Y}

protected theorem inner (ha : Dx x v a da) (hb : Dx x v b db) :
    Dx x v (fun y => ⟪a y, b y⟫) (⟪da, b x⟫ + ⟪a x, db⟫) :=
  bilinear (innerSL ℝ) ha hb

theorem norm_sq (ha : Dx x v a da) :
    Dx x v (fun y => ‖a y‖ ^ 2) (2 * ⟪a x, da⟫) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact (ha.inner ha).congr (by rw [real_inner_comm, two_mul])

theorem norm (ha : Dx x v a da) (h : a x ≠ 0) :
    Dx x v (fun y => ‖a y‖) (⟪a x, da⟫ / ‖a x‖) := by
  have h' := ha.norm_sq.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero' ℝ)] using h'

end Inner

end Dx

end OAI.MathematicalPhysics.NewtonianGravity
