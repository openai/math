module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Weighted real scores

Unbundled squared norm/pairing for functions on lanes and on graded steps.
We allow zero weights (scores on such coordinates are cost-free). Includes a
linear Euclidean realization for nonnegative weights.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- Weighted pairing of real scores. -/
def wdot (w f g : ι → ℝ) : ℝ :=
  ∑ i, w i * f i * g i

/-- Weighted size. A seminorm for nonnegative weights. -/
def wnorm (w f : ι → ℝ) : ℝ :=
  √(wdot w f f)

/-- Realize scores as vectors with dot product matching the weighted
pairing (for nonnegative weights). -/
def wEuclidean (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun f := WithLp.toLp 2 fun i => √(w i) * f i
  map_add' f g := by ext; simp [mul_add]
  map_smul' c f := by ext; simp [mul_left_comm]

omit [Fintype ι] in
@[simp] lemma wEuclidean_apply (w f : ι → ℝ) (i : ι) :
    wEuclidean w f i = √(w i) * f i := rfl

section
variable (w f g h : ι → ℝ)

lemma wdot_comm : wdot w f g = wdot w g f := by
  unfold wdot
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

@[simp] lemma wdot_zero_left : wdot w 0 f = 0 := by simp [wdot]
@[simp] lemma wdot_zero_right : wdot w f 0 = 0 := by simp [wdot]

lemma wdot_add_left :
    wdot w (f + g) h = wdot w f h + wdot w g h := by
  simp [wdot, mul_add, add_mul, Finset.sum_add_distrib]
lemma wdot_add_right :
    wdot w f (g + h) = wdot w f g + wdot w f h := by
  simp [wdot, mul_add, Finset.sum_add_distrib]

lemma wdot_sub_left :
    wdot w (f - g) h = wdot w f h - wdot w g h := by
  simp [wdot, mul_sub, sub_mul, Finset.sum_sub_distrib]
lemma wdot_sub_right :
    wdot w f (g - h) = wdot w f g - wdot w f h := by
  simp [wdot, mul_sub, Finset.sum_sub_distrib]

@[simp] lemma wdot_neg_left : wdot w (-f) g = -wdot w f g := by
  simp [wdot]
@[simp] lemma wdot_neg_right : wdot w f (-g) = -wdot w f g := by
  simp [wdot]

lemma wdot_smul_left (c : ℝ) :
    wdot w (c • f) g = c * wdot w f g := by
  simp only [wdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma wdot_smul_right (c : ℝ) :
    wdot w f (c • g) = c * wdot w f g := by
  rw [wdot_comm, wdot_smul_left, wdot_comm]

/-- Weighted pairing as a bilinear form. -/
def wdotBilin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (wdot w)
    (by intros; exact wdot_add_left ..)
    (by intros; exact wdot_smul_left ..)
    (by intros; exact wdot_add_right ..)
    (by intros; exact wdot_smul_right ..)

@[simp] lemma wdotBilin_apply : wdotBilin w f g = wdot w f g := rfl

lemma wdot_sum_right {α : Type*} (s : Finset α) (g : α → ι → ℝ) :
    wdot w f (∑ i ∈ s, g i) = ∑ i ∈ s, wdot w f (g i) :=
  map_sum (wdotBilin w f) _ _

lemma wdot_sum_left {α : Type*} (s : Finset α) (g : α → ι → ℝ) :
    wdot w (∑ i ∈ s, g i) f = ∑ i ∈ s, wdot w (g i) f := by
  rw [wdot_comm, wdot_sum_right]
  exact Finset.sum_congr rfl fun _ _ => wdot_comm ..

lemma wdot_self :
    wdot w f f = ∑ i, w i * f i ^ 2 := by
  simp [wdot, sq, mul_assoc]

lemma wnorm_nonneg : 0 ≤ wnorm w f := Real.sqrt_nonneg _

@[simp] lemma wnorm_zero : wnorm w 0 = 0 := by simp [wnorm]
@[simp] lemma wnorm_neg : wnorm w (-f) = wnorm w f := by simp [wnorm]

lemma wnorm_sub_comm : wnorm w (f - g) = wnorm w (g - f) := by
  rw [← wnorm_neg, neg_sub]

end

section Nonneg

variable {w : ι → ℝ} (hw : 0 ≤ w) (f g h : ι → ℝ)
include hw

lemma wdot_self_nonneg : 0 ≤ wdot w f f := by
  rw [wdot_self]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

lemma wnorm_sq : wnorm w f ^ 2 = wdot w f f :=
  Real.sq_sqrt (wdot_self_nonneg hw f)

lemma wnorm_sq_eq_sum : wnorm w f ^ 2 = ∑ i, w i * f i ^ 2 := by
  rw [wnorm_sq hw, wdot_self]

lemma inner_wEuclidean :
    ⟪wEuclidean w f, wEuclidean w g⟫ = wdot w f g := by
  rw [PiLp.inner_apply, wdot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wEuclidean_apply, wEuclidean_apply, Real.inner_apply]
  calc
    _ = (√(w i)) ^ 2 * f i * g i := by ring
    _ = _ := by rw [Real.sq_sqrt (hw i)]

lemma norm_wEuclidean :
    ‖wEuclidean w f‖ = wnorm w f := by
  rw [wnorm, ← inner_wEuclidean hw, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma dist_wEuclidean :
    dist (wEuclidean w f) (wEuclidean w g) = wnorm w (f - g) := by
  rw [dist_eq_norm, ← map_sub, norm_wEuclidean hw]

lemma abs_wdot_le :
    |wdot w f g| ≤ wnorm w f * wnorm w g := by
  rw [← inner_wEuclidean hw, ← norm_wEuclidean hw, ← norm_wEuclidean hw]
  exact abs_real_inner_le_norm ..

lemma wdot_le :
    wdot w f g ≤ wnorm w f * wnorm w g :=
  (le_abs_self _).trans (abs_wdot_le hw f g)

lemma wnorm_add_le :
    wnorm w (f + g) ≤ wnorm w f + wnorm w g := by
  simp only [← norm_wEuclidean hw, map_add]
  exact norm_add_le ..

lemma wnorm_sub_le :
    wnorm w (f - g) ≤ wnorm w f + wnorm w g := by
  simpa only [sub_eq_add_neg, wnorm_neg] using wnorm_add_le hw f (-g)

lemma wnorm_sum_le {α : Type*} (s : Finset α) (g : α → ι → ℝ) :
    wnorm w (∑ i ∈ s, g i) ≤ ∑ i ∈ s, wnorm w (g i) := by
  simp only [← norm_wEuclidean hw, map_sum]
  exact norm_sum_le ..

lemma wnorm_smul (c : ℝ) :
    wnorm w (c • f) = |c| * wnorm w f := by
  simp only [← norm_wEuclidean hw, map_smul, norm_smul, Real.norm_eq_abs]

end Nonneg

section Continuity

variable {α : Type*} [TopologicalSpace α]

@[fun_prop] lemma continuous_wdot {w f g : α → ι → ℝ}
    (hw : Continuous w) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => wdot (w x) (f x) (g x) := by
  unfold wdot
  fun_prop

@[fun_prop] lemma continuous_wnorm {w f : α → ι → ℝ}
    (hw : Continuous w) (hf : Continuous f) :
    Continuous fun x => wnorm (w x) (f x) := by
  unfold wnorm
  fun_prop

end Continuity

end OAI.NumberTheory.BSD
