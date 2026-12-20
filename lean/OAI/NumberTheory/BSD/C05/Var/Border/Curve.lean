module
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Width
public import OAI.NumberTheory.BSD.C04.Herm.Norm
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Order.Star.Real

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Plot

open Filter
open scoped Topology

variable {ι : Bool → Type}

variable (f : DWidth ι → ℝ) (A : DWidth ι) (b : Bool) (c : ι b → ℝ) (s : ℝ)

/-- Curve mass expression. -/
def curve : ℝ :=
  if 0 < s then s * f (A - DWidth.single b (s⁻¹ • Herm.outer c)) else 0

/-- Asymptotic intercept of curve mass. -/
def chi : ℝ :=
  s * f A + derivWithin (fun t : ℝ => f (A - DWidth.single b (t • Herm.outer c))) (Set.Ici 0) 0

theorem curve_pos {s : ℝ} (hs : 0 < s) :
    curve f A b c s = s * f (A - DWidth.single b (s⁻¹ • Herm.outer c)) := ite_eq_left hs

theorem curve_nonpos {s : ℝ} (hs : s ≤ 0) :
    curve f A b c s = 0 := ite_eq_right (not_lt.mpr hs)

theorem chi_add (t : ℝ) :
    chi f A b c (s + t) = chi f A b c s + t * f A := by
  rw [chi, chi, add_mul]
  ac_rfl

theorem curve_flat :
    curve f A b 0 s = max s 0 * f A := by
  rcases le_or_gt s 0 with h|h
  · rw [curve_nonpos _ _ _ _ h, max_eq_right h, zero_mul]
  · have hz : Herm.outer (0 : ι b → ℝ) = 0 := Herm.mat_injective (by simp)
    rw [curve_pos _ _ _ _ h, max_eq_left h.le, hz, smul_zero, DWidth.single_zero, sub_zero]

theorem chi_flat : chi f A b 0 s = s * f A := by
  have hz : Herm.outer (0 : ι b → ℝ) = 0 := Herm.mat_injective (by simp)
  simp [chi, hz, DWidth.single_zero]

variable [∀ b, Finite (ι b)] {f A}

private theorem step_le (A : DWidth ι) {t : ℝ} (ht : 0 ≤ t) :
    A - DWidth.single b (t • Herm.outer c) ≤ A :=
  sub_le_self _ (DWidth.single_nonneg
    (Herm.nonneg_iff.mpr ((Matrix.posSemidef_vecMulVec_self_star c).smul ht)))

variable {L : DWidth ι →L[ℝ] ℝ}

theorem curve_deriv (h : HasFDerivWithinAt f L (Set.Iic A) A) :
    HasDerivWithinAt (fun t : ℝ => f (A - DWidth.single b (t • Herm.outer c)))
      (L (-DWidth.single b (Herm.outer c))) (Set.Ici 0) 0 := by
  apply h.comp_hasDerivWithinAt_of_eq
  · simp only [DWidth.single_smul]
    apply HasDerivAt.hasDerivWithinAt
    apply HasDerivAt.const_sub
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (DWidth.single (ι := ι) b (Herm.outer c))
  · exact fun _ ht => step_le b c A ht
  · simp [DWidth.single_zero]

theorem chi_eq (h : HasFDerivWithinAt f L (Set.Iic A) A) :
    chi f A b c s = s * f A + L (-DWidth.single b (Herm.outer c)) := by
  rw [chi, (curve_deriv b c h).derivWithin (uniqueDiffWithinAt_Ici _)]

theorem tendsto_curve (h : DifferentiableWithinAt ℝ f (Set.Iic A) A) :
    Tendsto (fun t => curve f A b c (s + t) - t * f A) atTop (𝓝 (chi f A b c s)) := by
  rw [chi_eq b c s h.hasFDerivWithinAt]
  have d := curve_deriv b c h.hasFDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at d
  have top : Tendsto (fun t => s + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  apply ((d.comp (tendsto_inv_atTop_nhdsGT_zero.comp top)).const_add (s * f A)).congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with t ht
  simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv, zero_smul,
    DWidth.single_zero, smul_eq_mul]
  rw [curve_pos _ _ _ _ ht]
  ring

theorem chi_le (h : DifferentiableWithinAt ℝ f (Set.Iic A) A) (hm : Monotone f) :
    chi f A b c s ≤ s * f A := by
  apply le_of_tendsto (tendsto_curve b c s h)
  filter_upwards [eventually_gt_atTop (-s)] with t ht
  have hs : 0 < s + t := neg_lt_iff_pos_add'.mp ht
  rw [curve_pos _ _ _ _ hs, sub_le_iff_le_add, ← add_mul]
  exact mul_le_mul_of_nonneg_left (hm (step_le b c A (inv_pos.mpr hs).le)) hs.le

/-- Transport the intercept by transporting width masses. -/
theorem chi_transport {ν : Bool → Type} [∀ b, Finite (ν b)]
    {g : DWidth ν → ℝ} {B} {b : Bool} {c : ι b → ℝ} {d : ν b → ℝ} {s r k : ℝ}
    (hf : DifferentiableWithinAt ℝ f (Set.Iic A) A)
    (hg : DifferentiableWithinAt ℝ g (Set.Iic B) B)
    (h0 : f A = k * g B)
    (h : ∀ t, curve f A b c (s + t) = k * curve g B b d (r + t)) :
    chi f A b c s = k * chi g B b d r := by
  apply tendsto_nhds_unique (tendsto_curve b c s hf)
  apply ((tendsto_curve b d r hg).const_mul k).congr
  intro t
  rw [h, h0]
  ring

end OAI.NumberTheory.BSD.C05.Plot
