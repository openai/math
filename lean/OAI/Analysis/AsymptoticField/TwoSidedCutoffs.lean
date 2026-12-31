module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Step
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Point

/-!
# Two-sided gates and even cutoffs

Two flavors of smooth interval cutoffs with quantitative jet estimates:

* `cgate`: product of rising and falling ramps for specified transition width.
* `ccut`: squared radial profile for the even cutoff and truncated reciprocal
  constructions.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

public noncomputable section
namespace AsymptoticField

open Filter

variable [Scale]

/-! ## Two-sided gate -/

open Set

/-- Cutoff in `[a,b]` with transition width `d`. -/
@[expose] def cgate (a b d x : 𝓡) : 𝓡 :=
  cramp a d x * cramp b (-d) x

namespace cgate
variable {a b d x : 𝓡}

theorem reg (a b d) : Regular (cgate a b d) := (cramp.reg _ _).mul (cramp.reg _ _)

theorem mem (a b d x) : cgate a b d x ∈ Icc 0 1 :=
  ⟨mul_nonneg (cstep_nonneg _) (cstep_nonneg _),
    ProductBound.le_one (cstep_le_one _) (cstep_nonneg _) (cstep_le_one _)⟩

theorem abs_le (a b d x) : |cgate a b d x| ≤ 1 := by
  rw [abs_of_nonneg (mem _ _ _ _).1]
  exact (mem _ _ _ _).2

theorem jetNorm_rel {r : ℝ} (hr : r ≤ ‖d‖) :
    JetBound {v | ‖v‖ ≤ r} (cgate a b d) x ‖cgate a b d x‖ := by
  rw [cgate, norm_mul]
  exact (cramp.jetNorm_rel hr).mul (cramp.jetNorm_rel (hr.trans_eq (norm_neg _).symm))

theorem jetNorm {r : ℝ} (hr : r ≤ ‖d‖) :
    JetBound {v | ‖v‖ ≤ r} (cgate a b d) x 1 :=
  (jetNorm_rel hr).mono ((norm_mono (mem _ _ _ _).1 (mem _ _ _ _).2).trans_eq norm_one)

theorem zero_left (hd : 0 < d) (hx : x ≤ a) : cgate a b d x = 0 :=
  mul_eq_zero_of_left (cramp.left hd hx) _

theorem zero_right (hd : 0 < d) (hx : b ≤ x) : cgate a b d x = 0 :=
  mul_eq_zero_of_right _ (cstep_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr hx) (neg_nonpos.mpr hd.le)))

theorem support (hd : 0 < d) (h : cgate a b d x ≠ 0) : x ∈ Ioo a b :=
  ⟨lt_of_not_ge (fun he => h (zero_left hd he)), lt_of_not_ge (fun he => h (zero_right hd he))⟩

theorem one (hd : 0 < d) (hl : a + d ≤ x) (hr : x ≤ b - d) :
    cgate a b d x = 1 := by
  rw [cgate, cramp.right hd hl, one_mul]
  apply cstep_one_of_one_le
  rw [le_div_iff_of_neg (neg_neg_of_pos hd), one_mul]
  exact sub_le_iff_le_add'.mpr (by simpa only [sub_eq_add_neg] using hr)

theorem abs_lt (hd : 0 < d) (h : cgate (-a) a d x ≠ 0) : |x| < a :=
  _root_.abs_lt.mpr (support hd h)

theorem one_of_abs_le (hd : 0 < d) (hx : |x| ≤ a - d) :
    cgate (-a) a d x = 1 := by
  obtain ⟨hl, hr⟩ := _root_.abs_le.mp hx
  rw [neg_sub, sub_eq_add_neg, add_comm] at hl
  exact one hd hl hr

end cgate

/-! ## Even smooth cutoff and truncated reciprocal

Both have jet bounds at scale max(‖x‖, ‖L‖), for cutoff scale L.
-/

/-- Even smooth cutoff. For positive L, one up to L/2, zero from L. -/
@[expose] def ccut (L x : 𝓡) : 𝓡 :=
  cstep (2 * (1 - (x / L) ^ 2))

theorem ccut_nonneg (L x : 𝓡) : 0 ≤ ccut L x := cstep_nonneg _

theorem ccut_le_one (L x : 𝓡) : ccut L x ≤ 1 := cstep_le_one _

section
variable {L : 𝓡}

theorem ccut_eq_one (hL : 0 < L) {x : 𝓡} (hx : |x| ≤ L / 2) :
    ccut L x = 1 := by
  have h₁ : |x / L| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, div_mul_eq_mul_div, one_mul]
    exact hx
  have h₂ : (x / L) ^ 2 ≤ (1 / 2) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [ccut]
  apply cstep_one_of_one_le
  calc
    _ ≤ (2 : 𝓡) * (1 - (1 / 2) ^ 2) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ _) zero_le_two

theorem ccut_eq_one_of_lt (hL : 0 < L) {x : 𝓡} (hx : ‖x‖ < ‖L‖) :
    ccut L x = 1 := by
  apply ccut_eq_one hL
  exact (col_abs_lt (half_pos hL).le (by rwa [norm_div, norm_ofNat_col, div_one])).le

theorem ccut_eq_zero (hL : 0 < L) {x : 𝓡} (hx : L ≤ |x|) :
    ccut L x = 0 := by
  have h₁ : 1 ≤ |x / L| := by
    rwa [abs_div, abs_of_pos hL, one_le_div hL]
  have h₂ : 1 ≤ (x / L) ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ h₁
  rw [ccut]
  exact cstep_zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr h₂))

theorem ccut_eq_zero_of_lt (hL : 0 < L) {x : 𝓡} (hx : ‖L‖ < ‖x‖) : ccut L x = 0 :=
  ccut_eq_zero hL (col_lt (abs_nonneg _) (hx.trans_eq (norm_abs_eq_norm _).symm)).le

theorem ccut_neg (L x : 𝓡) : ccut L (-x) = ccut L x := by rw [ccut, ccut, neg_div, neg_sq]

theorem regular_ccut (L : 𝓡) : Regular (ccut L) := by
  unfold ccut
  simp only [div_eq_mul_inv]
  fun_prop

theorem cjet_ccut (hL : 0 < L) (x : 𝓡) :
    JetBound {v | ‖v‖ ≤ max ‖x‖ ‖L‖} (ccut L) x 1 := by
  rcases lt_or_ge ‖L‖ ‖x‖ with hx | hx
  · refine (JetBound.zero zero_le_one).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)]
      with y hy using ccut_eq_zero_of_lt hL hy
  rw [max_eq_right hx]
  let P := {v : 𝓡 | ‖v‖ ≤ ‖L‖}
  have h : JetBound P (fun y => y / L) x 1 := by
    rw [← div_self (norm_ne_zero_iff.mpr hL.ne')]
    exact (JetBound.id_box hx).div (JetBound.const L) hL.ne' le_rfl
  unfold ccut
  apply (cjet_cstep _).comp_ball
  exact ((JetBound.const _).mul ((JetBound.const _).sub (h.pow 2))).mono (by simp)

theorem cjet_ccut_of_le (hL : 0 < L) {r : ℝ} (hr : r ≤ ‖L‖) (x : 𝓡) :
    JetBound {v | ‖v‖ ≤ r} (ccut L) x 1 :=
  (cjet_ccut hL x).mono_set fun _ hv => le_max_of_le_right (le_trans hv hr)

end

/-- Inverse regularized below `L`. -/
def cinv (L x : 𝓡) := x / (x ^ 2 + L ^ 2 * ccut L x)

variable {L x : 𝓡} (hL : 0 < L)
include hL

theorem cinv_eq (hx : L ≤ |x|) : cinv L x = x⁻¹ := by
  rw [cinv, ccut_eq_zero hL hx, mul_zero, add_zero, sq, div_mul_eq_div_div,
    div_self (abs_pos.mp (hL.trans_le hx)), one_div]

theorem cinv_eq_of_lt (hx : ‖L‖ < ‖x‖) : cinv L x = x⁻¹ :=
  cinv_eq hL (col_lt (abs_nonneg _) (hx.trans_eq (norm_abs_eq_norm _).symm)).le

private theorem lower :
    max ‖x‖ ‖L‖ ^ 2 ≤ ‖x ^ 2 + L ^ 2 * ccut L x‖ := by
  rcases lt_or_ge ‖x‖ ‖L‖ with h | h
  · rw [max_eq_right h.le, ccut_eq_one_of_lt hL h, mul_one, ← norm_pow]
    exact norm_mono (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _))
  rw [max_eq_left h, ← norm_pow]
  exact norm_mono (sq_nonneg _)
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (ccut_nonneg ..)))

private theorem max_pos_cinv (x : 𝓡) : 0 < max ‖x‖ ‖L‖ :=
  (norm_pos_iff.mpr hL.ne').trans_le (le_max_right ..)

private theorem nz : x ^ 2 + L ^ 2 * ccut L x ≠ 0 :=
  norm_pos_iff.mp ((pow_pos (max_pos_cinv hL x) 2).trans_le (lower hL))

theorem regular_cinv : Regular (cinv L) :=
  RegularOn.id.div ((RegularOn.id.pow 2).add ((RegularOn.const _).mul (regular_ccut _)))
    (fun _ _ => nz hL)

theorem cjet_cinv (x : 𝓡) :
    JetBound {v | ‖v‖ ≤ max ‖x‖ ‖L‖} (cinv L) x (max ‖x‖ ‖L‖)⁻¹ := by
  let r := max ‖x‖ ‖L‖
  have j : JetBound {v | ‖v‖ ≤ r} (fun y => y) x r := .id_box (le_max_left ..)
  rw [show r⁻¹ = r / r ^ 2 by
    rw [sq, div_mul_eq_div_div, div_self (max_pos_cinv hL x).ne', one_div]]
  refine j.div (((j.pow 2).add ((JetBound.const _).mul (cjet_ccut hL x))).mono ?_)
    (nz hL) (lower hL)
  rw [mul_one, norm_pow]
  exact max_le le_rfl (pow_le_pow_left₀ (norm_nonneg _) (le_max_right ..) _)

theorem cjet_cinv_uniform (x : 𝓡) :
    JetBound {v | ‖v‖ ≤ ‖L‖} (cinv L) x ‖L‖⁻¹ :=
  ((cjet_cinv hL x).mono
    (inv_anti₀ (norm_pos_iff.mpr hL.ne') (le_max_right ..))).mono_set
      (fun v h => show ‖v‖ ≤ _ from le_max_of_le_right h)

end AsymptoticField

end

end OAI.Analysis
