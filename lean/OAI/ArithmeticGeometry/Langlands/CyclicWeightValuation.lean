module

public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs

import Mathlib.RingTheory.WittVector.Complete

/-!
# The cyclic weight valuation
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open scoped ENNReal
variable (p : ℕ) [Fact p.Prime]
local notation "A" => AinfC p

theorem boxP_ne_zero : (p : A) ≠ 0 :=
  WittVector.p_nonzero p _

theorem boxP_dvd (a : A) : (p : A) ∣ a ↔ a.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton]
  exact WittVector.mem_span_p_iff_coeff_zero_eq_zero a

theorem boxP_prime : Prime (p : A) := by
  refine ⟨boxP_ne_zero p, ?_, ?_⟩
  · intro h
    simpa using (boxP_dvd p 1).mp (h.dvd)
  · intro a b
    rw [boxP_dvd, boxP_dvd, boxP_dvd, WittVector.mul_coeff_zero]
    exact eq_zero_or_eq_zero_of_mul_eq_zero

@[simp] theorem boxVal_one : boxVal p 1 = 0 := by
  simp [boxVal]

set_option backward.isDefEq.respectTransparency.types false in
theorem boxVal_eq_top (a : A) : boxVal p a = ∞ ↔ (p : A) ∣ a := by
  simp [boxVal, boxP_dvd]

private theorem nonneg_neg_log (a : A) : 0 ≤ -Real.log ‖a.coeff 0‖ :=
  neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (unitBall.norm_le_one _))

theorem boxVal_le (a b : A) : boxVal p a ≤ boxVal p b ↔ ‖b.coeff 0‖ ≤ ‖a.coeff 0‖ := by
  unfold boxVal
  rcases (norm_nonneg (b.coeff 0)).eq_or_lt with hb | hb
  · rw [← hb, ite_eq_left rfl]
    exact iff_of_true le_top (norm_nonneg _)
  rw [ite_eq_right hb.ne']
  rcases (norm_nonneg (a.coeff 0)).eq_or_lt with ha | ha
  · rw [← ha, ite_eq_left rfl]
    exact iff_of_false (not_le.mpr ENNReal.ofReal_lt_top) (not_le.mpr hb)
  rw [ite_eq_right ha.ne', ENNReal.ofReal_le_ofReal_iff (nonneg_neg_log p b), neg_le_neg_iff,
    Real.log_le_log_iff hb ha]

theorem boxVal_mul (a b : A) : boxVal p (a*b) = boxVal p a + boxVal p b := by
  unfold boxVal
  rw [WittVector.mul_coeff_zero, norm_mul]
  by_cases ha : ‖a.coeff 0‖ = 0
  · rw [ha, zero_mul, ite_eq_left rfl, top_add]
  by_cases hb : ‖b.coeff 0‖ = 0
  · rw [hb, mul_zero, ite_eq_left rfl, add_top]
  rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb, Real.log_mul ha hb, neg_add,
    ENNReal.ofReal_add (nonneg_neg_log p a) (nonneg_neg_log p b)]

theorem boxVal_pow (a : A) (n : ℕ) : boxVal p (a^n) = n * boxVal p a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, boxVal_mul, ih, Nat.cast_succ, add_mul, one_mul]

theorem boxVal_congr {a b : A} (h : (p : A) ∣ a - b) : boxVal p a = boxVal p b := by
  rw [boxP_dvd, ← WittVector.constantCoeff_apply, map_sub, sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at h
  unfold boxVal
  rw [h]

theorem boxVal_boxPhi_one (a : A) : boxVal p (boxPhi p 1 a) = p * boxVal p a := by
  rw [← boxVal_pow]
  unfold boxVal
  rw [boxPhi_eq, zpow_one, Witt.coeff_frob, ← WittVector.constantCoeff_apply (a ^ p),
    map_pow, WittVector.constantCoeff_apply]

theorem boxVal_boxPhi (j : ℤ) (a : A) :
    boxVal p (boxPhi p j a) = (p : ℝ≥0∞) ^ j * boxVal p a := by
  have hp : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hf : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  induction j using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm _ (1:ℤ), boxPhi_add_apply, boxVal_boxPhi_one, ih,
      ENNReal.zpow_add hp hf, _root_.zpow_one, mul_assoc]
  | pred n ih =>
    apply (ENNReal.mul_right_inj hp hf).mp
    rw [← boxVal_boxPhi_one, ← boxPhi_add_apply, ← mul_assoc]
    conv_rhs => lhs; lhs; rw [← zpow_one (p : ℝ≥0∞)]
    rw [← ENNReal.zpow_add hp hf, add_sub_cancel, ih]

theorem norm_boxBracket_coeff {r : ℚ} (hr : 0 ≤ r) :
    ‖(boxBracket p r).coeff 0‖ = pRad p r := by
  rw [boxBracket_eq, WittVector.teichmuller_coeff_zero]
  change ‖(boxTilt p r).val‖ = _
  rw [boxTilt_val p hr, Tilt.norm_scale]

theorem boxLog_pos : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt)

theorem boxVal_boxBracket (r : ℚ) :
    boxVal p (boxBracket p r) = ENNReal.ofReal (r * Real.log p) := by
  rcases le_total 0 r with hr | hr
  · rw [boxVal, norm_boxBracket_coeff p hr, ite_eq_right (pRad_pos p _).ne',
      log_pRad, neg_mul, neg_neg]
  · rw [boxBracket_nonpos p hr, boxVal_one, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (Rat.cast_nonpos.mpr hr) (boxLog_pos p).le)]

theorem boxP_not_dvd_boxBracket (r : ℚ) : ¬ (p : A) ∣ boxBracket p r := by
  rw [← boxVal_eq_top, boxVal_boxBracket]
  exact ENNReal.ofReal_ne_top

theorem boxVal_div {a b : A} (h : boxVal p a ≤ boxVal p b) :
    ∃ c : A, (p : A) ∣ b - c * a := by
  rw [boxVal_le] at h
  let x := (a.coeff 0).val
  let y := (b.coeff 0).val
  change ‖y‖ ≤ ‖x‖ at h
  obtain ⟨z, hz, he⟩ : ∃ z, ‖z‖ ≤ 1 ∧ y = z * x := by
    by_cases hx : x = 0
    · rw [hx, norm_zero, norm_le_zero_iff] at h
      exact ⟨0, le_trans (norm_zero.le) zero_le_one, by rw [h, zero_mul]⟩
    · exact ⟨y/x, by rw [norm_div, div_le_one (norm_pos_iff.mpr hx)]; exact h,
        (div_mul_cancel₀ _ hx).symm⟩
  refine ⟨WittVector.teichmuller p ⟨z, hz⟩, ?_⟩
  rw [boxP_dvd, ← WittVector.constantCoeff_apply, map_sub, sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  exact Subtype.ext he

end OAI.ArithmeticGeometry.Langlands
