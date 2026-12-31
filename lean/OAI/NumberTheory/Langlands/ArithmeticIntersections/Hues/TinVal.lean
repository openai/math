module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues.Grav
public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs
import Mathlib.RingTheory.WittVector.Complete

/-!
# Coefficient valuation and mod-p division.

Adapting `OAI.ArithmeticGeometry.Langlands.CyclicWeightValuation` to other fields.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open scoped ENNReal

variable (p : ℕ) [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
local notation "A" => WittVector p (unitBall K)

def tinVal (x : A) : ℝ≥0∞ :=
  if ‖x.coeff 0‖ = 0 then ⊤ else ENNReal.ofReal (-Real.log ‖x.coeff 0‖)

lemma tinVal_one : tinVal p (1 : A) = 0 := by simp [tinVal]

omit [Fact p.Prime] in
private theorem nonneg_neg_log (a : A) : 0 ≤ -Real.log ‖a.coeff 0‖ :=
  neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (unitBall.norm_le_one _))

omit [Fact p.Prime] in
theorem tinVal_le (a b : A) : tinVal p a ≤ tinVal p b ↔ ‖b.coeff 0‖ ≤ ‖a.coeff 0‖ := by
  unfold tinVal
  rcases (norm_nonneg (b.coeff 0)).eq_or_lt with hb | hb
  · rw [← hb, ite_eq_left rfl]
    exact iff_of_true le_top (norm_nonneg _)
  rw [ite_eq_right hb.ne']
  rcases (norm_nonneg (a.coeff 0)).eq_or_lt with ha | ha
  · rw [← ha, ite_eq_left rfl]
    exact iff_of_false (not_le.mpr ENNReal.ofReal_lt_top) (not_le.mpr hb)
  rw [ite_eq_right ha.ne', ENNReal.ofReal_le_ofReal_iff (nonneg_neg_log p b), neg_le_neg_iff,
    Real.log_le_log_iff hb ha]

theorem tinVal_mul (a b : A) : tinVal p (a*b) = tinVal p a + tinVal p b := by
  unfold tinVal
  rw [WittVector.mul_coeff_zero, norm_mul]
  by_cases ha : ‖a.coeff 0‖ = 0
  · rw [ha, zero_mul, ite_eq_left rfl, top_add]
  by_cases hb : ‖b.coeff 0‖ = 0
  · rw [hb, mul_zero, ite_eq_left rfl, add_top]
  rw [ite_eq_right (mul_ne_zero ha hb), ite_eq_right ha, ite_eq_right hb, Real.log_mul ha hb, neg_add,
    ENNReal.ofReal_add (nonneg_neg_log p a) (nonneg_neg_log p b)]

variable [CharP K p] [PerfectRing (unitBall K) p]

theorem tinP_dvd (a : A) : (p : A) ∣ a ↔ a.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton]
  exact WittVector.mem_span_p_iff_coeff_zero_eq_zero a

theorem tinVal_congr {a b : A} (h : (p : A) ∣ a - b) : tinVal p a = tinVal p b := by
  rw [tinP_dvd, ← WittVector.constantCoeff_apply, map_sub, sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at h
  unfold tinVal
  rw [h]

theorem tinVal_div {a b : A} (h : tinVal p a ≤ tinVal p b) :
    ∃ c : A, (p : A) ∣ b - c * a := by
  rw [tinVal_le] at h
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
  rw [tinP_dvd, ← WittVector.constantCoeff_apply, map_sub, sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  exact Subtype.ext he

variable (K)

theorem tinGrav : Grav p (tinVal p : A → ℝ≥0∞) :=
  ⟨tinVal_one p, tinVal_mul p, tinVal_congr p, tinVal_div p⟩
