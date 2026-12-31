module

public import OAI.NumberTheory.Langlands.FinPlace.Phase

import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.ContactBasic

/-!
# Phase laws at a finite place
-/

public section

namespace OAI.NumberTheory.Langlands.FinPlace

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] (v : FinPlace K)

theorem phaseData_valid : v.phaseData.Valid where
  L_bound := calc
    (1 : ℝ) / 2 = 1 - 2⁻¹ := by norm_num
    _ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
    _ ≤ Real.log v.p.val := Real.log_le_log (by norm_num) (by exact_mod_cast v.p.property.two_le)
  e_pos := v.ramIdx_pos ℚ
  f_pos := v.inertiaDeg_pos ℚ
  row_surj := v.row_surjective
  card_fiber := v.card_fiber
  period := v.step_period
  contact_symm g h := by
    rw [phaseData_contact, phaseData_contact, ← contact_inv, mul_inv_rev, inv_inv]
  contact_self g := by rw [phaseData_contact, mul_inv_cancel, contact_one]
  contact_off hr := v.contact_eq_zero (mt v.row_eq.mpr hr)
  contact_nonneg _ _ := v.contact_nonneg _
  contact_lower hne hr := by
    rw [phaseData_e, ramIdx_rat]
    exact v.le_contact (v.row_eq.mp hr) (mt mul_inv_eq_one.mp hne)

theorem phaseData_ultrametric : v.phaseData.Ultrametric := by
  intro g h k hne
  rw [phaseData_contact, phaseData_contact, phaseData_contact,
      show g * k⁻¹ = g * h⁻¹ * (h * k⁻¹) by simp [mul_assoc]]
  apply v.min_contact_le
  rw [← mul_assoc, inv_mul_cancel_right]
  exact mt mul_inv_eq_one.mp hne

theorem contact_mul_right (g h d) :
    v.phaseData.contact (g * d) (h * d) = v.phaseData.contact g h := by
  rw [phaseData_contact, phaseData_contact, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

theorem contact_mul_left {d} (hd : d ∈ v.decomp ℚ) (g h) :
    v.phaseData.contact (d * g) (d * h) = v.phaseData.contact g h := by
  rw [phaseData_contact, phaseData_contact, mul_inv_rev, ← mul_assoc, mul_assoc d g]
  exact v.contact_conj _ hd

theorem phaseData_homogeneous : v.phaseData.Homogeneous := by
  intro r s
  obtain ⟨g, rfl⟩ := v.row_surjective r
  obtain ⟨h, rfl⟩ := v.row_surjective s
  refine ⟨Equiv.mulRight (g⁻¹ * h), fun k => ?_, fun _ _ => v.contact_mul_right ..⟩
  change _ ↔ v.row (k * (g⁻¹ * h)) = v.row h
  simpa only [mul_inv_cancel_left] using (v.row_mul_right k g (g⁻¹ * h)).symm

end OAI.NumberTheory.Langlands.FinPlace
