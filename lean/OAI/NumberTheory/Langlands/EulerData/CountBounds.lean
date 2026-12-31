module

public import OAI.NumberTheory.Langlands.EulerData.CountWeight

/-!
# Log conductor comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Complex

variable {K : Type} [Field K] [NumberField K]
variable {D : EulerData K} {b : ℝ → ℕ}

lemma log_plus_card_le_countWeight (D : EulerData K) (T : ℝ) :
    Real.log D.conductor + D.shifts.card * Real.log 2 ≤ D.countWeight T := by
  have h := Multiset.sum_map_le_sum_map (s := D.shifts) (fun _ ↦ Real.log 2)
    (fun μ ↦ Real.log (2 + ‖μ + I * T‖))
    (fun _ _ ↦ Real.log_le_log (by norm_num) (le_add_of_nonneg_right (norm_nonneg _)))
  apply add_le_add le_rfl
  simpa using h

lemma log_le_countWeight (D : EulerData K) (T : ℝ) :
    Real.log D.conductor ≤ D.countWeight T :=
  le_trans (le_add_of_nonneg_right (by positivity)) (log_plus_card_le_countWeight D T)

lemma card_le_countWeight (h : 1 ≤ D.conductor) (T : ℝ) :
    D.shifts.card * Real.log 2 ≤ D.countWeight T :=
  le_trans (le_add_of_nonneg_left (Real.log_nonneg h)) (log_plus_card_le_countWeight D T)

lemma countWeight_nonneg (h : 1 ≤ D.conductor) (T : ℝ) : 0 ≤ D.countWeight T :=
  le_trans (Real.log_nonneg h) (log_le_countWeight D T)

lemma countWeight_le {M : ℝ} (h : ∀ μ ∈ D.shifts, ‖μ‖ ≤ M) (T : ℝ) :
    D.countWeight T ≤ Real.log D.conductor + D.shifts.card * Real.log (2 + M + |T|) := by
  rw [add_assoc]
  have hc (μ : ℂ) (hm : μ ∈ D.shifts) : ‖μ + I * T‖ ≤ M + |T| := by
    exact (norm_add_le ..).trans (add_le_add (h μ hm) (by simp))
  apply add_le_add le_rfl
  simpa using Multiset.sum_map_le_sum_map (s := D.shifts) (fun μ ↦ Real.log (2 + ‖μ + I * T‖))
    (fun _ ↦ Real.log (2 + (M + |T|)))
    (fun μ hm ↦ Real.log_le_log (by positivity) (add_le_add le_rfl (hc μ hm)))

lemma countWeight_variation (D : EulerData K) (T S : ℝ) :
    D.countWeight T ≤ D.countWeight S + D.shifts.card * Real.log (1 + |T - S|) := by
  have hm (μ : ℂ) :
      Real.log (2 + ‖μ + I * T‖) ≤ Real.log (2 + ‖μ + I * S‖) + Real.log (1 + |T - S|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have h := norm_add_le (μ + I * S) (I * ↑(T - S))
    rw [show μ + I * S + I * ↑(T - S) = μ + I * T by push_cast; ring, norm_mul I] at h
    simp only [norm_I, norm_real, Real.norm_eq_abs, one_mul] at h
    nlinarith [abs_nonneg (T - S), norm_nonneg (μ + I * S)]
  unfold countWeight
  rw [add_assoc]
  apply add_le_add le_rfl
  simpa [Multiset.sum_map_add] using Multiset.sum_map_le_sum_map
    (s := D.shifts) _ _ (fun μ _ ↦ hm μ)

lemma countWeight_log (D : EulerData K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, D.countWeight T ≤ C * Real.log (2 + |T|) := by
  refine ⟨|D.countWeight 0| / Real.log 2 + D.shifts.card, by positivity, fun T ↦ ?_⟩
  apply le_trans (countWeight_variation D T 0)
  rw [add_mul, sub_zero]
  apply add_le_add
  · apply (le_abs_self _).trans
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg _)
  · gcongr; norm_num

end OAI.NumberTheory.Langlands.EulerData
