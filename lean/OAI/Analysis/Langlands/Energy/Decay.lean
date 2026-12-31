module

public import OAI.MeasureTheory.Langlands.LogLayer

/-! Log-cost integration in exponential notation. -/

public section

namespace OAI.Analysis.Langlands.Energy

open MeasureTheory.Langlands

open _root_.MeasureTheory Real

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma lintegral_decay {f : α → ℝ} {C S M : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hS : 1 ≤ S)
    (hm : AEMeasurable f μ) (hb : ∀ x, f x ≤ M)
    (ht : ∀ t : ℝ, 0 ≤ t → μ {x | M * exp (-t) < f x} ≤ ENNReal.ofReal (C * (S + t))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal (C * M * (3 * S)) := by
  rcases hM.eq_or_lt with h|h
  · subst M
    simp [ENNReal.ofReal_of_nonpos, hb]
  let L := M * exp S
  have hL : M ≤ L := le_mul_of_one_le_right hM (one_le_exp_iff.mpr (by positivity))
  have hl : 0 ≤ log 2 := by positivity
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (max (f x) 0) ∂μ :=
      lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (le_max_left ..)
    _ ≤ ENNReal.ofReal (C * M * (log (2 * L / M) + 1)) := by
      apply log_layer h hL hC (hm.max aemeasurable_const)
        (fun _ ↦ le_max_right ..) (fun x ↦ max_le (hb x) hM)
      rintro t ⟨ht₀,htM⟩
      let x := log M - log t
      have hx : M * exp (-x) = t := by
        rw [show -x = log t - log M from neg_sub .., exp_sub, exp_log ht₀, exp_log h]
        field_simp
      simp only [lt_max_iff, not_lt.mpr ht₀.le, or_false]
      have htail := ht x (sub_nonneg.mpr (log_le_log ht₀ htM))
      rw [hx] at htail
      refine htail.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
      dsimp [x, L]
      rw [log_div (by positivity) (by positivity), log_div ht₀.ne' (by positivity),
        log_mul h.ne' (by positivity), log_exp]
      linarith
    _ ≤ _ := by
      gcongr
      rw [show 2 * L / M = 2 * exp S by dsimp [L]; field_simp,
        log_mul (by positivity) (by positivity), log_exp]
      linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end OAI.Analysis.Langlands.Energy
