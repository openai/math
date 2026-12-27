module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Digamma

/-!
# Archimedean log derivative estimates
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Set Complex

private lemma norm_aux (p q : ℕ) (c : ℝ) (z : ℂ) (M : ℝ)
    (h₁ : ‖logDeriv Gammaℝ z‖ ≤ M) (h₂ : ‖logDeriv Gammaℝ (z+1)‖ ≤ M) :
    ‖archLD p q c z‖ ≤ |c| / 2 + (p + (q : ℝ)) * M := by
  rw [archLD, add_assoc, add_mul]
  refine (norm_add_le ..).trans (add_le_add (by simp) ((norm_add_le ..).trans ?_))
  simp
  gcongr

theorem const_le_log (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, B ≤ C * Real.log (2 + |y|) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(B+1) / Real.log 2, by positivity, fun y => ?_⟩
  calc
    B ≤ (B+1) / Real.log 2 * Real.log 2 := by rw [div_mul_cancel₀ _ h2.ne']; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by simp)) (by positivity)

theorem archLD_strip (p q : ℕ) (c : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ∈ Icc (1/2) 2 →
      ‖archLD p q c z‖ ≤ C * Real.log (2+|z.im|) := by
  obtain ⟨C,hC,H⟩ := norm_logDeriv_Gammaℝ_le (1/2) 3 (by norm_num)
  obtain ⟨D,hD,H'⟩ := const_le_log (|c| / 2) (by positivity)
  refine ⟨D + (p + (q : ℝ)) * C, by positivity, ?_⟩
  rintro z ⟨hl,hu⟩
  rw [add_mul, mul_assoc]
  apply le_trans _ (add_le_add (H' _) le_rfl)
  apply norm_aux
  · exact H z ⟨hl, by linarith⟩
  · simpa using H (z+1) (by simp; constructor <;> linarith)

theorem archLD_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : ℕ) (c v : ℝ),
      c / 2 + (p + (q : ℝ)) * (Real.log (2+|v|) / 2 - C) ≤ (archLD p q c (center v)).re := by
  obtain ⟨C,hC,H⟩ := norm_logDeriv_Gammaℝ_sub_le (1/2) 2 (by norm_num)
  refine ⟨C,hC,fun p q c v => ?_⟩
  have h (z : ℂ) (hz : z.re ∈ Icc (1/2) 2) (hi : z.im = v) :
      Real.log (2+|v|) / 2 - C ≤ (logDeriv Gammaℝ z).re := by
    have h := (abs_le.mp ((abs_re_le_norm _).trans (H z hz))).1
    simp [hi] at h
    linarith
  simp [archLD, add_mul, add_assoc]
  gcongr <;> apply h <;> norm_num

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
