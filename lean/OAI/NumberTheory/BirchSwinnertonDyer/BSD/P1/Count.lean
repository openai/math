module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Mult
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Impl.Count


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open NumberField Common

theorem mult_poisson :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (a : ℝ), 3/2 ≤ a → ∀ v : ℝ,
      (∑ r : Irr Gal(K/ℚ), (r.d : ℝ) * ∑' u : ℝ, (mult r u : ℝ) * (a / (a^2 + (u-v)^2))) ≤
        C * (Real.log |(discr K : ℝ)| + Module.finrank ℚ K * Real.log (2 + a + |v|)) := by
  exact Impl.mult_poisson

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

theorem mult_summable_poisson (r : Irr Gal(K/ℚ)) {a : ℝ} (ha : 3/2 ≤ a) (v : ℝ) :
    Summable fun u : ℝ => (mult r u : ℝ) * (a / (a^2 + (u-v)^2)) := by
  exact Impl.mult_summable_poisson r ha v

theorem mult_count :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (v : ℝ) (s : Finset ℝ), (∀ u ∈ s, |u-v| ≤ 1) →
      (∑ r : Irr Gal(K/ℚ), (r.d : ℝ) * ∑ u ∈ s, (mult r u : ℝ)) ≤
        C * (Real.log |(discr K : ℝ)| + Module.finrank ℚ K * Real.log (2 + |v|)) := by
  obtain ⟨C, hC, h⟩ := mult_poisson
  refine ⟨3 * (C * 2), by positivity, fun K _ _ _ v s hs => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h K (3/2) le_rfl v).trans ?_) (by norm_num))
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left
      ((mult_summable_poisson r le_rfl v).sum_le_tsum s (fun _ _ => by positivity))
      (by norm_num))) (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [mul_left_comm]
    apply le_mul_of_one_le_right (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [(abs_le.mp (hs u hu)).1, (abs_le.mp (hs u hu)).2]
  · have hD : 0 ≤ Real.log |(discr K : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    rw [mul_assoc, mul_add (2:ℝ), mul_left_comm (2:ℝ) (Module.finrank ℚ K : ℝ)]
    have hl : Real.log (2 + 3/2 + |v|) ≤ 2 * Real.log (2 + |v|) := by
      rw [two_mul, ← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      nlinarith [abs_nonneg v]
    exact mul_le_mul_of_nonneg_left (add_le_add (by linarith)
      (mul_le_mul_of_nonneg_left hl (by positivity))) hC.le

variable (K)

theorem mult_density :
    ∃ D : ℝ, 0 < D ∧ ∀ (v : ℝ) (s : Finset ℝ), (∀ u ∈ s, |u-v| ≤ 1) →
      (∑ u ∈ s, ((∑ r : Irr Gal(K/ℚ), mult r u : ℕ) : ℝ)) ≤ D * Real.log (2 + |v|) := by
  obtain ⟨C, hC, h⟩ := mult_count
  have hD : 0 ≤ Real.log |(discr K : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  refine ⟨C * (Real.log |(discr K : ℝ)| / Real.log 2 + Module.finrank ℚ K),
    by positivity, fun v s hs => ?_⟩
  refine le_trans ?_ ((h K v s hs).trans ?_)
  · simp_rw [Nat.cast_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun r _ => le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ r.d from r.d_pos))
  · rw [mul_assoc, add_mul, div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply add_le_add_left
    rw [le_div_iff₀ h2]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by simp)) hD

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
