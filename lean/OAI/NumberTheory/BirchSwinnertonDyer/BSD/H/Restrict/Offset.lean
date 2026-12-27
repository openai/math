module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Growth

/-!
# Offsets, tail scale, and numerical margins for fixed thresholds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Real Filter Finset

variable {ι : Type}

def Round.δ (r : Round ι) : ℝ := 1/r.L

variable [Fintype ι] {r : Round ι}

namespace Stage

variable (s : Stage r)

def cut (z : ℝ) : ℝ := s.T + z/s.T

def q : ℝ := exp (-(s.T^2/2))/s.T

end Stage

attribute [irreducible] Stage.q

namespace Round.Ok

variable (hr : r.Ok) (s : Stage r)
include hr

lemma δ_pos : 0 < r.δ := one_div_pos.mpr hr.L_pos

lemma δ_le : r.δ ≤ r.ε := one_div_le_one_div_of_le (by exact_mod_cast r.k_pos) hr.k_L

lemma hundred_le : 100 ≤ r.L := by
  have h := log_le_log (pow_pos hr.L_pos _) hr.L_N
  rw [log_pow] at h
  norm_num at h
  change 100 * log r.L ≤ r.L at h
  have h1 := one_sub_inv_le_log_of_pos hr.L_pos
  have h2 : (r.L)⁻¹ ≤ 1/3 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hr.L_ge
  have h3 := log_le_log (show 0 < (2:ℝ)^2 by norm_num) (show (2:ℝ)^2 ≤ r.L by linarith)
  rw [log_pow] at h3
  push_cast at h3
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]

lemma steps :
    log (r.N:ℝ) = r.L ∧ log 2 ≤ 1 ∧ 100 ≤ r.L ∧
    100 * log r.L ≤ r.L ∧
    - log r.L ≤ log r.ε ∧ log r.δ = - log r.L ∧
    log 100 ≤ log r.L ∧ log 1000 ≤ 2*log r.L ∧ 1 ≤ log 100 := by
  refine ⟨rfl,by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)],
    hr.hundred_le,?_,?_,?_,log_le_log (by norm_num) hr.hundred_le,?_,?_⟩
  · have := log_le_log (pow_pos hr.L_pos _) hr.L_N
    rw [log_pow] at this
    exact_mod_cast this
  · have := log_le_log hr.δ_pos hr.δ_le
    simpa [δ] using this
  · simp [δ]
  · have := log_le_log (by norm_num) (show (1000:ℝ) ≤ r.L^2 by nlinarith only [hr.hundred_le])
    rw [log_pow] at this
    exact_mod_cast this
  · exact (le_log_iff_exp_le (by norm_num)).mpr (by linarith only [exp_one_lt_d9])

lemma climb_Λ : 10 * r.L ≤ log s.Λ := by
  have := log_le_log (pow_pos hr.N_pos _) (hr.Λ_ten s)
  rw [log_pow] at this
  exact_mod_cast this

lemma climb : 20 * r.L ≤ log s.T := by
  have h : (r.N:ℝ)^20 ≤ s.T :=
    (pow_le_pow_right₀ hr.one_le_N (by have := hr.D_lo; omega)).trans (hr.T_ge s)
  have := log_le_log (pow_pos hr.N_pos _) h
  rw [log_pow] at this
  exact_mod_cast this

lemma cliff :
    100 * r.L ≤ r.L^2 ∧
    1000000 * r.L^2 ≤ r.N := by
  refine ⟨by nlinarith [hr.hundred_le], ?_⟩
  calc
    _ ≤ r.L^3 * r.L^2 := mul_le_mul_of_nonneg_right (by
      linarith only [pow_le_pow_left₀ (by norm_num) hr.hundred_le 3]) (sq_nonneg _)
    _ ≤ r.N := by
      rw [← pow_add]
      exact (pow_le_pow_right₀ hr.one_le_L (by decide : 3+2 ≤ 100)).trans hr.L_N

lemma big_N : (2:ℝ) ≤ r.N := by linarith only [hr.steps,hr.cliff]

lemma q_pos : 0 < s.q := by
  rw [Stage.q]
  exact div_pos (exp_pos _) (hr.T_pos s)

lemma T_mul_cut (z) : s.T * s.cut z = s.T^2 + z := by
  have := hr.T_pos s
  rw [Stage.cut]
  field_simp

lemma window {z : ℝ} (hz : |z| ≤ log r.L) :
    |z| ≤ r.N := by linarith only [hz,hr.steps,hr.cliff]

lemma exp_window {z : ℝ} (hz : |z| ≤ log r.L) :
    exp (-z) ≤ r.L := (le_log_iff_exp_le hr.L_pos).mp ((neg_le_abs z).trans hz)

end Round.Ok
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
