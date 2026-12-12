module

public import OAI.NumberTheory.ABC.Effective.Params

/-!
# A few convenient parameter bounds
-/

public section

namespace OAI.NumberTheory.ABC.Effective.Params

open Real
variable (P : Params)

lemma s_pow : (P.s : ℝ) ^ 300 ≤ P.k :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans P.k_lo)

lemma k_pow_le : (P.k : ℝ) ^ 10000 ≤ P.X :=
  (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans P.X_lo)

lemma one_le_s : 1 ≤ (P.s : ℝ) := le_trans (by norm_num) P.s_lo

lemma s_le_k : (P.s : ℝ) ≤ P.k :=
  (le_self_pow₀ P.one_le_s (by decide)).trans P.s_pow

lemma one_le_k : 1 ≤ (P.k : ℝ) := P.one_le_s.trans P.s_le_k

lemma k_le_X : (P.k : ℝ) ≤ P.X :=
  (le_self_pow₀ P.one_le_k (by decide)).trans P.k_pow_le

lemma one_le_X : 1 ≤ P.X := P.one_le_k.trans P.k_le_X

lemma X_le_H : P.X ≤ P.H :=
  P.H_eq.symm ▸ le_self_pow₀ P.one_le_X (by decide)

lemma one_le_H : 1 ≤ P.H := P.one_le_X.trans P.X_le_H

lemma two_le_Q : 2 ≤ P.Q := by
  have hk : (2 : ℝ) ≤ P.k := (le_trans (by norm_num) P.s_lo).trans P.s_le_k
  unfold Q
  exact_mod_cast hk.trans (le_self_pow₀ P.one_le_k (show 3 ≠ 0 from by decide))

lemma T_lo : (P.q : ℝ) ≤ P.T := by
  rw [P.T_eq, one_div_mul_eq_div]
  apply le_mul_of_one_le_left P.q_pos.le
  rw [one_le_div (pow_pos P.s_pos _)]
  exact (pow_le_pow_left₀ P.s_pos.le P.s_le_k _).trans
    (pow_le_pow_right₀ P.one_le_k (by decide))

lemma T_hi : (P.T : ℝ) ≤ P.H ^ 5 := by
  rw [P.T_eq, one_div_mul_eq_div, pow_succ' P.H]
  apply mul_le_mul _ P.q_hi P.q_pos.le P.H_pos.le
  exact (div_le_self (pow_nonneg P.k_pos.le _) (one_le_pow₀ P.one_le_s)).trans
    ((pow_le_pow_right₀ P.one_le_k (by decide)).trans (P.k_pow_le.trans P.X_le_H))

lemma log_H : log P.H ≤ P.X := by
  rw [P.H_eq, log_pow]
  norm_num
  have hX : 10^10 ≤ P.X := (P.s_lo.trans P.s_le_k).trans P.k_le_X
  have h : log (P.X / 10000) ≤ P.X / 10000 := log_le_self (by positivity)
  rw [log_div P.X_pos.ne' (by norm_num)] at h
  linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 10000)]

/-- Collected parameter facts for automation (e.g.,
`scl only [P.bounds]`, with Transcendence.Arith.Scl imported). -/
lemma bounds :
    10 ^ 10 ≤ (P.s : ℝ) ∧
    exp ((P.s : ℝ) ^ 300) ≤ P.k ∧
    exp ((P.k : ℝ) ^ 10000) ≤ P.X ∧
    P.H = P.X ^ 1000 ∧
    P.H ^ 3 ≤ P.q ∧
    (P.q : ℝ) ≤ P.H ^ 4 ∧
    (P.T : ℝ) = (1 / (P.s : ℝ)^3) * (P.k : ℝ)^6 * P.q ∧
    P.σ.S = P.s ∧ P.σ.n = P.k ^ 6 ∧ P.Q = P.k ^ 3 :=
  ⟨P.s_lo, P.k_lo, P.X_lo, P.H_eq, P.q_lo, P.q_hi, P.T_eq, rfl, rfl, rfl⟩

end OAI.NumberTheory.ABC.Effective.Params
