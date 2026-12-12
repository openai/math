module

public import OAI.NumberTheory.ABC.ScaleBounds
import Mathlib.Algebra.Order.Floor.Semifield

/-! Log bounds for scale parameters. -/

namespace OAI.NumberTheory.ABC.Scale

open Real (exp log)

private lemma ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp hx))

private lemma log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    log ⌈exp x⌉₊ ≤ 1 + x := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.exp_pos x))),
    Real.exp_add]
  refine (ceil_exp_le hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le)
  exact le_trans (by norm_num) (Real.add_one_le_exp 1)

public section

variable (σ : Scale)

lemma one_le_S : 1 ≤ σ.S := σ.S_gt_one.le
lemma one_le_B : 1 ≤ σ.B := one_le_pow₀ σ.one_le_S
lemma one_le_nB : 1 ≤ σ.n * σ.B :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) σ.one_le_B

lemma mstar_le : σ.mstar ≤ 2 * exp (100 * σ.n * σ.B) :=
  ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)

lemma le_log_mstar : 100 * σ.n * σ.B ≤ log σ.mstar :=
  (Real.le_log_iff_exp_le (Nat.cast_pos.mpr σ.mstar_pos)).mpr (Nat.le_ceil _)

lemma log_mstar_le : log σ.mstar ≤ 101 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

lemma log_N_le : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

end

end OAI.NumberTheory.ABC.Scale
