module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Last

/-!
# Polynomial speed demands
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open Filter LatticeModifications Replay

private lemma exponential (d k : ℕ) :
    ∀ᶠ m : ℕ in atTop, d * m ^ k ≤ 2 ^ m := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt k (show 1 < (2 : ℝ) by norm_num)).const_mul
    (d : ℝ)
  rw [mul_zero] at t
  filter_upwards [t.eventually (ge_mem_nhds zero_lt_one)] with m h
  change (d : ℝ) * ((m : ℝ) ^ k / 2 ^ m) ≤ 1 at h
  rw [← mul_div_assoc, div_le_one (by positivity)] at h
  exact_mod_cast h

lemma bits_eventually (d k : ℕ) :
    ∀ᶠ n : ℕ in atTop, d * n ^ k ≤ 2 ^ bits n := by
  have t : Tendsto (fun n => (bits n).succ) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((b^2)^2)] with n h
    exact Nat.le_succ_of_le (Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr h))
  filter_upwards [t.eventually (exponential (d*2) ((2*2)*k))] with n h
  have le : n ≤ ((bits n).succ ^ 2)^2 :=
    (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' n.sqrt) _)
  rw [pow_mul, pow_mul, pow_succ, mul_right_comm] at h
  exact (Nat.mul_le_mul_left d (Nat.pow_le_pow_left le k)).trans ((mul_le_mul_iff_left₀
    (by decide : 0 < (2 : ℕ))).mp h)
