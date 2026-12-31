module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition
open LatticeModifications Filter Real _root_.Topology

lemma tolerance_pos (m : Micro) : 0 < tolerance m := exp_pos _

lemma lg_big : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
  tendsto_log_atTop.comp tendsto_comap

lemma lg_pow_big {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : Micro => m.lg ^ a) (comap Micro.M atTop) atTop :=
  (tendsto_rpow_atTop ha).comp lg_big

lemma tolerance_small : Tendsto tolerance (comap Micro.M atTop) (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (lg_pow_big (by norm_num : (0:ℝ) < 1.5))

lemma soot_small : Tendsto Micro.soot (comap Micro.M atTop) (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp lg_big)

lemma soot_discount {a : ℝ} (ha : 0 < a) (c : ℝ) (n : ℕ) :
    ∀ᶠ m in comap Micro.M atTop, c * m.soot ^ a ≤ tolerance m ^ n := by
  filter_upwards [
    lg_big.eventually (eventually_ge_atTop 1),
    (lg_pow_big (by norm_num : (0:ℝ) < 0.5)).eventually
      (eventually_ge_atTop (((n:ℝ)+ |c|)/a))] with m hm h
  have hm' : 0 < m.lg := by linarith
  have hs : 1 ≤ m.lg ^ (1.5 : ℝ) := one_le_rpow hm (by norm_num)
  have l := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp h) (by linarith : 0 ≤ m.lg ^ (1.5 : ℝ))
  rw [mul_right_comm _ a, ← rpow_add hm', show (0.5 : ℝ)+1.5 = 2 by norm_num, rpow_two] at l
  unfold tolerance Micro.soot
  rw [← exp_mul, ← exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right (show c ≤ exp c by linarith [add_one_le_exp c])
    (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  nlinarith [le_abs_self c, abs_nonneg c]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Audition
