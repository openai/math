module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Nonnegative additive functions, extended valued -/

public section

namespace OAI.MeasureTheory.Langlands

open Filter
open scoped Topology ENNReal

/-- A nonnegative (extended valued) additive function on nonnegative reals
scales regularly, by monotonicity. -/
theorem scale_nonnegAdditive (f : ℝ → ℝ≥0∞) (z : f 0 = 0)
    (p : ∀ a b, 0 ≤ a → 0 ≤ b → f (a+b) = f a + f b)
    {c} (hc : 0 ≤ c) : f c = ENNReal.ofReal c * f 1 := by
  rcases hc.eq_or_lt with h|h
  · rw [← h, z, ENNReal.ofReal_zero, zero_mul]
  have mul {a} (ha : 0 ≤ a) (n : ℕ) : (n : ℝ≥0∞) * f a = f (a * n) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, ih, mul_add, mul_one,
        p _ _ (by positivity) ha]
  have mono {a b} (ha : 0 ≤ a) (k : a ≤ b) : f a ≤ f b := by
    calc f a ≤ f a + f (b-a) := le_self_add
         _ = f b := by rw [← p _ _ ha (sub_nonneg.mpr k), add_sub_cancel]
  have aux (g : ℕ → ℕ)
      (hg : Tendsto (fun n => (g n : ℝ) / n) atTop (𝓝 c)) :
      Tendsto (fun n => ENNReal.ofReal ((g n : ℝ)/n) * f 1)
        atTop (𝓝 (ENNReal.ofReal c * f 1)) :=
    ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto c).comp hg)
      (.inl (ENNReal.ofReal_pos.mpr h).ne')
  have cancel (n m : ℕ) (hn : 0 < n) :
      (n : ℝ≥0∞) * (ENNReal.ofReal ((m:ℝ)/n) * f 1) = f m := by
    conv_lhs => rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), ENNReal.ofReal_natCast]
    rw [mul zero_le_one, one_mul]
  apply le_antisymm
  · apply ge_of_tendsto (aux (fun n => ⌈c*n⌉₊)
      ((tendsto_nat_ceil_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← ENNReal.mul_le_mul_iff_right (a := n) (by positivity) (by simp),
      cancel _ _ hn, mul hc]
    exact mono (by positivity) (Nat.le_ceil _)
  · apply le_of_tendsto (aux (fun n => ⌊c*n⌋₊)
      ((tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← ENNReal.mul_le_mul_iff_right (a := n) (by positivity) (by simp),
      cancel _ _ hn, mul hc]
    exact mono (by positivity) (Nat.floor_le (by positivity))

end OAI.MeasureTheory.Langlands
