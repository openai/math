module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BeaconAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.LitBasic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.Grid
import OAI.NumberTheory.Langlands.Price.Rank

/-! # From lit to beacon -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open Detect.Signal

lemma Lit.beacon {C : TriCat.{0}} {P : ℝ → Price C} {a : Bow C} {G : Grid}
    {f : C → ℂ} {s k : ℝ} (h : Lit P G.g a 1 f s k) (hs : s ≤ 7/16)
    {t : C → ℝ} (ht : ∀ X, |t X| ≤ ‖f X‖) : Beacon P G a t := by
  refine ⟨max k 0,max k 0,?_⟩
  intro i j hj r p X x
  rw [zero_mul, add_zero]
  apply le_trans (ht _)
  apply le_trans (h.mono zero_le_one hs (le_max_left k 0) j hj _ (G.one_pow _) _ x)
  · rw [one_pow,mul_one]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (le_max_right ..)
      (one_le_pow₀ (by norm_num))) (Price.rk_nonneg ..)
  · apply le_trans _ r
    gcongr
    linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
