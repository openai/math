module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith


/-!
# Induction by small steps
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

theorem small_steps {P : ℝ → Prop} {a b d : ℝ} (le : a ≤ b) (hd : 0 < d)
    (base : P a)
    (step : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x ≤ d → P x → P y) :
    P b := by
  have aux (n : ℕ) : P (min (a + n*d) b) := by
    induction n with
    | zero => simpa [le] using base
    | succ n ih =>
      have h : 0 ≤ (n : ℝ)*d := mul_nonneg (Nat.cast_nonneg _) hd.le
      rw [Nat.cast_succ]
      refine step _ _ (le_min (by linarith) le) (min_le_min_right b (by linarith))
        (min_le_right ..) ?_ ih
      rw [sub_le_comm]
      exact le_min (by linarith [min_le_left (a + ((n : ℝ)+1)*d) b])
        (by linarith [min_le_right (a + ((n : ℝ)+1)*d) b])
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  rw [div_lt_iff₀ hd] at hn
  simpa only [min_eq_right (show b ≤ a+n*d by linarith)] using aux n

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
