module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Mesh induction in a compact interval. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise

/-- Advance in steps of size at most `δ`. -/
lemma mesh_ind {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 < δ) (P : ℝ → Prop) (h : P 0)
    (step : ∀ x y, 0 ≤ x → x < y → y ≤ a → y-x ≤ δ → P x → P y) : P a := by
  obtain ⟨n, hn⟩ := exists_nat_ge (a/δ)
  have aux (m : ℕ) (y : ℝ) (hy : 0 ≤ y) (hya : y ≤ a) (le : y ≤ m*δ) : P y := by
    induction m generalizing y with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at le
      rwa [le.antisymm hy]
    | succ m ih =>
      rcases le_or_gt y (m*δ) with l|l
      · exact ih _ hy hya l
      rw [Nat.cast_succ] at le
      have nn : 0 ≤ (m:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hd.le
      exact step _ _ nn l hya (by linarith) (ih _ nn (l.le.trans hya) le_rfl)
  exact aux n a ha le_rfl ((div_le_iff₀ hd).mp hn)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Slots.Raise
