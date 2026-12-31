module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Pool

/-! # Interaction bounds -/

public section
namespace OAI.NumberTheory.Langlands.BlochKato.SR.Pool.Law

variable {X : Type} [MetricSpace X] [Zero X] {P : Pool X}
variable (h : P.Law)
include h

theorem abs_inc (m : P) (x y) :
    |P.J m x - P.J m y| ≤ dist m 0 * dist x y := by
  rw [abs_sub_le_iff]
  constructor
  · simpa [h.zero_left] using h.mixed m 0 x y
  · simpa [h.zero_left, dist_comm y x] using h.mixed m 0 y x

theorem abs_edit (m n : P) (x) :
    |P.J m x - P.J n x| ≤ dist m n * dist x 0 := by
  rw [abs_sub_le_iff]
  constructor
  · simpa [h.zero_right] using h.mixed m n x 0
  · simpa [h.zero_right, dist_comm n m] using h.mixed n m x 0

end OAI.NumberTheory.Langlands.BlochKato.SR.Pool.Law
