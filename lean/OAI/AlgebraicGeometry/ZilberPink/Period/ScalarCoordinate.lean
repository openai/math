module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System

/-!
# Coordinate in a sum
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

lemma inScale_sum {n m : Type} {d : n → ℤ} {e : m → ℤ} {M N : ℕ}
    (h : FlagInterpolation.InScale M d) (t : FlagInterpolation.InScale N e) :
    FlagInterpolation.InScale (max M N) (Sum.elim d e) := by
  rintro (j|j)
  · rw [Sum.elim_inl]
    have := h j; omega
  · rw [Sum.elim_inr]
    have := t j; omega

open AffineSystem
variable {n m R : Type} [DecidableEq n] [DecidableEq m] [Zero R]

lemma AffineSystem.ScalarCoordinate.inl {A : Matrix n n R} {k a} (h : ScalarCoordinate A k a) (B : Matrix m m R) :
    ScalarCoordinate (fromBlocks A 0 0 B) (.inl k) a := by
  constructor <;> rintro (j|j) <;> simp [h.1, h.2]

lemma AffineSystem.ScalarCoordinate.inr {B : Matrix m m R} {k a} (h : ScalarCoordinate B k a) (A : Matrix n n R) :
    ScalarCoordinate (fromBlocks A 0 0 B) (.inr k) a := by
  constructor <;> rintro (j|j) <;> simp [h.1, h.2]

end OAI.AlgebraicGeometry.ZilberPink.Period
