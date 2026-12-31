module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFExact

/-! Arithmetic maps are faithful. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

namespace AddMap

structure Dilates (m : AddMap R S) (r : ℝ) : Prop where
  pos : 0 < r
  rank : ∀ X, S.rank (m.g X) = r * R.rank X
  deg : ∀ X, S.deg (m.c X) = r * R.deg X

namespace Dilates

variable {m : AddMap R S} {r : ℝ} (h : m.Dilates r)
include h

theorem faithfulG : m.g.Faithful := by
  apply m.exactG.faithful_iff.mpr
  intro X hx
  rw [← S.rank_eq_zero, h.rank] at hx
  exact R.rank_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h.pos.ne')

theorem faithfulC : m.c.Faithful := by
  apply m.exactC.faithful_iff.mpr
  intro X hx
  have hz : IsZeroA (R.η X) :=
    h.faithfulG.of_map_isZero ((S.η.map_isZero hx).of_iso (m.fiber.app X).symm)
  have hd := (mul_eq_zero.mp ((h.deg X).symm.trans (S.deg_eq_zero_of hx))).resolve_left h.pos.ne'
  by_contra hn
  exact (R.deg_pos' X hz hn).ne hd.symm

end Dilates
end AddMap

namespace Map

variable (m : Map R S)

theorem dilates : m.Dilates 1 :=
  ⟨zero_lt_one, fun X => by rw [m.rank_eq, one_mul], fun X => by rw [m.deg_eq, one_mul]⟩

theorem faithfulG : m.g.Faithful := m.dilates.faithfulG

theorem faithfulC : m.c.Faithful := m.dilates.faithfulC

end Map
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
