module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.CapacityBundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionPart

/-!
# Capacity under strong extension
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

theorem Map.Strong.capacity {R S : Arith} [R.Coherent] [S.Coherent]
    {m : Map R S} (h : m.Strong) (w : ℝ) (X : R.C) :
    S.capacity w (m.c X) = R.capacity w X := by
  let T := R.tors X
  let A := Bundle.of T.quot
  have hr : S.rk (m.c T.obj) = R.rk T.obj := (S.rank_iso (m.fiber.app _)).trans (m.rank_eq _)
  have := S.rk_eq_zero.mp (hr.trans (IsTorsion.rk_eq _))
  rw [S.capacity_torsion_short w (m.exactC T.short), m.deg_eq,
    R.capacity_torsion_short w T.short]
  congr 1
  change S.capacity w (m.bundle A).obj = R.capacity w A.obj
  rw [(m.bundle A).capacity_eq_dPlus, A.capacity_eq_dPlus]
  exact congrArg EReal.toReal (h A [] _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
