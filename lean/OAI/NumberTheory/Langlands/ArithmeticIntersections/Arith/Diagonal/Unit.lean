module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

open scoped Ac

variable {I : Type} {U : UFrame I} {R S : Arith} {p : Passage U (fun _ => R) S}
  {m : Map R S}

theorem unit_mapUnit (d : Diagonal p m) (f : Mor (tUnit R.C) (tUnit R.C)) :
    p.unit.mor p.unit (fun _ => f) = m.cT.mapUnit f := by
  show _ = m.tc.unit.hom ≫ₐ m.c.map f ≫ₐ m.tc.unit.inv
  rw [← d.mor R.unit R.unit f, d.unit, Bridge.via_mor]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal
