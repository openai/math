module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Ready
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Priced
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Read
import OAI.NumberTheory.Langlands.BaseAmbient

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

theorem outboard [Arith.HaveSun] [Fire]
    {B : Base} [B.Valid] {o : OrdFrame} {T C} {N : Sky o.kit B.R}
    [N.Good] [N.Mirror] (P : Plate N T C) (G : GLift N) [G.Good] :
    P.Ready := by
  let := Arith.haveGroupingKit
  let := boxBranchAPI
  let := readTheory
  have := G.blue
  exact Plate.ready (priced P G).1 (priced P G).2

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
