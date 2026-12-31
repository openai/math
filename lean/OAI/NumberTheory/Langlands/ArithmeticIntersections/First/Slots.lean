module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Ready
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror
public import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.BaseAmbient

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

/-- Ready for the full slots results (including local computations). -/
theorem rigging [Arith.HaveSun] [Fire]
    {B : Base} [B.Valid] {o : OrdFrame} {T C} {N : Sky o.kit B.R}
    [N.Good] [N.Mirror] (P : Plate N T C) (G : GLift N) [G.Good] :
    P.Ready ∧ BoxBranchAPI ∧ N.Grouped := by
  let := Arith.haveGroupingKit
  have := G.blue
  exact ⟨outboard P G,boxBranchAPI,inferInstance⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
