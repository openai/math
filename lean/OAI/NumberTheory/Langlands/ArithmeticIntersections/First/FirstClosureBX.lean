module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BX.BX
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Fire
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BXProof
import OAI.ArithmeticGeometry.Langlands.BranchClosure

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

theorem bx : BX := by
  exact @bx_of_fire fire boxBranchAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
