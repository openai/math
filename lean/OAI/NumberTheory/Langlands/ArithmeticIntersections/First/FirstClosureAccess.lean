module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Access.Access
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.AccessTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXClosure

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

theorem access : Access := by
  let := BX.theory
  exact access_of_bx

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
