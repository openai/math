module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveFinite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Finite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.BXClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem haveFinite : HaveFinite := by
  have := BX.theory
  exact BX.haveFinite

end OAI.NumberTheory.Langlands.ArithmeticIntersections
