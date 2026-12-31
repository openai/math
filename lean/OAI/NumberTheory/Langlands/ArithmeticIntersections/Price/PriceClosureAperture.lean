module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ApertureAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.ClusterRules
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

theorem apertureTheory : ApertureTheory := by
  have := Arith.EvalRank.proved
  exact apertureTheory_of_evalRank

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
