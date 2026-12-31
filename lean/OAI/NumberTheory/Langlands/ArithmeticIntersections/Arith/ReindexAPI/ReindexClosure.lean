module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReindexAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Forward
import OAI.NumberTheory.Langlands.Serre.AbelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure

/-! # ReindexAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem ReindexAPI.proved : ReindexAPI := by
  have := LiftAPI.proved
  exact reindexAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
