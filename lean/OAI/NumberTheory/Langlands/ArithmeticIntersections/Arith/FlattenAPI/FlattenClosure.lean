module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlattenAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat.FlattenProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # FlattenAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem FlattenAPI.proved : FlattenAPI := by
  have := LiftAPI.proved
  exact Flat.flattenAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
