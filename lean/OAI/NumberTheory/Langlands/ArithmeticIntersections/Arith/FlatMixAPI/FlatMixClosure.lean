module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixAPI.FlatMixProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlattenAPI.FlattenClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure

/-! Flat-mix closure, depends on flattening and existence closures. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem FlatMixAPI.proved : FlatMixAPI := by
  have hf := FlattenAPI.proved
  have := LimitsAPI.proved
  exact FlatMixAPI.of_flatten

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
