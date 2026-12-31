module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UltraConeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Collision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodModelClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitsAPI.LimitsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! # UltraConeAPI closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem UltraConeAPI.proved : UltraConeAPI := by
  have := GoodModelAPI.proved
  have := LimitsAPI.proved
  have := ReflectionAPI.proved
  exact cones

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
