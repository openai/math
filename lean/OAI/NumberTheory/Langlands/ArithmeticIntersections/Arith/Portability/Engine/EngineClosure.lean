module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.EngineProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralClosure
import OAI.NumberTheory.Langlands.Transverse.Closure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

theorem Engine.proved : Engine := by
  have := NeutralEchoAPI.proved
  have := Transverse.approxAPI
  have := HaveCanSpec.proved
  exact engine

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability
