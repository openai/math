module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.OutcomeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Wires.Kit
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StabilizeConstruction.StabilizeClosure

/-! # Closure of arithmetic stabilization theorem -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

public theorem outcomeAPI : OutcomeAPI := by
  have := Arith.ChargeTensorAPI.proved
  have := Arith.EvalRank.proved
  constructor
  intro R _ S
  exact ⟨S.produce S.kit.stabilize⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
