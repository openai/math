module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheory.EpochAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.OutcomeClosure
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Epoch closure

The epoch theorem constructs packet stages from wires satisfying the
goodness criterion. Here we close the proof by applying the arithmetic
stabilization theorem.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem epochTheory : EpochTheory := by
  have := Packet.outcomeAPI
  exact epochTheory_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections
