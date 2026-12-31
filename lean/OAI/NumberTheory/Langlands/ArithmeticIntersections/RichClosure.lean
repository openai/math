module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochTheoryPlus.Rich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RichBuilder
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.SpaceULClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.OutcomeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure

/-!
# Closure for EpochTheoryPlus
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

theorem epochTheoryPlus : EpochTheoryPlus := by
  have := Packet.outcomeAPI
  have := Arith.EvalRank.proved
  exact epochTheoryPlus_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections
