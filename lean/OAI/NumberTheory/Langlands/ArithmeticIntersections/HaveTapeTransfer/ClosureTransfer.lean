module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.TransferProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRow.Row
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.TransferHeight
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

attribute [local instance]
  HaveTapeRank.proved HaveTapeRow.proved

public theorem HaveTapeTransfer.proved : HaveTapeTransfer := by
  constructor
  intro R i P L t G _ _ _ _ _ _ _ _ l m v
  obtain ⟨S,T,_,_,e⟩ := v.aligned_stage
  exact Tape.Label.finalize_phase v e.toHasHeightLaw

end OAI.NumberTheory.Langlands.ArithmeticIntersections
