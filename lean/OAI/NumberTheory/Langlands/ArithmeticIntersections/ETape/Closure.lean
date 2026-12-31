module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClosureBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClosureAge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReversalAPI.ReversalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveReversePlaces.ReversePlaces
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ViaPrimal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeRank.Rank
import OAI.NumberTheory.Langlands.PNT.Hecke

/-! Emitter tape closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

instance : RankAPI := by
  have := Arith.ReversalAPI.proved
  have := HaveReversePlaces.proved
  have := PNT.primeTheorem
  have := HaveTapeRank.proved
  exact via_rank

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
