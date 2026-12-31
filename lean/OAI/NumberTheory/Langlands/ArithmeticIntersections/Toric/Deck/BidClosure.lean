module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Bid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.Scale
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Scout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationClosure
import OAI.NumberTheory.Langlands.PNT.Disc

/-! Toric search closure (depends on other closures). -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck

open ArithmeticGeometry.Langlands

theorem bidAPI : BidAPI := by
  have := PNT.discBound
  have := First.scoutTheory
  have := boxBranchAPI
  have := Pave.closure
  exact bid_theory

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck
