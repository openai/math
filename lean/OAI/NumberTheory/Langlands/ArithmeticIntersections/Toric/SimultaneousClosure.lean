module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Unified

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Integration
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Budget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Jets.Coarse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.BidClosure
import OAI.NumberTheory.Langlands.PNT.Disc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.LimitSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.Base.HaveHome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Average
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.AggClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Structured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ColorFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureOfferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Width
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Scout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PriceClosureAperture
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationClosure

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open ArithmeticGeometry.Langlands

attribute [local instance]
  Arith.HaveTiltTrick.proved PNT.discBound
  Arith.LimitSpecAPI.proved Arith.HaveCanSpec.proved
  Arith.haveGroupingKit Base.haveHome
  Mixed.aggAPI Mixed.Finish.locAPI Mixed.Finish.avgHubAPI Mixed.Finish.hubTransferAPI
  ETape.StructureAPI.proved Mixed.ColorTheory.proved ETape.MapTheory.proved
  First.offerAPI resonanceTheory First.widthTheory First.scoutTheory Price.apertureTheory
  Pave.closure Deck.bidAPI Win.roomAPI boxBranchAPI

theorem toric : Theorem := by
  exact core

theorem exists_jets (B : Base) [B.Valid] : ∃ J : Jets B 0.54, J.Laws := by
  obtain ⟨_,_,_,h⟩ := toric B
  exact ⟨_,h⟩

theorem exactGeometry : Jets.ExactGeometry := by
  exact Jets.budget

theorem geometry : Jets.Geometry :=
  exactGeometry.toGeometry

theorem persistence : Jets.Persistence := by
  exact Jets.coarsen (fun _ _ => inferInstance) exactGeometry

theorem unified : Unified := by
  exact full toric exactGeometry persistence

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
