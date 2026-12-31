module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Pipeline

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Combine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.BidClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hub.Foundation
import OAI.NumberTheory.Langlands.Win.WinRoomProof
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureOfferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResonanceClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Width
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Scout
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationClosure

/-!
# Before assembly

Isolate the result on stages in `Integration`. Together with the Price results,
this yields the ramification rules before assembly.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open ArithmeticGeometry.Langlands

attribute [local instance]
  Arith.HaveCanSpec.proved Arith.haveGroupingKit
  First.offerAPI resonanceTheory First.widthTheory First.scoutTheory
  Pave.closure Deck.bidAPI Win.roomAPI boxBranchAPI

theorem before_assembly (B : Base) [B.Valid] : Prepared B :=
  prepared (fun h => Mixed.Hub.works_zero h)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
