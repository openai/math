module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seeded
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MatchPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Auction.AuctionMarket
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.SeedGenerate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seeded.SeedZoom
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TriangleKernel

/-!
# Assembly of pricing from seed estimates and match pricing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [SecondCountableTopology G] [T2Space G]
variable {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] {S : Space}

theorem Stage.priced_seed [MatchPricing] (T : Stage G ι S)
    (h : T.Indisc) (s : T.slots.Seeded) : T.Priced := by
  have g := s.generated h
  have a := auction (T := T) ⟨g, s.covariant⟩
  exact {
    a.prices with
    seams := s.seams g s.covariant a.market
    zoom := fun {j} _ _ hp hq _ e => s.cut_zoom g (T.period j) hp hq e
    tendsto_height := a.tendsto_height
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
