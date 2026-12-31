module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Pricing
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Lens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PowerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Auction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Fair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Assembly
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.LensApply
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakDLOVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure

/-!
# Pricing in stabilization alongside the Receipt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

attribute [local instance] power weakDLOVia stabilization

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {K : WordKit}

namespace Station

/-- Results over new epoch orders; no provenance requirement. -/
theorem invoice {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (B : Station G ι K) (m : B.MDS) (T : K.Stabilization) (h : B.Indisc T) :
    let F := B.forum T m
    ∃ (s : F.Strong), (F.stage s).Priced ∧ ∃ k E, B.Receipt T F.slots.number k E := by
  let F := B.forum T m
  have hw := B.weak_forum T m
  have hi : F.Indisc := B.indisc_forum T m h
  have hp := Stabilization.priced (F.stage (WeakDLO.strong F hw hi)) hi
  refine ⟨_,hp,?_⟩
  have hs : F.slots.Seams := hp.seams
  have small (p q : Slice G ι) (f : Profile G) :
      IsLUB (B.payouts p q (Bid.Small f)) (F.slots.number f p.width q.width) := by
    have he := hs.size (wire_ne p q) f
    rw [Slice.width_chart, Slice.width_chart] at he
    rw [← he]
    exact small_isLUB p q B T m f
  obtain ⟨_,_,he⟩ := WeakDLO.certify F hw hi
  exact ⟨_,_,formula_of_energized he, he.cert, he.toHasHeightLaw, hs.market,
    small, fun p q f => fair_isLUB B p q m (small p q f)⟩

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
