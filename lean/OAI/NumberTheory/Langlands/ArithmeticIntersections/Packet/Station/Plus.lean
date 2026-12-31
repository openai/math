module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Receipt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Roll

/-!
# Addendum to Station.Receipt: intrinsic numerical corner claims

See `Duet.Roll` for definitions of the raw certificates.

The fields for stabilized height give the lower bound after relaxation,
and certify sharpness by approximants from the packet and a *single*
auxiliary packet. Arbitrary positive-rank split constant passive corner is OK.

Likewise for the slot-price formula `stabilization:probe`. Since
there is no particular minimizer required, our certificate of
attainment in the corner completion consists of a Cauchy family. It
has the extra approximate permutation invariance (`Cap.defect`) which
gives singleton support in the completion.

`d` is the length charge (the other width in the triangle formula).
`B` is the price for the whole slot, so for raw computation in a word
whose passive cap has rank `ρ`, the factor converting the objective
is packet-size / `ρ`. We charge only for length above the appropriate
base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}
namespace Station
open Duet

structure Plus (A : Station G ι K) (N : Profile G → ℝ → ℝ → ℝ)
    (h : ℝ → Profile G → ℝ≥0∞) : Prop where
  height_floor (q : Slice G ι) (j : ι) (hq : ∀ i ∈ q.base.support, i < j)
      (f : Profile G) :
    FloorHeight (A.gauge j) (stationSize q.level) (A.ask q j f) (h q.width f)
  height_recover (q : Slice G ι) (j : ι) (hq : ∀ i ∈ q.base.support, i < j)
      (p : ℕ) (hp : 2 ≤ p) (C : Cap (A.gauge j) (stationWord p))
      (f : Profile G) :
    C.Recovery (stationSize q.level) (A.rootSlot q) (A.ask q j f) (h q.width f)
  probe_floor (q : Slice G ι) (j : ι) (hq : ∀ i ∈ q.base.support, i < j)
      (f : Profile G) (hf : f.Jordan) (d : ℝ) (hd : 0 ≤ d) :
    FloorBid (A.gauge j) (stationSize q.level) (A.rootSlot q)
      (A.ask q j f) d (N f d q.width)
  probe_attain (q : Slice G ι) (j : ι) (hq : ∀ i ∈ q.base.support, i < j)
      (p : ℕ) (hp : 2 ≤ p) (C : Cap (A.gauge j) (stationWord p))
      (f : Profile G) (hf : f.Jordan) (d : ℝ) (hd : 0 ≤ d) :
    C.Attains (stationSize q.level) (A.rootSlot q) (A.ask q j f) d (N f d q.width)

end Station
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
