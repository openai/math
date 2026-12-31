module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HasHeightLaw.HeightLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage

/-!
# Energy of stabilized packets

Proof interface. In indiscernible epochs the slot heights satisfy
the affine and semienergy laws. `T.Energized h E` gives the common
width-dependent height function, derived properties and energy.
`Energization` asserts existence for real epochs.

Compare P1 stabilization:main.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {ι : Type} [LinearOrder ι] {S : Space}

/-- All gauge costs of active slots in fresh charts are given by the
single width-dependent function `h`. Note gauges in `Stage` are normalized
in the parent packet. -/
structure Stage.Energized (T : Stage G ι S)
    (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop extends HasHeightLaw h E where
  cost_eq (i : ι) (p : Pack) (b : MP G ι) (hb : ∀ j ∈ b.support, j < i) (f : Profile G) :
    ENNReal.ofReal p.size * T.gauge i (T.slot p (b + Finsupp.single i f)) =
      h (p.size - b.mass) f

theorem Stage.Energized.slot_eq {T : Stage G ι S} {h : ℝ → Profile G → ℝ≥0∞}
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (he : T.Energized h E)
    (i : ι) (p : Pack) (f : Profile G) :
    ENNReal.ofReal p.size * T.gauge i (T.slot p (Finsupp.single i f)) = h p.size f := by
  simpa only [zero_add, Finsupp.mass, Finsupp.sum_zero_index, sub_zero] using
    he.cost_eq i p 0 (by simp) f

class Energization : Prop where
  exists_energized
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {S : Space} (T : Stage G ℝ S) (hi : T.Indisc) :
    ∃ h E, T.Energized h E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
