module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Certificate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum

/-!
# Energy of stabilized slots with the weak fee hypothesis

Final analytic output for a Forum. See also `Energization` and `Certificate`.
Like in `Stage.Stage`, remember parent-width normalization in `cost_eq`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set Filter Function Langlands.TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

variable {ι : Type} [LinearOrder ι] {S : Space}

structure Forum.Energized (T : Forum G ι S)
    (h : ℝ → Profile G → ℝ≥0∞) (E : (TimeGroup G → ℝ) → ℝ≥0∞) : Prop extends HasHeightLaw h E where
  cost_eq (i : ι) (p : Pack) (b : MP G ι) (hb : ∀ j ∈ b.support, j < i) (f : Profile G) :
    ENNReal.ofReal p.size * T.gauge i (T.slot p (b + Finsupp.single i f)) =
      h (p.size - b.mass) f
  energy : IsEnergy E
  cert : Certificate T.slots.number h E

theorem Forum.Energized.slot_eq {T : Forum G ι S} {h : ℝ → Profile G → ℝ≥0∞}
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (he : T.Energized h E)
    (i : ι) (p : Pack) (f : Profile G) :
    ENNReal.ofReal p.size * T.gauge i (T.slot p (Finsupp.single i f)) = h p.size f := by
  simpa only [zero_add, Finsupp.mass, Finsupp.sum_zero_index, sub_zero] using
    he.cost_eq i p 0 (by simp) f

/-- The weak case reduces to the strong one, and gives all analytic conclusions. -/
class WeakEnergy : Prop where
  strong
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {S : Space} (T : Forum G ℝ S)
    (hw : T.Weak) (hi : T.Indisc) : T.Strong
  certify
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {S : Space} (T : Forum G ℝ S)
    (hw : T.Weak) (hi : T.Indisc) : ∃ h E, T.Energized h E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
