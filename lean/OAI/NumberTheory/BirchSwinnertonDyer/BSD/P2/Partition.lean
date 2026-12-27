module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Adapted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PartitionImpl.PartitionImpl

/-! Common subdivisions at any level of definition. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory

namespace Pole

/-- Common partition for finitely many poles descending to a fixed level.
Any desired cells at this or lower levels can be included by inserting their
poles among the inputs (see `Adapted.disjoint_or_refines`). -/
theorem exists_partition_level (s : Finset Pole) (F : Level) (hs : ∀ p ∈ s, p.AtLevel F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, Cell.Partition t F ∧ (∀ p ∈ s, p.Adapted t) ∧ (∀ c ∈ t, Cell.dur c ≤ ε) := by
  exact PartitionImpl.exists_partition_level s F hs hε

end Pole

lemma Cell.measurableSet (c : Cell) : MeasurableSet c.set := by
  exact PartitionImpl.measurableSet c

/-- Cylinder masses. -/
lemma Cell.measure_set (c : Cell) : Label.μ c.set = ENNReal.ofReal c.mass := by
  exact PartitionImpl.measure_set c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
