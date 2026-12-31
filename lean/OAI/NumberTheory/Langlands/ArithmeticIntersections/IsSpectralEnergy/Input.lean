module

public import OAI.NumberTheory.Langlands.IsSparse.SparseDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Energy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraMixed

/-!
# Input for spectral theory with compact group labels

Collects energy laws (from stabilization) and mixed inequality (with cap condition),
for `transfer:mixed`. Input can be used in either phase or stabilized setting.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Energy with mixed prime law. By convention, extend the shift law `h` by
*arbitrary* probabilities at omitted primes `p ∈ S`. -/
structure IsSpectralEnergy (E : (TimeGroup G → ℝ) → ℝ≥0∞) (S : Set Nat.Primes)
    (h : Nat.Primes → Measure G) : Prop extends IsEnergy E where
  sparse : IsSparse S
  prob (p) : IsProbabilityMeasure (h p)
  mixed : HasMixed (TimeGroup.kappa G) E (rawCross S h)
  cap : HasEnergyCap E

end OAI.NumberTheory.Langlands.ArithmeticIntersections
