module

public import Mathlib.MeasureTheory.Measure.Haar.Basic

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open MeasureTheory

/-- Haar probability, i.e., mass one. -/
def haarProb (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure ⊤

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
