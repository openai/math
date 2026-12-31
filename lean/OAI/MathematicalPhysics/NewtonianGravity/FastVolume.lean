module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open MeasureTheory
open scoped FastNormed FastBox

set_option maxSynthPendingDepth 3

/-- Bundled companion volume for `FastBox`. -/
class FastVolume (E : Type) [FastBox E] where
  [ms : MeasureSpace E]
  [bs : BorelSpace E]
  [haar : Measure.IsAddHaarMeasure (volume : Measure E)]

attribute [implicit_reducible] FastVolume.ms

namespace FastVolume

instance : FastVolume ℝ := {}
instance : FastVolume ℂ := {}
instance (ι : Type) [Fintype ι] : FastVolume (EuclideanSpace ℝ ι) := {}
instance (ι : Type) [Fintype ι] : FastVolume (EuclideanSpace ℂ ι) := {}

section
variable (E : Type) [FastBox E] [b : FastVolume E]

scoped instance (priority := 1001) : MeasureSpace E := b.ms
scoped instance (priority := 1001) : MeasurableSpace E := b.ms.toMeasurableSpace
scoped instance (priority := 1001) : BorelSpace E := b.bs
scoped instance (priority := 1001) : Measure.IsAddHaarMeasure (volume : Measure E) := b.haar

include b
scoped instance (priority := 1001) : SFinite (volume : Measure E) := inferInstance
scoped instance (priority := 1001) : IsLocallyFiniteMeasure (volume : Measure E) := inferInstance
scoped instance (priority := 1001) : Measure.IsOpenPosMeasure (volume : Measure E) := inferInstance
scoped instance (priority := 1001) : IsFiniteMeasureOnCompacts (volume : Measure E) :=
  inferInstance

end

instance (E F : Type) [FastBox E] [FastVolume E] [FastBox F] [FastVolume F] :
    FastVolume (E × F) where
  haar := inferInstanceAs (Measure.IsAddHaarMeasure
    ((volume : Measure E).prod (volume : Measure F)))

instance (ι E : Type) [Fintype ι] [FastBox E] [FastVolume E] : FastVolume (ι → E) := {}

end FastVolume

end OAI.MathematicalPhysics.NewtonianGravity
