module

public import OAI.NumberTheory.Langlands.LocalKernel
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace

/-!
# The classical kernel on idele classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

/-- Sum of local kernels on the idèle class group of a number field (extended
by zero at 1). Uses our convention that local uniformizers correspond to
arithmetic Frobenius, hence contribute at **positive** time. -/
def classicalKernel (F : Type) [Field F] [NumberField F] : Measure (IdeleClass F) :=
  Measure.sum (fun v : Place F => (localKernel v.Comp).map (IdeleClass.single v))

end OAI.NumberTheory.Langlands
