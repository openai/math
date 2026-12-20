module

public import OAI.NumberTheory.HeckeWeil.AR.Flags

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open OAI.NumberTheory.HeckeWeil.AR

/-- Strict level (`x > t`). Compare HW.AR.cut for weak levels. -/
def strictCut {X : Type*} [Flags X] (x : X) (t : ℝ) : Obj X :=
  ⨆ s > t, cut x s

end OAI.NumberTheory.BSD.RADCOM
