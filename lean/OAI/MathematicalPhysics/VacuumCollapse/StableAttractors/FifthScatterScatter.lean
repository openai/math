module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterInsertion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterPrintedLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Prism.FifthScatterNormalize -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterSplitWorks

-- internal

/-!
# Scattering theorem (Beam.6)

`Normalize` derives all three laws from the core unit-input
approximations of `Core`. Besides multilinearity and scaling,
this involves sharp integral estimates (`Integral` and `Kernel`),
in particular stationary phase retaining the extra cost needed
to reach the weaker polarization channel.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Fifth

-- begin internal

open Ep in
private theorem laws : Usually (ScatterLaw ∧ InsertionLaw ∧ PrintedLaw) := by
  apply (beamOK.and (Prism.coreLaw.and splitGood)).mono
  rintro _ ⟨_, _, _⟩
  exact ⟨Prism.toScatter, Prism.toInsertion, Prism.toPrinted⟩

-- end internal

theorem scatterLaw : Usually ScatterLaw := /-impl-/
  laws.mono fun h => h.1

theorem insertionLaw : Usually InsertionLaw := /-impl-/
  laws.mono fun h => h.2.1

end Fifth

namespace Ep

theorem printedLaw : Usually PrintedLaw := /-impl-/
  Fifth.laws.mono fun h => h.2.2

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
