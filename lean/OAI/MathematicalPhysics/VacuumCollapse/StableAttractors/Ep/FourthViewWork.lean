module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewExtension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

/-!
# The working-cylinder view

`workV`: view of weight one on the working domain.
`workH`: corresponding harbor for past extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

variable [Epoch]

@[expose] public section

/-- Choose an aperture no larger than .01. -/
def workAperture [Cur] (a : ℝ) : ℝ :=
  Harbor.pastAperture (work a)

def workV (a : ℋ ℝ) : View K (X 4) :=
  View.of K (work a)

def workH [Cur] (a : ℝ) : Harbor 4 :=
  ⟨work a, workAperture a, some 0⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
