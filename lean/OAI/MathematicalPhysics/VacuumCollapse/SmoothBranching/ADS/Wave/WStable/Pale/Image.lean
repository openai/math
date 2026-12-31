module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.PaleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Preset

/-!
The normalized actual ground profile and the norm have leading terms
from the limiting ground solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack WGeo Mem Fan

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

class Image [UniformPair] : Prop where
  close (i : Side) : Price (1 - a₀) (seed i - UniformPair.u i)
  length (i : Side) :
    Price (1 - a₀) (plume⁻¹ * knorm2 (X i) - K.sqrt (mass i / Pose.f i))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Pale
