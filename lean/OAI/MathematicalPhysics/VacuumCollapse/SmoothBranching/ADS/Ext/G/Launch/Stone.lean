module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Cell

/-!
# The walls on a dial setting

Reflecting proof (ADS Chapter G). On a dial we launch waves for
the sampled metrics `stone` in the moat. Compared to the domain of
the exterior iteration this domain has extra room at both ends.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

/-- Sampling the dial metric. -/
def stone (z : Dial) : Lab.LabTen :=
  Lab.stamp Dress.speed.ν (Dress.g z)

def shell5 : Set (KV 4) := Lab.shell (edge 5) 1

/-- The closed shell `shell5` together with halos at both ends. -/
def moat : Set (KV 4) :=
  {x | chi x ∈ Pulse.lane Beacon.pilot.width ∨ High (c 170) (chi x - Pulse.wallAngle)}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
