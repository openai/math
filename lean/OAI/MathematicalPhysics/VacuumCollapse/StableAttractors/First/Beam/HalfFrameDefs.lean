module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root.HalfRootDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull

/-!
# Flux-normalized polarization

Definitions shared by beam and radiation symbols; separate for a small
import cone. See `Venue` (frame estimates).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false

abbrev Profile := Polar → Mat 4

def fluxwt (g : Mat 4) (v : X 3) : ℝ :=
  g.dens * Ray.vel g 0 v 0

/-- Polarization frame with unitary flux normalization. -/
def frame (g : Mat 4) (v : X 3) : Profile :=
  (Real.sqrt (fluxwt g v))⁻¹ • Root.pol g (Ray.cov g 0 v)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
