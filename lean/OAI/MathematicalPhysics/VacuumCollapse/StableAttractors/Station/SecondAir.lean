module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobby
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds

/-!
# Ray labels in aligned coordinates

Adapters to use the station geometry with beams and the controller.
All book-keeping here uses reference time **zero** (for horizon labels
and zoom labels).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ray Cyl Wedge

variable {c : Source.Config} (s : Station c)

/-- Interior horizon gap in aligned variables; negative inside. -/
def airGap (x : X 4) : ℝ := gap (s.H .inner) (s.orbit.phi x)

/-- Phase point in Eulerian variables from its aligned counterpart. -/
def euler (t : ℝ) (z : Phase 3) : Phase 3 := sliceLift s.orbit.phi t z

/-- Phase point in aligned variables from its Eulerian counterpart. -/
def align (t : ℝ) (z : Phase 3) : Phase 3 := sliceLift s.orbit.psi t z

variable (t : ℝ) (z : Phase 3)

/-- Past label of an aligned ray launch. -/
def airLabel := pastLabel s.G s.H t (s.euler t z)

/-- Horizon crossing time of the ray. -/
def airTime := hTime s.G s.H t (s.euler t z)

/-- Horizon generator label of the crossing event. -/
def airCross := hLabel s.G s.H t (s.euler t z)

/-- Comoving phase limit of an aligned ray (in the good-tail case). -/
def flake : Phase 3 := s.zoom.label 0 t (s.euler t z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
