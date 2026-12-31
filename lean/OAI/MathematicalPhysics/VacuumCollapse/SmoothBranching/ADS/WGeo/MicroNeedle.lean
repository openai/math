module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIGeometryDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Sheaf

/-!
# Needle probe in flat optics

Reflecting proof, ADS `hgeo`. The through rays at a cell are parametrized near
the radial family as

    x(t) = t n − y

in Minkowski cell coordinates. Thus y = q n + B with q the closest time and
B the impact, and radial rays are y = 0. On the section t = 0, with momentum
p = E n, the contact form is n·dy and the forward rate of p comes from the
negative y-gradient of E times the delay. Here we define the contribution
from self (flat) optics, using unit energy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave

/-- A through-ray probe in cell coordinates, unit Minkowski energy.
Use at `y = 0` for a radial probe. -/
def needle [Zoom] (n : KS2) (y : Fin 3 → K) : Pack.Zond :=
  Pack.twAim ((2 : K) • Pack.momUnit n) 0 y

variable [Request] [Design] [Block] [Loom]

/-- Flat (self) optical reading with zero log parameter. -/
def afRead (x : Sheaf) (n : KS2) (y : Fin 3 → K) : K :=
  ∫ᶻ w, (Pack.afOpt 0 (x w) (x w) (needle n y)).re ∂gridZ

/-- Flat contribution to the angular and energy motion of a radial ray,
given as momentum velocity. The energy rate is its component along n. -/
def afWind (x : Sheaf) (n : KS2) : Fin 3 → K :=
  fun i => -difZ (afRead x n) 0 (Pi.single i 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
