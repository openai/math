module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWide

/-!
# Station in aligned coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

@[expose] public section

noncomputable section

open Wedge Cyl

variable {c : Source.Config}

/-- Inner zoom. -/
def zoom (S : Station c) : Zoom :=
  ⟨S.G .inner, S.orbit.phi, S.orbit.psi, S.v⟩

/-- Inner zoom using wide extension for the metric. -/
def wideZoom (S : Station c) : Zoom := { S.zoom with g := S.wide .inner }

/-- Sufficient conditions for wedge domains and zoom theory. -/
structure Winds (S : Station c) : Prop where
  opt : StationOpt c.M c.α S.L S.G S.H S.mark
  rates : Source.Good c S.v
  many : 100 ≤ c.M
  periodic : Function.Periodic S.frame S.L
  valid : ∀ t, (S.frame t).Valid
  deriv : ∀ t, HasDerivAt S.frame (Source.frameVel (S.G .inner) S.v t (S.frame t)) t
  tracks : Source.Tracks S.mark S.frame
  reg : COn (10*c.N) (S.G .inner) (tube 1)
  frame : COn (10*c.N) S.frame Set.univ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
