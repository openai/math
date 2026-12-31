module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CovBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Params
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.HalfFrameDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Roll.Fields

-- internal

/-!
# Choice of the frozen spectrum

We will use this with the macro background `wheel`. See `Cov.SpectrumAPI` for properties. Notably independent
of mass, so usable in constructing it. Kept here as a small standalone
(non-exposed) definition for the interface.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

/-- Spectrum from a macro metric and gas. -/
def spectrum [Trial] (c : Cell) : Spectrum := /-impl-/ {
  k x := Ray.cov (c.g x) 0
  pol x ξ := Root.pol (c.g x) (Ray.cov (c.g x) 0 ξ)
  d x ξ := Roll.density c 0 x ξ / Beam.fluxwt (c.g x) ξ }

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
