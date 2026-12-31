module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.API
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SphericalFit
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Implementation

-- internal

/-!
# Cone formulas for the spherical family

Additional interface: the conformal geometry in cylinder coordinates.
This uses radial null gauge for a radial potential with good geometric
properties (through both horizons, including the cap).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial

set_option autoImplicit false

open Passage

/-- Radial null gauge in two-cylinder coordinates. -/
def Seed.profile (s : Seed) : Profile := /-impl-/
  s.record.profile

/-- Conformal spherical description. -/
theorem Seed.fit (s : Seed) : SphericalFit s.profile (toPair s.g) := /-impl-/ by
  simpa only [Seed.g, Seed.profile, Seed.record_def] using! s.sound.fit

theorem Seed.rate_inner (s : Seed) : s.profile.rate .inner = s.κ := /-impl-/ by
  simpa only [Seed.κ, Seed.profile, Seed.record_def] using! s.sound.rate_profile _

theorem Seed.rate_outer (s : Seed) : s.profile.rate .outer = s.χ := /-impl-/ by
  simpa only [Seed.χ, Seed.profile, Seed.record_def] using! s.sound.rate_profile _

/-- Continuous parameter dependence for winding. -/
theorem Config.profilePath (cfg : Config) :
    ProfilePath (fun t => (cfg.seed t).profile) := /-impl-/ by
  simpa only [Seed.profile, Seed.record_def] using! cfg.family.path

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial
