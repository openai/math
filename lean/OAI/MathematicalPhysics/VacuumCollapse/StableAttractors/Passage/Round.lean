module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SphericalFit

/-!
# Round model hypotheses
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

open Cyl

/-- Spherical inputs with ample regularity for the ray arguments;
we take stationary representatives on both cylinders. -/
structure Round (a : Profile) (g : Pair) : Prop extends SphericalFit a g where
  good : Good 20 g
  periodic : ∀ s L, Periodic (g s) L

def sphereH : Horizon := fun _ => 0.25

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
