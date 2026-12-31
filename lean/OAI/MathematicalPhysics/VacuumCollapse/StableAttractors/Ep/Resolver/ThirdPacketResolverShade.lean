module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.HasShade
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketResolver
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketResolver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Engage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Recording

-- internal

/-!
# The clean variation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

public section
noncomputable section

open ER Fourth.I

theorem clean_shade : Usually (∀ x : ℋ XState, Clean x → HasShade 0.02 x) := /-impl-/ by
  apply Usually.mono (construction.and engine)
  rintro _ ⟨c, h⟩ x hx
  exact (h c.2).2.shade hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
