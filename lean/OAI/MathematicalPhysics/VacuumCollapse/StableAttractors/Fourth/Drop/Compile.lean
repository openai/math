module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Credits
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketResolver
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Driver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Manifest

-- internal

/-!
# Compiling the coupler for interior tests
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

public section
noncomputable section

open Ep

/-- For a resolver clean first response, we can compile a Sound coupler
for carrying the dual variation. It has a discrepancy, quantified in
`Credits`. -/
theorem compile :
    Usually (∀ z : ℋ XState, Resolver.Clean z →
      ∃ C : ℋ (Coupler .red), Sound C ∧ Credits z C) := /-impl-/ by
  refine (manifest.and sail).mono fun ⟨m, s⟩ z h => ?_
  obtain ⟨f, c, p⟩ := m z h
  exact ⟨_, s _ f c, p⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
