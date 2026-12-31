module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Cargo
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Stores

-- internal

/-!
# Installation of EDrop’s regular keel and diagonal cargo

See `Stores` for proof; here we wrap these outputs in order to have
a leaner import footprint in shadow builds. They use the Part III
nominal wedge installation; no cleaned variation needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

public section
noncomputable section

lemma ground : Usually Ground := /-impl-/
  Season.ground

lemma loaded : Usually Anchored := /-impl-/
  Season.loaded

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
