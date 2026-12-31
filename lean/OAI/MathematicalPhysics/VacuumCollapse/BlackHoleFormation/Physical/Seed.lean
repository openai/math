module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalProvisions

/-!
# Restoring the actual MG even before optical selection

This stage already lets us realize ADM readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical

set_option autoImplicit false

public class RestoreAPI : Prop where
  build {a v b f m} (h : Provisions a v b f m) :
    ∃ s : Setup a v b, ∃ p, s.Ready f m ∧ s.scene.Restored p f

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical
