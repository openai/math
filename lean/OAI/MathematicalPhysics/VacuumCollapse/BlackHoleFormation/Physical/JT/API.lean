module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalTeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalVariationDefs

/-!
# Excluding even weakly trapped surfaces up through and just past birth
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false
public section

open Set

class API : Prop where
  result : ∃ D ∈ Backdrop.general, ∀ t : Team, t.OK → t.On D →
    ∀ y ∈ t.disk, ∃ r > t.exp.B y, ∀ x ∈ Ioo t.l 1, x < r →
      let s := t.exp.sol (x, y)
      s.g.NoWeakTrap s.R

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
