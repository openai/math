module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreasePaint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationAPI

/-! # No-trap provider output -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap

set_option autoImplicit false

public section

open SmoothBranching
open Filter Set

/-- No trapped set in the creased workspace retention. -/
class Win [Worlds] : Prop where
  result : ∀ᶠ n in atTop, let w := Worlds.w n; ¬ ∃ K, w.g.OuterTrapSet (w.preC ∩ w.P) K

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.NoTrap
