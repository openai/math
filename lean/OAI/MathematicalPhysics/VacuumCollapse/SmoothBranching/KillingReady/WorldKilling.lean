module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldStages
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingPatch

/-!
# Killing field exclusion

We exclude nonzero Killing fields already on a ball in the I chamber;
hence also on a connected open development containing it.
See also An1.1; we simply rely on witness stability
as used elsewhere (cf. Me4).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section

open World Filter

class KillingReady [Chambers] : Prop where
  ready : ∀ᶠ n in atTop, ∀ w : Workspace, w.Frame →
    BoxMatchGerm w.g w.ic iCoords (Chambers.gi n) →
    ∀ M, w.I ⊆ M → IsOpen M → IsPreconnected M →
      w.g.Regular 2 M → w.N.NoKilling w.g.mat M

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
