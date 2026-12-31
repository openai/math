module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Station together with site

Data type for undetuned, geometrically realized stations (H); no
constraints attached here.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

@[ext]
structure Show (θ : Turf) extends Run θ where
  site : Cal.Site
  deriving Inhabited

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
