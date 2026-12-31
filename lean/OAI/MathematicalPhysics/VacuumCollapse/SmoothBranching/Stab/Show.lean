module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData

/-!
# Station together with site

Data type for undetuned, geometrically realized stations (H); no
constraints attached here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section
noncomputable section

@[ext]
structure Show (θ : Turf) extends Run θ where
  site : Cal.Site
  deriving Inhabited

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
