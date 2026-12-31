module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitGloss
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGlideDefs

/-!
# Further structure of the Hessian

The order-zero normalized Hessian has a wall-piece decomposition:
order by order through two steps it uses coefficients whose transmission
matches the order. The resulting `Fresco` property of the operator
complements the principal symbol description of `KitGloss`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM

class KitFresco [Request] [Design] [Scene] [RawKit] [Kit] [Gloss] : Prop where
  k : Fresco .base 1 opK sideK
  k_sub : Fresco .base kitSize (opK - opEmpty) (fun s => sideK s - opEmpty)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
