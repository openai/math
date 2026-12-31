module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-! # Smallness of kit perturbations -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

public section

open Ultra

namespace KitPrice
open scoped Ultra.Auction
attribute [scoped price_def] kitSize
end KitPrice

open scoped KitPrice

lemma kitSize_pos [Request] [Design] [Moment] : 0 < kitSize := by
  price []

lemma kitSize_small [Request] [Design] [Scene] : kitSize ≺ 1 := by
  price []

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
