module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondRate
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Some derived parameters for the radiation construction

Roles:

* `b`: basic unit for pricing (cost b ~ size `K^(-b)`); large in our hierarchy
* `theta`: much higher accuracy threshold
* `uBudget`: cost at the controller scale
* `DP`, `DB`: delays in units of log K, respectively for slot timing and batch length
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

variable [Epoch]

@[price_unfold] def b : ℝ := β * s
@[price_unfold] def theta : ℝ := 10000 * b
@[price_unfold] def uBudget : ℝ := 1.70 * b
@[price_unfold] def DP : ℝ := dp * s
@[price_unfold] def DB : ℝ := db * s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
