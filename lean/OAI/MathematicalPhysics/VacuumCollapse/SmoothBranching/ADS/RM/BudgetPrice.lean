module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears

/-!
# Subpower and polynomial budgets for the reversal

With

    open scoped ADS.RM.BudgetPrice

the `price` tactic knows `1 ≺[faint] m⁻¹` when it sees the budget
`faint`, and `m⁻¹ ≲[coarse] 1` when it sees `coarse`.
Helpful when using slots and scales of years. For example (also
opening some namespaces and using `TimePrice`):

    example : N ^ (-gam) ≺[faint] 1 := by price []
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice

set_option autoImplicit false

public section

open scoped Ultra.Auction

open Ultra

variable [Request] [Design] [Scene]

theorem huge : Huge 0 m⁻¹ := by
  intro x hx
  obtain ⟨a, ha⟩ := std_zero_iff.mp hx
  price [ha]

theorem faint_price : 1 ≺[faint] m⁻¹ :=
  huge.one_strict

theorem coarse_price : m⁻¹ ≲[coarse] 1 :=
  huge.same_poly.1

attribute [scoped price_rule faint] faint_price
attribute [scoped price_rule coarse] coarse_price

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BudgetPrice
