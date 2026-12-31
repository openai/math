module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughHPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastPeriod

/-!
# Budgets in years and the long-circle instance

With the scene of parameters and the long time circle as in ADS Y setup,
`faint` allows subpower losses, `coarse` polynomial, relative to m⁻¹.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra

variable [Request] [Design] [Scene]

instance scenePeriod : HPeriod where
  period := Years.yearPeriod

abbrev faint : Budget := Budget.subpow 0 m⁻¹
abbrev coarse : Budget := Budget.poly 0 m⁻¹

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
