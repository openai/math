module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies

/-!
# Using the long circle
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

noncomputable section

variable [Request] [Design] [Moment]

instance yearPeriod : RM.Period := ⟨Yradius, one_le_Yradius⟩

theorem rad_eq : RM.Period.rad = Yradius := rfl

theorem len_eq : RM.Period.len = Yperiod := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
