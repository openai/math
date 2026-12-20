module
public import OAI.NumberTheory.HeckeWeil.Money.Driver

/- Mathlib was a reference during the development of this tactic. -/

namespace OAI.NumberTheory.HeckeWeil.Money
public section

attribute [money_add Real.pi] Real.two_le_pi Real.pi_le_four
attribute [money_add ENNReal.toReal] ENNReal.toReal_nonneg
attribute [money_add NNReal.toReal] NNReal.coe_nonneg

end
end OAI.NumberTheory.HeckeWeil.Money
