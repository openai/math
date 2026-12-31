module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Provision
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Launchpad
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Closure

/-! # Provision closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications

theorem provided_closed [Probe.PricingAPI] : ProvidedAPI := by
  let := Sweep.dash_closed
  exact providedAPI

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
