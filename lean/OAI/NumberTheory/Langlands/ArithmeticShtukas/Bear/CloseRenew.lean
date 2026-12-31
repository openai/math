module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Renew
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Drink
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BonanzaClosure

/-! Era renewal closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

theorem haveRenewLaw : RenewLaw := by
  constructor
  intro I K _ _ T x m U p s F σ r a b ok
  have := PIT.openWater
  have := PIT.harborCore
  have := PIT.Forge.burstLaw
  have := Cuisine.bonanza
  exact poseSale a b ok drink

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
