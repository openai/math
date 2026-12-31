module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.RentalLaw.Rental
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Rent
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CloseGuild
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BonanzaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Closure

/-! Rental closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

theorem haveRentalLaw : RentalLaw := by
  have := haveGuild
  have := Salaire.law
  exact rents @Cuisine.bonanza

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
