module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.PressLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Produce
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.CloseGuild
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BonanzaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Closure

/-! Press closure. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

theorem havePressLaw : PressLaw := by
  have := haveGuild
  have := Salaire.law
  exact pressLaw @Cuisine.bonanza

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
