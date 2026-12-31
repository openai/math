module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.Vintage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design.Cask

/-!
# VintageLaw closure
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design

open LatticeModifications

theorem vintageLaw : VintageLaw := by
  let := PIT.Forge.DialLaw.proved
  exact vintageLaw_of_dial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Design
