module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sail
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.SailClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.RFClosure

/-! # Activation of the sailing law -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open LatticeModifications

theorem SailLaw.proved : SailLaw := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := Test.rfLaw
  exact sailLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
