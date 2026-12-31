module

public import OAI.NumberTheory.Langlands.DisplayAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Make.Release
import OAI.NumberTheory.Langlands.Wires.ExtensionClosure

/-!
Closure for `Display.Kit` with the scalar and through infrastructure.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

theorem kit [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend] :
    Kit := by
  let := Wires.restrictionKit.{0}
  exact Make.release

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
