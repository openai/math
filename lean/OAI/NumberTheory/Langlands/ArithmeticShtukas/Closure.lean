module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Horizon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Atlas.Sales.Land

/-!
# Annual peg seller
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure

open Icarus
open Icarus.Atlas.Sales

theorem horizon [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
    [Serre.Available.{0}] [Brew] [Blend] : Horizon := by
  exact { sell _ ports opened money :=
    ⟨{ wins := Winds
       deliver _ _ := deliver ports opened money
       move _ := Atlas.Sales.shift opened
       anchors b p := moored b p opened }⟩ }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure
