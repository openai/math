module

public import OAI.NumberTheory.Langlands.Fock.Rack
import OAI.NumberTheory.Langlands.Fock.Floor.Flash
import OAI.NumberTheory.Langlands.Fock.Film

/-!
Closure for Fock convolution.
-/

public section

namespace OAI.NumberTheory.Langlands.Fock

theorem rack_closed : RackLaw where
  pairable v := (Floor.screenable v).pairable

end OAI.NumberTheory.Langlands.Fock
