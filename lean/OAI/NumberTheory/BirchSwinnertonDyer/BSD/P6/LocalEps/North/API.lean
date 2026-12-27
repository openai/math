module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Money
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Till.Dex

/-!
# Integral prices and pairing unit from a model of the Galois complex
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

public noncomputable def accounts {p : Nat.Primes} (V : Hue p) (h : V.c.Integral) :
    Accounts V := by
  exact Till.Counter.accounts ⟨V,h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
