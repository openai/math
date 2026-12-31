module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Burn
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.RoundLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ReroleLaw

/-!
# Money kit

Laws for wallet pricing (extending travel).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open LatticeModifications Emission

class MoneyKit : Prop where
  travel : TravelKit
  burn : BurnLaw
  round : RoundLaw
  rerole : ReroleLaw

namespace MoneyKit
attribute [instance low] travel burn round rerole
end MoneyKit

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
