module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.WidthAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.IsSpectralEnergy.Input

/-!
# Early spectral energy (statement)

A precursor to `EarlyTheory`, without the passage through the modes theorem.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

class EarlyEnergyTheory : Prop where
  energy {o T} {M : Machine o T} {B : Base} [B.Regular] [B.R.Full]
    {n} {m : o.Axes} {W : o.Width} :
    M.Medium → 0 < m.ρ → 0 < W.w → M.Paired B n m W →
    ∃ E, IsSpectralEnergy E (ramPrimes (T.K n)) (frobLaw (T.K n))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
