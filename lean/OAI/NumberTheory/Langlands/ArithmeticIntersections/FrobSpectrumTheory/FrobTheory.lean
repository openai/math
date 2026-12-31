module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MatchesFrob

/-!
# Early target: spectrum for Frobenius
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections


class FrobSpectrumTheory : Prop where
  exists_spectrum (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    ∃ S h, IsSpectrum S h ∧ MatchesFrob K S h

end OAI.NumberTheory.Langlands.ArithmeticIntersections
