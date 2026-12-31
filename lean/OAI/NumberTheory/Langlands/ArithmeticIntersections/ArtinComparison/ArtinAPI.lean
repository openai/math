module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MatchesFrob
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeWave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ExplicitArtinDefs
public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs

/-!
# Artin explicit formula from the spectrum

Mode-by-mode comparison for P1 `uni:artin`, including slightly broader tests
for later use.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

class ArtinComparison : Prop where
  spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (ρ : UDual Gal(K/ℚ)) : IsArtinExplicit ρ.char (artinExplicit ρ.char)
  wave {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
    (hs : IsSpectrum S h) (hm : MatchesFrob K S h)
    (ρ : UDual Gal(K/ℚ)) {f : ℝ → ℂ} (hf : IsWeilTest f) :
      modeWave S h ρ f = (artinExplicit ρ.char).trace f
  smooth {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Set Nat.Primes} {h : Nat.Primes → Measure Gal(K/ℚ)}
    (hs : IsSpectrum S h) (hm : MatchesFrob K S h)
    (ρ : UDual Gal(K/ℚ)) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      modeWave S h ρ f = (artinExplicit ρ.char).trace f

end OAI.NumberTheory.Langlands.ArithmeticIntersections
