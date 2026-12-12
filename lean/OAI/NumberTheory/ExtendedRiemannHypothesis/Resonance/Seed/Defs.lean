module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Bank
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Saturation

/-!
# High seed

Common interface for both stages of producing a high seed.
See also the variant in `Resonance.Seed.Bank`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor Primes

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Seed predicate on a view and observable, at specified wall height. -/
structure IsSeedAt (Z : ℕ → ℝ → ℝ)
    (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile)
    {E : Type} [Finite E] (V : View Plane E)
    {n : ℕ} (o : Sig n E (𝓞 K)) : Prop where
  birth : H.center V ≤ J.center V + n * (C / d.R)
  standalone : Saturation Q J C d F V o
  height (i : Fin n) (e : E) : WidthLE (o i e) (Real.log d.R ^ C)
  bank : ∃ S : SeedBank K n E, S.ValidAt Q.q s.m C (Z s.m S.M) V o

/-- Raw seed after the filtered pulse. -/
abbrev IsRawSeed (Q : DigitPrime K) :=
  IsSeedAt (sa := sa) SeedBank.rawZ Q

/-- Seed for upgrading. -/
abbrev IsSeed (Q : DigitPrime K) :=
  IsSeedAt (sa := sa) SeedBank.splitZ Q

/-- Ability to produce seeds (either stage). Precision constants and label counts
quantified as at `HasDigitCircuits`, here asking only for high positions. -/
def CanSeedAt (Z : ℕ → ℝ → ℝ) (Q : DigitPrime K) (sa : ScaleParams)
    (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ d : Digit s, ¬ d.low →
      ∀ F : Profile, ApertureProfile F →
        ∀ᶠ n in Filter.atTop,
          ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
            (V : View Plane E) (o : Sig n E (𝓞 K)),
            IsSeedAt Z Q H J C d F V o

/-- Production of raw seeds after the filtered pulse. -/
abbrev CanRawSeed (Q : DigitPrime K) :=
  CanSeedAt SeedBank.rawZ Q

/-- Production of seeds for upgrading. -/
abbrev CanSeed (Q : DigitPrime K) :=
  CanSeedAt SeedBank.splitZ Q

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
