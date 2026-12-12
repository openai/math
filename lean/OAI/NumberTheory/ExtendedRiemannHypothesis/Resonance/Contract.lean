module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.DigitCircuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Defs

/-!
# Statement of the pulse theorem

Variant of Theorem t:pulse. See `FullDigit` and `IsSeed` (also
`SeedBank`) for conventions. The low and high uniformities are
stated separately; this makes no important difference.

Notes on the interface:

* Uses the regular scales (`Primes.Scale`) of this development,
  e.g. `m = b ^ J` and the frequency buffer fixed at `1 / m ^ 100`.
* Lane count: we produce the circuits at **all** sufficiently large
  `n` (after fixing the scale, digit and profile). This facilitates
  taking a common (positive) lane count for finitely many circuits.
* Low-digit result targets exactly `FullDigit`; in particular
  uses availability in the convex-deterministic closure,
  a weighted angular budget, and closed bands.
* The high seeds incorporate a preliminary splitting of first factors,
  to make the downstream interface simpler. They also dispense with
  some auxiliary size requirements and use virtual packet localization.
  But the crucial height bound on `o` is still polylog in `R`.
-/

@[expose] public section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

/-- Low half of `HasDigitCircuits`. -/
def CanLowDigit {K : Type} [Field K] [NumberField K] (Q : DigitPrime K)
    (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)) : Prop :=
  ∃ C : ℕ, ∀ᶠ s in Scale.large Q.q sa,
    ∀ (d : Digit s) (F : Profile), d.low → ApertureProfile F →
      ∀ᶠ n in Filter.atTop,
        ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
          (ι : Type) (_ : Fintype ι)
          (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
          FullDigit Q H J C d F V lows o z

/-- Supply low full digits and high seeds. -/
def PulseTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K), 10^6 ≤ Q.q →
    ∀ (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
      CanLowDigit Q sa H J ∧ CanSeed Q sa H J

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
