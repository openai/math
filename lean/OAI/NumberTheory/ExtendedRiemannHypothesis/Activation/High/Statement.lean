module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Eligible
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Parameters
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess

/-!
# High sensor theorem: statement
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real NumberField Primes OAI.NumberTheory.Transcendence.Tensor

/-- Given an initial sensor family `S` satisfying an archimedean budget bound
and supplying the required certificates for signals `z` at the core band,
extend it cheaply to cover those signals at the auxiliary prime.

For all sufficiently large scales with prime excess; uniform in labels, lane
count, signals satisfying the width bound, and choice of auxiliary prime
(really any integer > 1 and not too large). -/
def Law : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (_ : Chebotarev K)
    (q : ℕ) (P : ScaleParams) (C : ℝ),
  ∃ D > 0, ∀ᶠ s in Scale.large q P,
    ∀ h : Gal(K/ℚ), s.Excess h →
    ∀ ell : ℕ, 1 < ell → log ell ≤ 2 * (s.m : ℝ) ^ 2 →
    ∀ {A : Type} [Field A] [IsAlgClosed A] (H : ColdPrice A) (i : K →+* A), H.ProductFormulaAt i →
    ∀ {L : Type} [Finite L] [Nonempty L] {n : ℕ} [NeZero n]
      (V : View Plane L) (z : Fin n → L → 𝓞 K) (S : Sensors (𝓞 K) L),
      0 ≤ height s (Module.finrank ℚ K) C →
      (∀ j l, WidthLE (z j l) (height s (Module.finrank ℚ K) C)) →
      S.Charged V (H.global i) (n * budget s) →
      (∀ j, Eligible s h⁻¹ V S (z j)) →
      ∃ T : Sensors (𝓞 K) L,
        (∀ ⦃w t⦄, S.Has w t → T.Has w t) ∧
        (∀ j, T.CoversSmall (z j) ell (1 / 100) D) ∧
        T.bar V (H.global i) ≤ S.bar V (H.global i) + 3 * n

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
