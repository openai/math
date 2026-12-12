module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.Eligible
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain

/-! # Low sensors: interface -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Primes NumberField
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-- Eventual existence of low sensors with:

* low total installation cost;
* bounded archimedean expenses;
* coverage for extracting the low residues;
* tag-m certificates on conjugate outputs under the eligibility conditions.
-/
def Law : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K) (sa : ScaleParams) (C : ℕ),
    ∀ᶠ s in Scale.large Q.q sa,
    ∀ {A : Type} [Field A] (P : Pricing (𝓞 K) A)
      {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      ∃ S : Sensors (𝓞 K) E,
        S.bar V P ≤ P.price.center V + charge lows + n ∧
        S.Charged V P (n * ((s.m : ℝ) ^ 2 * (s.b : ℝ) ^ 60)) ∧
        (∀ i, S.Covers (lows i).x Q.q (lows i).v) ∧
        (∀ (h : Gal(K/ℚ)) (j : Fin n), High.Eligible s h⁻¹ V S (h • y j))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
