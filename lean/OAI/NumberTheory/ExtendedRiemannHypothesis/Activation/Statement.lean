module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess

/-!
# Arithmetic bound: statement
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor NumberField Primes

/-- The arithmetic side of the finite comparison.

As needed for the critical line, following r:bound. For the digit prime,
choose the prices uniformly. As the scale tends to infinity with prime
excess, and with fixed growth parameters (including `C`), the gain per
lane of *any* admissible configuration stays bounded above.

We only target a constant upper bound, not vanishing gain.
See the comparison definitions for minor variations in admissibility
conditions, and `Scale` for the scales and excess used here.
-/
def ArithmeticBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (_ : Chebotarev K)
    (Q : DigitPrime K),
    ∃ (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
    ∀ (sa : ScaleParams) (g : Gal(K/ℚ)) (C : ℕ),
    ∃ B : ℝ, ∀ᶠ s in Scale.large Q.q sa, s.Excess g →
    ∀ {E : Type} [Finite E] [Nonempty E] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
      {V : View Plane E} {lows : ι → Low Q E} {y : Fin n → E → 𝓞 K},
      Admissible Q s C V lows y →
      gain H J V lows y ≤ B

end OAI.NumberTheory.ExtendedRiemannHypothesis
