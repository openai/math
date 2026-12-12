module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Frob
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band

/-!
# Qualitative Chebotarev input for activation

Activation (the manuscript's `r:boost` and choice of auxiliary split prime)
uses a consequence of the qualitative Chebotarev asymptotic for the fixed
Galois extension. In the `band` statement only the lower bound is needed.
No uniformity in the band (hence none in e.g. digit count).

See `ChebotarevProof` for the derivation from `FrobAnalytic`.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter
open scoped Topology

structure Chebotarev (K : Type*) [Field K] [NumberField K] : Prop where
  band (g : Gal(K/ℚ)) (B : Band) {c : ℝ} :
    c < B.logLength / Module.finrank ℚ K →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s (primeWeight g)
  auxPrime :
    ∀ᶠ m : ℝ in atTop, ∃ p : Nat.Primes,
      m ^ 2 ≤ Real.log p.val ∧ Real.log p.val ≤ 2 * m ^ 2 ∧ Splits K p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
