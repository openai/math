module

public import OAI.NumberTheory.ABC.Rational.ResidualCondition
public import OAI.NumberTheory.ABC.Certificate

/-!
# From residuals to polynomial certificates

Interface for the arguments ending Section 4. Assume for each of the
three entries the existence of a representative for a common Witt
jet with prescribed factors, and residual degree/energy bounds. We
separate the ordinary Taylor coordinates, obtaining agreement on
product jets. Coefficient pairing then gives a polynomial certificate
for the integral probes upon reduction, as required in the finite
obstruction.

The bound on the degree of the certificate is relaxed here
to a factor `s^2` instead of `s+4`. The variable count can be as
large as `T`. Everything is over the prime field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

open OAI.NumberTheory.ABC.Witt

def SplitLemma : Prop :=
  ∀ {p s : ℕ} [Fact p.Prime] [NeZero s] {σ ι : Type}
    [Fintype σ] [DecidableEq σ] {E : ℕ}
    {F : Form σ E} {ε ρ : ℝ} {T : ℕ} {z : ι → σ → ℤ} {iStar : ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ * T⌋₊
    let D := T * (p : ℝ) ^ (s - 1)
    HasCert
      (fun i j => (z i j : W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s : ℝ)^2 * D) (ρ * D)

end OAI.NumberTheory.ABC.Rational
