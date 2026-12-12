module

public import OAI.NumberTheory.ABC.Effective.Controlled
public import OAI.NumberTheory.ABC.Certificate

/-!
# One-target criterion (paper §2)

An exceptional triple gives a saving at one label. Each auxiliary prime
indexes a cheaper congruent replacement. The criterion rules out these
data when polynomial certificates exist at every label for arbitrarily
large characteristics. This form works over ℚ and allows general number
fields without a separate unramifiedness or rank hypothesis.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective

open ABC NumberField Filter
open Real (exp)

/-- Candidate data for the one-target obstruction.
See also `Controlled` and `ABC.LooseProbeData`. -/
structure Example (P : Params) (K : Type) [Field K] [NumberField K]
    extends LooseProbeData K P.σ P.Label where
  controlled : Controlled P toLooseProbeData
  /-- Integer-vector coordinates. -/
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  axis_bound : Fintype.card Axis ≤ P.Q
  z : P.Label → Axis → ℤ
  z_none (x) : |(z none x : ℝ)| ≤ exp (2 * P.H / P.k)
  z_some (ℓ x) : |(z (some ℓ) x : ℝ)| ≤ exp (P.X ^ 5)
  z_congr (ℓ : P.primes) (x : Axis) : (ℓ.val : ℤ) ^ P.s ∣ z none x - z (some ℓ) x
  cert : ∃ᶠ p : ℕ in atTop,
    ∃ (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
    ∀ target, HasCert (fun i x => (z i x : Witt.W p P.s (ZMod p)))
      (fun i l => (probe i l).map red) first target
      (P.σ.Cstar * P.T * (p : ℝ) ^ (P.s - 1))
      (P.σ.rho * P.T * (p : ℝ) ^ (P.s - 1))

attribute [instance] Example.axisFin Example.axisDec Example.axisNe

/-- **One-target criterion:** simultaneous data are impossible. -/
def Criterion : Prop :=
  ∀ (P : Params) (K : Type) [Field K] [NumberField K] (_ : Example P K), False

end OAI.NumberTheory.ABC.Effective
