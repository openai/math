module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters
public import OAI.NumberTheory.ABC.Certificate

/-!
# The obstruction for one target

This variant of the arithmetic obstruction in the manuscript uses the cost bounds
for the abc inequality. It uses `⌈exp (1000 X)⌉` labels with one helper per
simulation prime. At a fixed height `H`, probes of polynomially bounded size
must exist for arbitrarily large `T`. This avoids tracking a cutoff on `T`
in the interval `[H, 2 H]`.

The argument uses two probes at every label. At helpers, it compares their
differences. At the target, it bounds the first probe at infinity and the second
at all finite primes. No disjointness or rank condition is required. Certificates
include agreement of jets at the target, with no restriction on the certificate
primes modulo four.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter
open Real (exp log)

/-- Small integer vectors at the target and helpers.
`Q` and the divisibility condition are for polarization. -/
structure Inputs (P : ProbeParameters) where
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ P.σ.n
  z : Fin P.σ.N → Axis → ℤ
  small : ∀ x, |(z P.star x : ℝ)| ≤ exp (2 * P.H / P.K)
  tiny : ∀ i, i ≠ P.star → ∀ x, |(z i x : ℝ)| ≤ exp (exp (-390 * P.X) * P.H)
  sim : ∀ i, i ≠ P.star → ∀ x, (P.prime i : ℤ) ^ P.s ∣ z i x - z P.star x

attribute [instance] Inputs.axisFin Inputs.axisDec Inputs.axisNe

/-- Two probes per label, with height control, gain at the target,
and simulation. First probe indexed by `false`, second by `true`. -/
structure Probes (P : ProbeParameters) (T : ℕ) where
  Row : Type
  Col : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  aspect : log (Fintype.card Row) ≤ P.σ.n + log (Fintype.card Col)
  probe : Fin P.σ.N → Bool → Matrix Row Col ℤ
  small : ∀ a r c, |(probe P.star a r c : ℝ)| ≤ exp (3 * T * P.H)
  tiny : ∀ i, i ≠ P.star → ∀ a r c,
    |(probe i a r c : ℝ)| ≤ exp (exp (-160 * P.X) * T * P.H)
  gain : ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
    (∀ r c, |(probe P.star false r c : ℝ)| ≤ exp e) ∧
    (∀ r c, d ∣ probe P.star true r c) ∧
    e + P.σ.zeta * T * P.H ≤ log |(d : ℝ)|
  sim : ∀ i, i ≠ P.star → ∀ r c, (P.prime i : ℤ) ^ P.prec T ∣
    (probe i false r c - probe i true r c) -
      (probe P.star false r c - probe P.star true r c)

attribute [instance] Probes.rowFin Probes.colFin
  Probes.rowDec Probes.colDec Probes.rowNe Probes.colNe

/-- The probes admit a polynomial certificate for the distinguished target. -/
def Inputs.Certified {P : ProbeParameters} (w : Inputs P) {T : ℕ} (d : Probes P T)
    (p : ℕ) [Fact p.Prime] : Prop :=
  OAI.NumberTheory.ABC.HasCert
    (fun i x => (w.z i x : OAI.NumberTheory.ABC.Witt.W p P.s (ZMod p)))
    (fun i a => (d.probe i a).map Int.cast)
    false P.star
    (P.σ.Cstar * T * (p : ℝ) ^ (P.s - 1))
    (P.σ.rho * T * (p : ℝ) ^ (P.s - 1))

/-- Probes exist for arbitrarily large `T` with polynomial size control,
and certificates for arbitrarily large primes `p`. -/
def Inputs.GivesProbes {P : ProbeParameters} (w : Inputs P) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : Probes P T,
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ _ : Fact p.Prime, w.Certified d p

/-- One-target obstruction. -/
def ProbeObstruction : Prop :=
  ∀ (P : ProbeParameters) (w : Inputs P), ¬ w.GivesProbes

end OAI.NumberTheory.EffectiveVojta.Obstruction
