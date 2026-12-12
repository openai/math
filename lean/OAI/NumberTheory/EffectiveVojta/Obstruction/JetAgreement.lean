module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.ABC.Witt.Defs

/-!
# Agreement of jets with a gain in degree

Under the contradiction hypothesis, gluing yields an integer vector `z₀` of
bounded height. For every prime outside a controlled set, some allowed vector
of much smaller height is congruent to `z₀` modulo a prescribed prime power.

The first Witt polynomial `F` has small degree and is nonzero at `z₀`.
The second polynomial `U`, multiplied by a power of the prescribed base
multiplier `m₀`, agrees with `F` to high order at every selected vector.
The absolute value of the multiplier at `z₀` is too large relative to the
degree of `F`. The theorem `no_jet_agreement` rules out these data.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- Degree and energy per unit `P`. The low-degree first representative can be much larger
in degree than in energy; it is important that its energy bound *does not involve* `K`. -/
def HasAgreement {σ : Type} {s p : ℕ} [NeZero s] [Fact p.Prime]
    (C d K : ℝ) (m₀ : MvPolynomial σ ℤ) (z₀ : σ → ℤ) (Z : Finset (σ → ℤ))
    (F U : WP σ s (ZMod p)) : Prop :=
  let P := p ^ (s - 1)
  let base : WP σ s (ZMod p) := aeval (fun i ↦ X (i, 0)) m₀
  Deg (wt p) ((d - 1 / C) * K * P) F ∧
    Deg (energy p) (C * P) F ∧
    Deg (wt p) (C * K * P) U ∧
    Deg (energy p) (C * P) U ∧
    waeval (fun i ↦ (z₀ i : W p s (ZMod p))) F ≠ 0 ∧
    (∀ z ∈ Z, Jet (fun i ↦ (z i : W p s (ZMod p))) ((P : ℝ) / 2) F (base ^ P * U))

/-- Putative glued data at a *single* point of high height `H`. -/
structure JetAgreement where
  C : ℝ
  d : ℝ
  K : ℝ
  H : ℝ
  hC : 10 ^ 10 ≤ C
  hd : 1 / C ≤ d
  hd' : d ≤ C
  hK : exp^[20] C ≤ K
  hH : exp^[30] K ≤ H
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ C
  σ : Type
  [fin : Fintype σ]
  [ne : Nonempty σ]
  card : (Fintype.card σ : ℝ) ≤ exp^[2] K
  label : (σ → ℤ) → Prop
  z₀ : σ → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ 2 * exp (H / K)
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (C * H)
  lift : ∀ (ℓ : ℕ), ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧
      (∀ i, (ℓ : ℤ) ^ s ∣ z i - z₀ i) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (exp^[2] K * (log ℓ + H / exp^[30] K))
  m₀ : MvPolynomial σ ℤ
  degree : (m₀.totalDegree : ℝ) ≤ C * K
  norm : ‖m₀‖ ≤ exp (exp^[2] K)
  nonvanishing : eval z₀ m₀ ≠ 0
  value : log |(eval z₀ m₀ : ℝ)| = d * H
  agree : ∀ (Z : Finset (σ → ℤ)), (∀ z ∈ Z, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (F U : WP σ s (ZMod p)),
      HasAgreement C d K m₀ z₀ Z F U

attribute [instance] JetAgreement.fin JetAgreement.ne JetAgreement.nz

/-- One-target obstruction, phrased directly against gluing input. -/
def NoJetAgreement : Prop := JetAgreement → False

end OAI.NumberTheory.EffectiveVojta.Obstruction
