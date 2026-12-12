module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.ABC.Witt.Defs

/-!
# Input to the single-target gluing construction

A large counterexample gives an integer label `z₀` at height scale `H`, with a
subtuple avoiding small equations and small labels lifting the target. For each
finite set of such labels and arbitrarily large primes, a nonzero polynomial
of low degree in the Witt coordinates of that subtuple satisfies a jet condition.

After multiplication by a base-slot factor, each invariant derivative of low weight
has two representatives on the given jets. One has small degree relative to the size
of a label entry at the target. The other contains the corresponding large factor.

`SingleTargetGluing` reduces `NoSeed` to the impossibility of jet agreement
with positive degree gain and nonzero value at the target.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open Real (exp log)

/-- A seed polynomial, with its jet requirements at a finite set of labels.
Weights `h i` measure normalized logarithmic size at the target. -/
def SeedPolynomial {σ τ : Type} {s p : ℕ} [NeZero s] [Fact p.Prime] (A : ℝ)
    (project : τ → σ) (h : σ → ℝ) (b d : σ) (Z : Finset (σ → ℤ))
    (f : WP τ s (ZMod p)) : Prop :=
  let P := p ^ (s - 1)
  f ≠ 0 ∧ Deg (wt p) (A * P) f ∧
    ∀ α : τ × Fin s →₀ ℕ, Finsupp.weight (wt p) α ≤ (P : ℝ) / 4 →
      ∃ L R : WP σ s (ZMod p),
        Deg (wt p) (A * P) L ∧ Deg (wt p) (A * P) R ∧
        Deg (scaledWt p h) ((h d - 1 / A) * P) L ∧
        ∀ z ∈ Z,
          let a := fun i => (z i : W p s (ZMod p))
          Jet a ((P : ℝ) / 2)
            (X (b, 0) ^ P * rename (Prod.map project id) (invDeriv p α f)) L ∧
          Jet a ((P : ℝ) / 2) L (X (d, 0) ^ P * R)

/-- The bounds on the label data and on lifts are `A` and `κ` respectively.
The parameters `D` and `c` control equation avoidance. -/
structure SeedData (A D κ H c : ℝ) where
  s : ℕ
  [nz : NeZero s]
  hs : 10 ^ 6 ≤ s
  hs' : s ≤ A
  σ : Type
  τ : Type
  [finσ : Fintype σ]
  [finτ : Fintype τ]
  cardσ : Fintype.card σ ≤ A
  cardτ : Fintype.card τ ≤ A
  label : (σ → ℤ) → Prop
  z₀ : σ → ℤ
  good : label z₀
  small : ∀ i, |(z₀ i : ℝ)| ≤ exp (A * H)
  b : σ
  hb : z₀ b ≠ 0
  d : σ
  hd : z₀ d ≠ 0
  project : τ → σ
  avoid : ∀ g : MvPolynomial τ ℤ, g ≠ 0 → g.totalDegree ≤ D →
    (∀ i, |(↑(g.coeff i) : ℝ)| ≤ exp (H / c)) → eval (z₀ ∘ project) g ≠ 0
  e : ℤ
  e_ne : e ≠ 0
  e_le : |(e : ℝ)| ≤ exp (A * H)
  lift : ∀ ℓ : ℕ, ℓ.Prime → ¬ (ℓ : ℤ) ∣ e →
    ∃ z, label z ∧ (∀ i, (ℓ : ℤ) ^ s ∣ z i - z₀ i) ∧
      ∀ i, |(z i : ℝ)| ≤ exp (A * (log ℓ + κ * H))
  jets : ∀ Z : Finset (σ → ℤ), (∀ z ∈ Z, label z) →
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (f : WP τ s (ZMod p)),
      SeedPolynomial A project (fun i => log (z₀ i) / H) b d Z f

attribute [instance] SeedData.nz SeedData.finσ SeedData.finτ

def Seed (A D κ H c : ℝ) : Prop := Nonempty (SeedData A D κ H c)

/-- There can be no seed with sufficiently strong parameters.
Importantly, the required degree in `avoid` does not depend on `c`. -/
def NoSeed : Prop :=
  ∀ A c κ H : ℝ, 10 ^ 10 ≤ A → 1 ≤ c → 0 ≤ κ →
    κ ≤ 1 / exp^[60] (A + c) → exp^[60] (A + c) ≤ H →
    ¬ Seed A (exp^[3] A) κ H c

end OAI.NumberTheory.EffectiveVojta.Jacobian
