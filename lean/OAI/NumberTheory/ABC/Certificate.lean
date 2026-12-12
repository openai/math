module

public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Polynomial certificate for probe matrices

Section 2, Finite obstruction, hypothesis (iii). This definition
captures the certificate condition for a particular prime, reduction and
target. The jet congruence here expresses equality between products for
different alternatives (equivalently, vanishing for probe differences).
-/

@[expose] public section

namespace OAI.NumberTheory.ABC

open OAI.NumberTheory.ABC.Witt MvPolynomial

/-- The probes admit a polynomial certificate for the given target.
Both degree and radius are in units of slot weight, and the
jet bound (radius) is inclusive. -/
def HasCert {σ I Alt Row Col K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z : I → σ → W p s K)
    (probe : I → Alt → Matrix Row Col K)
    (first : Alt) (target : I) (degree radius : ℝ) : Prop :=
  ∃ G : Matrix Col Row (WP σ s K),
    (∀ c r, Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c', Jet (z i) radius
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c', Jet (z target) radius
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      ((1 : Matrix Col Col (WP σ s K)) c c'))

end OAI.NumberTheory.ABC
