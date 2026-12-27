module

public import Mathlib

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm

/--
Normalized weight-two cuspidal eigenform at Γ₁(N), Fourier coefficients
`a`, Dirichlet character `χ`. The diamond law uses the bottom-right entry.
Hecke eigenform condition via the usual coefficient formula at *all* primes
(χ is zero on nonunits). Theorems use this with N nonzero; no newness
condition required here.
-/
def IsNormalizedEigenform (a : ℕ → ℂ) {N : ℕ} (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ f : CuspForm (Gamma1 N) 2,
    (∀ z : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 z ^ n) (f z)) ∧
    (∀ γ ∈ Gamma0 N,
      (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = χ (γ 1 1) • (f : ℍ → ℂ)) ∧
    a 1 = 1 ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, a p * a n = a (p * n) +
      if p ∣ n then p * χ p * a (n / p) else 0

/-- All Galois conjugates of a normalized weight-two cuspidal eigenform
have entire L-functions with the same order of vanishing at 1. -/
theorem conjugate_eigenform_ranks {N : ℕ} [NeZero N] (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ N) (ha : IsNormalizedEigenform a χ) :
    ∃ r : ℕ, ∀ σ : ℂ ≃+* ℂ, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, 3 / 2 < s.re → HasSum (fun n : ℕ => σ (a n) / (n : ℂ) ^ s) (L s)) ∧
      analyticOrderAt L 1 = r := by
  sorry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
