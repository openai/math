module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# The normalized eigensystem (weight two)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute

open CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm

/--
Normalized weight-two cuspidal eigenform at Γ₁(N), Fourier coefficients
`a`, Dirichlet character `η`. The diamond law uses the bottom-right entry.
Hecke eigenform condition via the usual coefficient formula at *all* primes
(η is zero on nonunits). Theorems use this with N nonzero; no newness
condition required here.
-/
def Eigen (a : ℕ → ℂ) {N : ℕ} (η : DirichletCharacter ℂ N) : Prop :=
  ∃ f : CuspForm (Gamma1 N) 2,
    (∀ z : ℍ, HasSum (fun n => a n * Function.Periodic.qParam 1 z ^ n) (f z)) ∧
    (∀ γ ∈ Gamma0 N,
      (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = η (γ 1 1) • (f : ℍ → ℂ)) ∧
    a 1 = 1 ∧
    ∀ p : ℕ, p.Prime → ∀ n : ℕ, a p * a n = a (p * n) +
      if p ∣ n then p * η p * a (n / p) else 0

/-- Coefficient field. -/
def E (a : ℕ → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range a)

def toE (a : ℕ → ℂ) (n : ℕ) : E a :=
  ⟨a n, IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩⟩

def etaMem (a : ℕ → ℂ) {N : ℕ} (η : DirichletCharacter ℂ N) : Prop :=
  ∀ d : ZMod N, η d ∈ E a

def toEta {a : ℕ → ℂ} {N : ℕ} {η : DirichletCharacter ℂ N}
    (h : etaMem a η) (d : ZMod N) : E a := ⟨η d, h d⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Flute
