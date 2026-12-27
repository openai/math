module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Exponential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Final

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Common.Faltings.Theta

/-- For sufficiently large p, any Galois submodule of A[p] is cut out as an image on
p-torsion by three endomorphisms as complex torus. -/
theorem eventually_exists_map (A : AV ℚ) (i : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ L : AddSubgroup (A.pts (AlgebraicClosure ℚ)),
      (∀ x ∈ L, (p : ℕ) • x = 0) →
      (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x ∈ L, σ • x ∈ L) →
      ∃ f : (Fin 3 → A.LieOver ℂ) →ₗ[ℂ] A.LieOver ℂ,
        (∀ X, (∀ j, A.expOver ℂ (X j) = 0) → A.expOver ℂ (f X) = 0) ∧
        (fun X => A.expOver ℂ (f X)) '' {X | ∀ j, (p : ℕ) • A.expOver ℂ (X j) = 0} =
          A.mapPts i '' (L : Set _) := by
  exact final_claim A i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta
