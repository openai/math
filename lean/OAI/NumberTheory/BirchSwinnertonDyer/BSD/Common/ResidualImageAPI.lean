module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Consequences


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory Filter Function

section

variable (A : GS ℚ) [A.IsAV]

theorem GS.basis_short (hd : A.dim = 1) (n : ℕ) (p : Nat.Primes) (k : ℕ)
    (hn : n = p.val ^ k) :
    Nonempty (Module.Basis (Fin 2) (ZMod n) (A.Short n)) := by
  exact ResidualImage.basis_short A hd n p k hn

theorem GS.det_ρₙ (hd : A.dim = 1) (n : ℕ) [NeZero n] (p : Nat.Primes) (k : ℕ)
    (hn : n = p.val ^ k) (σ : GalAbs ℚ) :
    LinearEquiv.det (A.ρₙ n σ) = cycMod ℚ n σ := by
  exact ResidualImage.det_ρₙ A hd n p k hn σ

theorem GS.surjective_det_ρₙ (hd : A.dim = 1) (n : ℕ) (p : Nat.Primes) (k : ℕ)
    (hn : n = p.val ^ k) :
    Surjective (fun σ ↦ LinearEquiv.det (A.ρₙ n σ)) := by
  exact ResidualImage.surjective_det_ρₙ A hd n p k hn

/-- Large residual image for a non-CM elliptic curve over ℚ. -/
theorem GS.eventually_surjective_ρₙ (hd : A.dim = 1)
    (h : ∀ f : End (A.bc (algebraMap ℚ (AlgebraicClosure ℚ))), ∃ m : ℤ, f = m • 1) :
    ∀ᶠ p : Nat.Primes in cofinite, Surjective (A.ρₙ p) := by
  exact ResidualImage.eventually_surjective_ρₙ A hd h

end

/-- Scalar and fixed-point-free element estimates, in Zarhin setup;
the uniform constant depends on the starting open normal subgroup.
Here Γ and Γ' are the images on E[p] subject to multiplier-one (more
precisely, trivial residual cyclotomic character), unrestricted and
with restriction by U, respectively. -/
theorem AV.residual_counts (Z : AV ℚ) (U₀ : Subgroup (GalAbs ℚ))
    (ho : IsOpen (U₀ : Set (GalAbs ℚ))) (hn : U₀.Normal) :
    ∃ U : Subgroup (GalAbs ℚ), U ≤ U₀ ∧ IsOpen (U : Set (GalAbs ℚ)) ∧ U.Normal ∧
    ∃ C : ℕ, ∀ᶠ p : Nat.Primes in cofinite,
      let B := (Z.prod Z).prod (Z.prod Z)
      let E := B.prod B.dual
      let Γ := (cycMod ℚ p.val).ker.map (E.ρₙ p)
      let Γ' := (U ⊓ (cycMod ℚ p.val).ker).map (E.ρₙ p)
      let good (g : E.Short p ≃ₗ[ZMod p.val] E.Short p) := ∀ x, g x = x → x = 0
      (∃ s : (ZMod p.val)ˣ, s ≠ 1 ∧ ∃ σ ∈ U, ∀ x, E.ρₙ p σ x = s.val • x) ∧
      p.val * {g : Γ' | ¬ good g.val}.ncard ≤ C * Nat.card Γ' ∧
      Nat.card Γ ≤ (4 * Z.dim).choose (2 * Z.dim) * {g : Γ | good g.val}.ncard := by
  exact ResidualImage.residual_counts Z U₀ ho hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
