module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Model

/-!
# Torsion subgroup trace bound
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter AlgebraicGeometry

namespace BSD.Common.GS

open scoped LocalNorm LocalIntAlgebra

/-- For an abelian scheme, consider its fiber at a rational point extending
to the p-adic integers. For `p` sufficiently large (depending only on that rational point
and scheme), every Galois-stable subgroup `L` of the fiber's geometric p-torsion satisfies
a square-root divisibility at p: averaging (unnormalized sum) a regular function over
`L` makes it divisible by the square root of its cardinality. -/
theorem norm_sq_trace_le {R : Type} [CommRing R] (M : GS R)
    [M.IsSmooth] [M.GeomConnected] [IsProper M.scheme.hom] (i : R →+* ℚ) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ψ₀ : R →+* LocalInt ℚ_[p],
    let K := AlgebraicClosure ℚ_[p]
    let O := LocalInt K
    let ψ := (algebraMap _ O).comp ψ₀
    let T := (M.bc ψ).tors p.val
    let κ := algebraMap O K
    T.space.FiniteFree ∧
      ∀ (y : AlgebraicClosure ℚ →ₐ[ℚ] K)
        (e : y.toRingHom.comp ((algebraMap _ _).comp i) = κ.comp ψ)
        (L : AddSubgroup ((M.bc i).pts (AlgebraicClosure ℚ))) [Fintype L],
      (∀ (σ : Gal(AlgebraicClosure ℚ/ℚ)) z, z ∈ L → σ • z ∈ L) →
      ∀ x : L → T.pt κ, (∀ z, (x z).val = M.map _ e z.val) →
      ∀ f : T.space.Func, ‖∑ z, T.space.eval (x z) f‖ ^ 2 ≤ ‖(Fintype.card L : K)‖ := by
  exact Faltings.norm_sq_trace_le M i

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
