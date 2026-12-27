module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.TwistDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
public import Mathlib.RepresentationTheory.Character
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Impl.Impl

/-!
# Projected Artin twist API
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct RepNotation

namespace BSD.Common.AV

variable {K : Type} [Field K] [NumberField K] [Places K]
variable (A : AV K) {e : ℂ ⊗[ℤ] End A.toGS}
variable {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]

section

variable {τ : Representation ℂ (GalAbs K) T}

theorem twistEuler_good (he : IsIdempotentElem e) (hτ : IsOpen (τ.ker : Set (GalAbs K))) :
    (A.twistEuler e τ).Good (-1/2) := by
  exact Impl.twistEuler_good A he hτ

/-- Works for every prime (different from residue characteristic) and coefficient
embedding. -/
theorem twistEuler_eq_frobPoly (he : IsIdempotentElem e) (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) :
    A.twistEuler e τ v =
      frobPoly (V := LinearMap.range (A.dual.actVpC ℓ (A.dualCoeff e)) ⊗[ℂ] T)
        true ((A.dual.projρVC ℓ (A.dualCoeff e)).tprod τ) v := by
  exact Impl.twistEuler_eq_frobPoly A he hτ v ℓ h

theorem twistEuler_one_eq_frobPoly (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (h : ℓ ≠ v.p) :
    A.twistEuler 1 τ v = frobPoly true ((A.dual.ρVC ℓ).tprod τ) v := by
  exact Impl.twistEuler_one_eq_frobPoly A hτ v ℓ h

theorem twistEuler_one_trivial :
    A.twistEuler 1 (Representation.trivial ℂ _ ℂ) = A.euler := by
  exact Impl.twistEuler_one_trivial A

theorem twistEuler_algebraic (he : IsIdempotentElem e) (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (v : FPlace K) (i : ℕ) :
    IsAlgebraic ℚ ((A.twistEuler e τ v).coeff i) := by
  exact Impl.twistEuler_algebraic A he hτ v i

variable (e) in
theorem twistEuler_equiv {T' : Type*} [AddCommGroup T'] [Module ℂ T'] [FiniteDimensional ℂ T']
    {τ' : Representation ℂ (GalAbs K) T'} (h : τ ≃ᵣ τ') :
    A.twistEuler e τ = A.twistEuler e τ' := by
  exact Impl.twistEuler_equiv A e h

variable (τ) in
theorem twistEuler_conj {e' : ℂ ⊗[ℤ] End A.toGS}
    (u : (ℂ ⊗[ℤ] End A.toGS)ˣ) (h : ↑u * e = e' * ↑u) :
    A.twistEuler e τ = A.twistEuler e' τ := by
  exact Impl.twistEuler_conj A τ u h

theorem exists_proj_twistEuler (he : IsIdempotentElem e) (hτ : IsOpen (τ.ker : Set (GalAbs K))) :
    ∃ (Y : AV ℚ) (b : ℂ ⊗[ℤ] End Y.toGS), IsIdempotentElem b ∧
      ∀ z : ℂ, 1/2 < z.re → (A.twistEuler e τ).L z = (Y.projEuler b).L z := by
  exact Impl.exists_proj_twistEuler A he hτ

end

theorem twistEuler_one_isReal {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ (GalAbs K) V} (hτ : IsOpen (τ.ker : Set (GalAbs K)))
    (h : ∀ g, starRingEnd ℂ (τ.character g) = τ.character g) :
    (A.twistEuler 1 τ).IsReal := by
  exact Impl.twistEuler_one_isReal A hτ h

section

variable {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
variable (τ : Representation ℂ Gal(F/K) T)

omit [Places K] [FiniteDimensional ℂ T] in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.openKer_pull_quotient (i : F →ₐ[K] AlgebraicClosure K) :
    IsOpen ((τ.pull (GalAbs.quotient i).toMonoidHom).ker : Set (GalAbs K)) := by
  exact Impl.openKer_pull_quotient τ i

-- uniform number field assumptions
variable (e) in
theorem twistEuler_pull_indep
    {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (τ : Representation ℂ Gal(F/K) T) (i j : F →ₐ[K] AlgebraicClosure K) :
    A.twistEuler e (τ.pull (GalAbs.quotient i).toMonoidHom) =
      A.twistEuler e (τ.pull (GalAbs.quotient j).toMonoidHom) := by
  exact Impl.twistEuler_pull_indep A e τ i j

theorem exists_proj_twistEuler_multiplicity (he : IsIdempotentElem e)
    (i : F →ₐ[K] AlgebraicClosure K) :
    ∃ (Y : AV ℚ) (b : ℂ ⊗[ℤ] End Y.toGS), IsIdempotentElem b ∧
      (∀ z : ℂ, 1/2 < z.re →
        (A.twistEuler e (τ.pull (GalAbs.quotient i).toMonoidHom)).L z = (Y.projEuler b).L z) ∧
      A.twistMultiplicity e τ = Y.projRank b := by
  exact Impl.exists_proj_twistEuler_multiplicity A τ he i

end

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
