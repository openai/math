module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Spectral
import Mathlib.RingTheory.Flat.Basic
import OAI.NumberTheory.Transcendence.Shared.SpecCycle

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Spectral

open Module Polynomial

variable {K V W L : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]
variable [AddCommGroup W] [Module K W] [Module.Finite K W]
variable [Field L] [IsAlgClosed L]

public lemma dual (f : End K V) : f.dualMap.charpoly = f.charpoly := by
  let b := finBasis K V
  rw [← LinearMap.charpoly_toMatrix _ b.dualBasis, LinearMap.dualMap_def,
    LinearMap.toMatrix_transpose, Matrix.charpoly_transpose, LinearMap.charpoly_toMatrix]

open OAI.NumberTheory.Transcendence SpecCycle


public lemma roots_le [CharZero L] (σ : K →+* L)
    {f : End K V} {g : End K W} {u : V →ₗ[K] W} (hu : Function.Injective u)
    (e : ∀ x, u (f x) = g (u x)) :
    (f.charpoly.map σ).roots ≤ (g.charpoly.map σ).roots := by
  classical
  let := σ.toAlgebra
  have h : specCycle (f.baseChange L) ≤ specCycle (g.baseChange L) :=
    specCycle_le_of_injective (i := u.baseChange L)
      (Flat.lTensor_preserves_injective_linearMap (M := L) u hu)
      (by rw [← LinearMap.baseChange_comp,← LinearMap.baseChange_comp]
          exact congrArg _ (LinearMap.ext e))
  change (f.charpoly.map (algebraMap K L)).roots ≤ (g.charpoly.map (algebraMap K L)).roots
  simpa only [le_coeff, coeff_specCycle, LinearMap.charpoly_baseChange, Int.ofNat_le,
    Multiset.le_iff_count, count_roots] using h

public lemma det_one_sub (σ : K →+* L) (f : End K V) (n : ℕ) :
    σ (LinearMap.det (1 - f ^ n)) =
      ((f.charpoly.map σ).roots.map fun z => 1 - z^n).prod := by
  have h := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic
    ((f ^ n).charpoly_monic.map σ) 1
  rwa [roots_map_pow, Multiset.map_map, eval_one_map, LinearMap.eval_charpoly, map_one] at h

open scoped TensorProduct

omit [IsAlgClosed L] in
public lemma left [Algebra K L] {f : End K V} {z : L}
    (h : (f.charpoly.map (algebraMap K L)).IsRoot z) :
    ∃ u : V →ₗ[K] L, (∃ x, u x ≠ 0) ∧ ∀ x, u (f x) = z * u x := by
  rw [← LinearMap.charpoly_baseChange, ← dual,
    ← End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨v,hv⟩ := h.exists_hasEigenvector
  refine ⟨v.restrictScalars K ∘ₗ TensorProduct.mk K L V 1, ?_,
    fun x => DFunLike.congr_fun hv.apply_eq_smul (1 ⊗ₜ x)⟩
  by_contra! hv0
  exact hv.2 (by ext x; exact hv0 x)

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Spectral
