module

public import OAI.NumberTheory.Langlands.AG.NormalAPI
import OAI.NumberTheory.Langlands.AG.FinNorm.FiniteBuild
import OAI.AlgebraicGeometry.Langlands.Japanese
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # Finite normalization: reduction via Noether normalization -/

namespace OAI.NumberTheory.Langlands.AG.FinNorm

open AlgebraicGeometry.Langlands

open Polynomial

private lemma fin (K A : Type) [Field K] [PerfectField K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (p : ℕ) [ExpChar K p] [ExpChar A p] :
    (frobenius A p).Finite := by
  have i : (frobenius A p).IsIntegral := by
    intro x
    refine ⟨_, monic_X_pow_sub_C x (expChar_pos K p).ne', ?_⟩
    simp [frobenius_def]
  have t := RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K A)
  have e : (frobenius A p).comp (algebraMap K A) =
      (algebraMap K A).comp (frobenius K p) := by ext x; exact (map_pow _ x p).symm
  have t' : (frobenius K p).FiniteType :=
    .of_surjective _ (frobeniusEquiv K p).surjective
  exact i.to_finite ((e.symm ▸ (t.comp t') :
    ((frobenius A p).comp (algebraMap K A)).FiniteType).of_comp_finiteType)

public theorem done (k : Type) [CommRing k] : FiniteNormalizationAPI k := by
  apply of_japanese
  intro K _ _ R _ _ _ _
  obtain ⟨n, f, hf, h⟩ := exists_finite_inj_algHom_of_fg K R
  let A := MvPolynomial (Fin n) K
  let := f.toRingHom.toAlgebra
  have : Module.Finite A R := h
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective ..).mpr hf
  let p := ringExpChar K
  have : ExpChar A p := expChar_of_injective_ringHom (algebraMap K A).injective p
  exact Japanese.finite_of_finite A R _ p (fin K A p)

end OAI.NumberTheory.Langlands.AG.FinNorm
