module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import OAI.LinearAlgebra.Langlands.Vector
import OAI.NumberTheory.Langlands.LocalFieldIntegers
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Norm bounds on the minimal polynomial

A nonexpanding endomorphism has minimal polynomial with integral coefficients.
-/

open Polynomial Module

namespace OAI.ArithmeticGeometry.Langlands

open LinearAlgebra.Langlands NumberTheory.Langlands

variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [Fintype ι]

private theorem lift_minpoly (f : End K (ι → K)) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ∃ p : (integers K)[X], p.Monic ∧ p.map (algebraMap (integers K) K) = minpoly K f := by
  classical
  let b := Pi.basisFun K ι
  let M : Matrix ι ι (integers K) := Matrix.of fun i j ↦
    ⟨f (b j) i, (norm_le_pi_norm ..).trans ((hf _).trans_eq (norm_basisFun j))⟩
  have hM : M.map (algebraMap (integers K) K) = LinearMap.toMatrix b b f := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    rfl
  have hm := minpoly.monic (LinearMap.isIntegral f)
  have hl : minpoly K f ∈ lifts (algebraMap (integers K) K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    apply IsIntegrallyClosed.isIntegral_iff.mp
    refine isIntegral_coeff_of_dvd M.charpoly _ M.charpoly_monic hm ?_ i
    rw [← M.charpoly_map, hM, LinearMap.charpoly_toMatrix]
    exact LinearMap.minpoly_dvd_charpoly _
  rw [mem_lifts] at hl
  obtain ⟨p, hp⟩ := hl
  exact ⟨p, monic_of_injective (IsFractionRing.injective _ _) (hp.symm ▸ hm), hp⟩

public theorem norm_coeff_minpoly_le_one (f : End K (ι → K))
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (i : ℕ) :
    ‖(minpoly K f).coeff i‖ ≤ 1 := by
  obtain ⟨p, -, hp⟩ := lift_minpoly f hf
  rw [← hp, coeff_map]
  exact (p.coeff i).property

public theorem norm_coeff_rem_minpoly_le_one (f : End K (ι → K))
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) (k i : ℕ) :
    ‖(X ^ k %ₘ minpoly K f).coeff i‖ ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := lift_minpoly f hf
  have h : X ^ k %ₘ minpoly K f =
      (X ^ k %ₘ p).map (algebraMap (integers K) K) := by
    rw [map_modByMonic _ hm, Polynomial.map_pow, map_X, hp]
  rw [h, coeff_map]
  exact ((X ^ k %ₘ p).coeff i).property

end OAI.ArithmeticGeometry.Langlands
