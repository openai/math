module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Compound matrices: matrices of exterior powers
-/

@[expose] public section

open Module Set Set.powersetCard

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]
  {ι κ l : Type*} [LinearOrder ι] [LinearOrder κ] [LinearOrder l]
  (n : ℕ)

namespace OAI.NumberTheory.Langlands.Matrix
open _root_.Matrix
open Langlands

/-- Compound matrix, i.e., matrix of minors. Rows and columns of each minor
are taken in increasing order. -/
def compound (A : Matrix ι κ R) :
    Matrix (powersetCard ι n) (powersetCard κ n) R :=
  .of fun i j ↦ (A.submatrix (ofFinEmbEquiv.symm i) (ofFinEmbEquiv.symm j)).det

lemma compound_apply (A : Matrix ι κ R) (i : powersetCard ι n) (j : powersetCard κ n) :
    A.compound n i j = (A.submatrix (ofFinEmbEquiv.symm i) (ofFinEmbEquiv.symm j)).det :=
  rfl

lemma compound_map {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (A : Matrix ι κ R) (σ : F) :
    (A.map σ).compound n = (A.compound n).map σ := by
  ext i j
  exact ((σ : R →+* S).map_det _).symm

lemma compound_transpose (A : Matrix ι κ R) :
    (Aᵀ).compound n = (A.compound n)ᵀ := by
  ext i j
  exact det_transpose (A.submatrix (ofFinEmbEquiv.symm j) (ofFinEmbEquiv.symm i))

end OAI.NumberTheory.Langlands.Matrix

open OAI.NumberTheory.Langlands

variable [Fintype ι] [Fintype κ] [Fintype l]

open exteriorPower in
lemma OAI.NumberTheory.Langlands.LinearMap.toMatrix_exteriorPower_map
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (b : Basis ι R M) (c : Basis κ R N) (f : M →ₗ[R] N) :
    LinearMap.toMatrix (b.exteriorPower n) (c.exteriorPower n) (exteriorPower.map n f) =
      (LinearMap.toMatrix b c f).compound n := by
  ext s t
  rw [LinearMap.toMatrix_apply, basis_repr_apply, basis_apply, map_apply_ιMulti_family,
    ιMulti_family, ιMultiDual_apply_ιMulti, Matrix.compound_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  exact (LinearMap.toMatrix_apply b c f _ _).symm

namespace OAI.NumberTheory.Langlands.Matrix
open _root_.Matrix

lemma compound_one : (1 : Matrix ι ι R).compound n = 1 := by
  rw [← LinearMap.toMatrix_id (Pi.basisFun R ι), ← LinearMap.toMatrix_exteriorPower_map,
    exteriorPower.map_id, LinearMap.toMatrix_id]

/-- Cauchy-Binet. -/
lemma compound_mul (A : Matrix ι κ R) (B : Matrix κ l R) :
    (A * B).compound n = A.compound n * B.compound n := by
  obtain ⟨a, rfl⟩ :=
    (LinearMap.toMatrix (Pi.basisFun R κ) (Pi.basisFun R ι)).surjective A
  obtain ⟨b, rfl⟩ :=
    (LinearMap.toMatrix (Pi.basisFun R l) (Pi.basisFun R κ)).surjective B
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_exteriorPower_map,
    ← LinearMap.toMatrix_exteriorPower_map, ← LinearMap.toMatrix_exteriorPower_map,
    ← LinearMap.toMatrix_comp, exteriorPower.map_comp]

end OAI.NumberTheory.Langlands.Matrix
