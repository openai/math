module

public import OAI.NumberTheory.Langlands.Tests
import OAI.NumberTheory.Langlands.AddCharacter.MatFourier

/-!
# Fourier transform API for archimedean tests
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

/-- Properties of Fourier transform on vectors. -/
class VecFourier : Prop where
  coe_vecFT {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] {ι : Type} [Fintype ι]
    {ψ : AddCharacter K} (h : ψ ≠ 1) (f : 𝓢(ι → K, ℂ)) :
      ⇑(vecFT ψ f) = ψ.fourierVec f
  vecFT_vecFT {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] {ι : Type} [Fintype ι]
    {ψ : AddCharacter K} (h : ψ ≠ 1) (f : 𝓢(ι → K, ℂ)) (x : ι → K) :
      vecFT ψ (vecFT ψ f) x = f (-x)
  haar_inv {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K} (h : ψ ≠ 1) :
      ψ⁻¹.haar = ψ.haar

export VecFourier (coe_vecFT vecFT_vecFT)

variable [VecFourier] {ι κ : Type} [Fintype ι] [Fintype κ]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K] {ψ : AddCharacter K}

lemma vecFT_inv (h : ψ ≠ 1) (f : 𝓢(ι → K, ℂ)) (x : ι → K) :
    vecFT ψ⁻¹ f x = vecFT ψ f (-x) := by
  rw [coe_vecFT (inv_ne_one.mpr h), coe_vecFT h]
  simp [AddCharacter.fourierVec, AddCharacter.fourierVecWith, VecFourier.haar_inv h]

lemma vecFT_inv_vecFT (h : ψ ≠ 1) (f : 𝓢(ι → K, ℂ)) : vecFT ψ⁻¹ (vecFT ψ f) = f := by
  ext
  rw [vecFT_inv h, vecFT_vecFT h, neg_neg]

lemma vecFT_vecFT_inv (h : ψ ≠ 1) (f : 𝓢(ι → K, ℂ)) : vecFT ψ (vecFT ψ⁻¹ f) = f := by
  simpa using vecFT_inv_vecFT (inv_ne_one.mpr h) f

section

variable (ι κ K)

/-- Indexing equivalence. -/
@[expose] def matCurry : (ι × κ → K) ≃L[ℝ] Matrix ι κ K :=
  ((LinearEquiv.curry ..).trans (Matrix.ofLinearEquiv ℝ)).toContinuousLinearEquiv

end

/-- Transport matrix tests to vector tests. -/
@[expose] def toVec : 𝓢(Matrix ι κ K, ℂ) →L[ℂ] 𝓢(ι × κ → K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matCurry ..)

/-- Transport vector tests to matrix tests. -/
@[expose] def toMat : 𝓢(ι × κ → K, ℂ) →L[ℂ] 𝓢(Matrix ι κ K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (matCurry ..).symm

private lemma mat_spec (h : ψ ≠ 1) (f : 𝓢(Matrix ι κ K, ℂ)) :
    ⇑(toMat (vecFT ψ (toVec f))) = ψ.fourierMat f := by
  funext x
  erw [ψ.fourierMat_eq_fourierVec, toMat,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, coe_vecFT h]
  rfl

lemma coe_matFT (h : ψ ≠ 1) (f : 𝓢(Matrix ι κ K, ℂ)) :
    ⇑(matFT ψ f) = ψ.fourierMat f :=
  matFT_of_exists ψ ⟨toMat.comp ((vecFT ψ).comp toVec), mat_spec h⟩ f

lemma matFT_eq (h : ψ ≠ 1) (f : 𝓢(Matrix ι κ K, ℂ)) :
    matFT ψ f = toMat (vecFT ψ (toVec f)) :=
  DFunLike.coe_injective ((coe_matFT h f).trans (mat_spec h f).symm)

lemma matFT_matFT (h : ψ ≠ 1) (f : 𝓢(Matrix ι κ K, ℂ)) (x : Matrix ι κ K) :
    matFT ψ (matFT ψ f) x = f (-x) := by
  rw [matFT_eq h, matFT_eq h f]
  exact vecFT_vecFT h (toVec f) ((matCurry ..).symm x)

lemma matFT_inv (h : ψ ≠ 1) (f : 𝓢(Matrix ι κ K, ℂ)) (x : Matrix ι κ K) :
    matFT ψ⁻¹ f x = matFT ψ f (-x) := by
  rw [matFT_eq (inv_ne_one.mpr h), matFT_eq h]
  exact vecFT_inv h (toVec f) ((matCurry ..).symm x)

lemma matFT_inv_matFT (h : ψ ≠ 1) (f : 𝓢(Matrix ι κ K, ℂ)) :
    matFT ψ⁻¹ (matFT ψ f) = f := by
  ext
  rw [matFT_inv h, matFT_matFT h, neg_neg]

lemma matFT_matFT_inv (h : ψ ≠ 1) (f : 𝓢(Matrix ι κ K, ℂ)) :
    matFT ψ (matFT ψ⁻¹ f) = f := by
  simpa using matFT_inv_matFT (inv_ne_one.mpr h) f

end OAI.NumberTheory.Langlands.Arch
