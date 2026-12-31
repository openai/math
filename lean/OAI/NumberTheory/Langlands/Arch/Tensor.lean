module

public import OAI.NumberTheory.Langlands.Arch.Gauss
import OAI.NumberTheory.Langlands.Arch.Quad
import OAI.Analysis.Langlands.GaussTensor

/-!
# Factoring archimedean Gaussian-polynomials

By entries, by last row, or by last column.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open Analysis.Langlands

open Matrix
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

variable {m n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

attribute [local instance low] LocalFld.finiteDimensional

lemma vecGauss_exists_tensor {p : Fin n → 𝓢(K, ℂ)}
    (hp : ∀ i, p i ∈ gaussSubmodule scalQuad) :
    ∃ f ∈ vecGauss n K, ∀ x, f x = ∏ i, p i (x i) := by
  have h := isPosQuad_vecQuad.exists_tensor (fun i => LinearMap.proj i) (by intro; rfl) hp
  exact h

lemma matGauss_exists_tensor {p : Fin m → Fin n → 𝓢(K, ℂ)}
    (hp : ∀ i j, p i j ∈ gaussSubmodule scalQuad) :
    ∃ f ∈ matGauss m n K, ∀ x, f x = ∏ i, ∏ j, p i j (x i j) := by
  obtain ⟨f, hf, hf'⟩ := isPosQuad_matQuad.exists_tensor
    (fun i : Fin m × Fin n => entryLinearMap ℝ K i.1 i.2)
    (by intro x; rw [Fintype.sum_prod_type]; rfl) (fun i => hp i.1 i.2)
  exact ⟨f, hf, fun x => by rw [hf', Fintype.prod_prod_type]; rfl⟩

lemma matGauss_span_tensor :
    matGauss m n K =
      Submodule.span ℂ {f | f ∈ matGauss m n K ∧
        ∃ p : Fin m → Fin n → 𝓢(K, ℂ), (∀ i j, p i j ∈ gaussSubmodule scalQuad) ∧
          ∀ x, f x = ∏ i, ∏ j, p i j (x i j)} := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.mpr fun _ hf => hf.1)
  let e : Matrix (Fin m) (Fin n) K ≃ₗ[ℝ] (Fin m × Fin n → K) :=
    (LinearEquiv.curry ..).symm
  have h := isPosQuad_matQuad.mem_span_tensor isPosQuad_scalQuad e
    (by intro; rw [Fintype.sum_prod_type]; rfl) hf
  refine Submodule.span_mono ?_ h
  rintro _ ⟨hg, p, hp, he⟩
  exact ⟨hg, fun i j => p (i, j), fun i j => hp _, fun x => by
    rw [he, Fintype.prod_prod_type]
    rfl⟩

/-- Tensor product decomposition along last row. -/
@[expose] def RowSplit (F : 𝓢(Matrix (Fin (m+1)) (Fin n) K, ℂ))
    (P : 𝓢(Matrix (Fin m) (Fin n) K, ℂ)) (f : 𝓢(Fin n → K, ℂ)) : Prop :=
  ∀ x, F x = P (x.submatrix Fin.castSucc id) * f (x (Fin.last m))

/-- Tensor product decomposition along last column. -/
@[expose] def ColSplit (F : 𝓢(Matrix (Fin m) (Fin (n+1)) K, ℂ))
    (P : 𝓢(Matrix (Fin m) (Fin n) K, ℂ)) (f : 𝓢(Fin m → K, ℂ)) : Prop :=
  ∀ x, F x = P (x.submatrix id Fin.castSucc) * f (x.col (Fin.last n))

lemma exists_rowSplit {P : 𝓢(Matrix (Fin m) (Fin n) K, ℂ)}
    (hP : P ∈ matGauss m n K) {f : 𝓢(Fin n → K, ℂ)} (hf : f ∈ vecGauss n K) :
    ∃ F ∈ matGauss (m+1) n K, RowSplit F P f := by
  let L : Matrix (Fin (m+1)) (Fin n) K →ₗ[ℝ] Matrix (Fin m) (Fin n) K :=
    ⟨⟨fun x => x.submatrix Fin.castSucc id, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let M : Matrix (Fin (m+1)) (Fin n) K →ₗ[ℝ] (Fin n → K) :=
    ⟨⟨fun x => x (Fin.last m), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h := isPosQuad_matQuad.exists_tensor₂ L M (fun _ => Fin.sum_univ_castSucc _) hP hf
  exact h

lemma exists_colSplit {P : 𝓢(Matrix (Fin m) (Fin n) K, ℂ)}
    (hP : P ∈ matGauss m n K) {f : 𝓢(Fin m → K, ℂ)} (hf : f ∈ vecGauss m K) :
    ∃ F ∈ matGauss m (n+1) K, ColSplit F P f := by
  let L : Matrix (Fin m) (Fin (n+1)) K →ₗ[ℝ] Matrix (Fin m) (Fin n) K :=
    ⟨⟨fun x => x.submatrix id Fin.castSucc, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let M : Matrix (Fin m) (Fin (n+1)) K →ₗ[ℝ] (Fin m → K) :=
    ⟨⟨fun x => x.col (Fin.last n), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h := isPosQuad_matQuad.exists_tensor₂ L M (r := matQuad) (s := vecQuad) (by
    intro x
    simp only [matQuad, vecQuad, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
    rfl) hP hf
  exact h

lemma matGauss_span_rowSplit :
    matGauss (m+1) n K =
      Submodule.span ℂ {F | F ∈ matGauss (m+1) n K ∧
        ∃ P ∈ matGauss m n K, ∃ f ∈ vecGauss n K, RowSplit F P f} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hf => hf.1)
  refine matGauss_span_tensor.le.trans (Submodule.span_mono ?_)
  rintro F ⟨hF, p, hp, he⟩
  obtain ⟨P, hP, hP'⟩ := matGauss_exists_tensor (fun i j => hp i.castSucc j)
  obtain ⟨f, hf, hf'⟩ := vecGauss_exists_tensor (hp (Fin.last m))
  refine ⟨hF, P, hP, f, hf, fun x => ?_⟩
  rw [he, hP', hf', Fin.prod_univ_castSucc]
  rfl

lemma matGauss_span_colSplit :
    matGauss m (n+1) K =
      Submodule.span ℂ {F | F ∈ matGauss m (n+1) K ∧
        ∃ P ∈ matGauss m n K, ∃ f ∈ vecGauss m K, ColSplit F P f} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hf => hf.1)
  refine matGauss_span_tensor.le.trans (Submodule.span_mono ?_)
  rintro F ⟨hF, p, hp, he⟩
  obtain ⟨P, hP, hP'⟩ := matGauss_exists_tensor (fun i j => hp i j.castSucc)
  obtain ⟨f, hf, hf'⟩ := vecGauss_exists_tensor (fun i => hp i (Fin.last n))
  refine ⟨hF, P, hP, f, hf, fun x => ?_⟩
  simp only [he, hP', hf', Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
  rfl

end OAI.NumberTheory.Langlands.Arch
