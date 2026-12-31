module

public import OAI.NumberTheory.Langlands.LocalFieldArch
public import OAI.NumberTheory.Langlands.Arch.Tensor
import OAI.NumberTheory.Langlands.Arch.RowSlice
import OAI.Analysis.Langlands.GaussTensor

/-!
# Multiples of determinant powers

This subspace of tests on square matrices is used to show nonvanishing
of Rankin–Selberg integrals. Slicing along the last row produces tests
on rectangular matrices divisible by powers of polynomials vanishing
on the rank-deficient locus.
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

/-- The (complex-valued) determinant. -/
@[expose] def detEmb (x : Matrix (Fin m) (Fin m) K) : ℂ := archEmb K x.det

lemma detEmb_mul (x y : Matrix (Fin m) (Fin m) K) :
    detEmb (x * y) = detEmb x * detEmb y := by
  rw [detEmb, det_mul, map_mul]
  rfl

lemma detEmb_ne_zero (x : Matrix (Fin m) (Fin m) K) :
    detEmb x ≠ 0 ↔ IsUnit x.det := by
  simp [detEmb]

lemma isRealPoly_entry (i : Fin m) (j : Fin n) :
    IsRealPoly (fun x : Matrix (Fin m) (Fin n) K => archEmb K (x i j)) := by
  let e : K →ₐ[ℝ] ℂ := { archEmb K with commutes' := archEmb_realHom K }
  exact .linear (e.toLinearMap.comp (entryLinearMap ℝ K i j))

lemma isRealPoly_detEmb_of_entry {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E → Matrix (Fin m) (Fin m) K}
    (h : ∀ i j, IsRealPoly (fun x => archEmb K (A x i j))) :
    IsRealPoly (fun x => detEmb (A x)) := by
  simp only [detEmb, det_apply', map_sum, map_mul, map_prod]
  exact .finsetSum _ fun _ _ => (.mul (.const _) (.finsetProd _ fun _ _ => h _ _))

lemma isRealPoly_detEmb : IsRealPoly (detEmb (K := K) (m := m)) :=
  isRealPoly_detEmb_of_entry isRealPoly_entry

variable (m K) in
/-- Gaussian-polynomials multiplied by the determinant to power `d`. -/
@[expose] def detGauss (d : ℕ) : Submodule ℂ 𝓢(Matrix (Fin m) (Fin m) K, ℂ) :=
  (matGauss m m K).map (SchwartzMap.smulLeftCLM ℂ (fun x => detEmb x ^ d)).toLinearMap

variable {d : ℕ}

lemma detGauss_le : detGauss m K d ≤ matGauss m m K := by
  rintro _ ⟨_, hf, rfl⟩
  exact ((isRealPoly_detEmb (K := K) (m := m)).natPow d).smulLeftCLM_mem hf

lemma mem_detGauss {F : 𝓢(Matrix (Fin m) (Fin m) K, ℂ)} :
    F ∈ detGauss m K d ↔ ∃ f ∈ matGauss m m K, ∀ x, F x = detEmb x ^ d * f x := by
  simp only [detGauss, Submodule.mem_map, ContinuousLinearMap.coe_coe,
    DFunLike.ext_iff, SchwartzMap.smulLeftCLM_apply_apply
      ((isRealPoly_detEmb (K := K) (m := m)).natPow d).hasTemperateGrowth, smul_eq_mul, eq_comm]

/-- Multiple by a power of a polynomial vanishing on the deficient-rank locus. -/
@[expose] def RectDiv (d : ℕ) (F : 𝓢(Matrix (Fin m) (Fin n) K, ℂ)) : Prop :=
  ∃ p : Matrix (Fin m) (Fin n) K → ℂ, IsRealPoly p ∧
    (∀ x, p x ≠ 0 → ∃ y : Matrix (Fin n) (Fin m) K, x * y = 1) ∧
    ∃ P ∈ matGauss m n K, ∀ x, F x = p x ^ d * P x

lemma detGauss_le_span :
    detGauss (n+1) K d ≤ Submodule.span ℂ
      {F | F ∈ matGauss (n+1) (n+1) K ∧
        ∃ P ∈ matGauss n (n+1) K, RectDiv d P ∧ ∃ f ∈ vecGauss (n+1) K, RowSplit F P f} := by
  intro F hF
  apply matGauss_mem_span_slices (detGauss_le hF)
  obtain ⟨F', hF', h⟩ := mem_detGauss.mp hF
  intro y P _ he
  obtain ⟨P', hP', he'⟩ := matGauss_slice hF' y
  refine ⟨fun x => detEmb (addRow x y), ?_, ?_, P', hP', fun x => by rw [he, h, he']⟩
  · refine isRealPoly_detEmb_of_entry fun i j => ?_
    cases i using Fin.lastCases with
    | last => simpa only [addRow_last] using IsRealPoly.const _
    | cast i => simpa only [addRow_castSucc] using isRealPoly_entry i j
  · intro x hx
    let A := addRow x y
    have ha := A.mul_nonsing_inv ((detEmb_ne_zero _).mp hx)
    use A⁻¹.submatrix id Fin.castSucc
    rw [show x = A.submatrix Fin.castSucc id from (addRow_submatrix x y).symm,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, ha]
    ext
    simp [one_apply]

lemma ColSplit.rectDiv {P : 𝓢(Matrix (Fin m) (Fin m) K, ℂ)}
    {f : 𝓢(Fin m → K, ℂ)} {F : 𝓢(Matrix (Fin m) (Fin (m+1)) K, ℂ)}
    (h : ColSplit F P f) (hP : P ∈ detGauss m K d) (hf : f ∈ vecGauss m K) :
    RectDiv d F := by
  obtain ⟨P', hP', he⟩ := mem_detGauss.mp hP
  obtain ⟨F', hF', h'⟩ := exists_colSplit hP' hf
  refine ⟨fun x => detEmb (x.submatrix id Fin.castSucc), ?_, ?_, F', hF',
    fun x => by rw [h, he, h', mul_assoc]⟩
  · exact isRealPoly_detEmb_of_entry fun i j => isRealPoly_entry i j.castSucc
  intro x hx
  let A := x.submatrix id Fin.castSucc
  refine ⟨addRow A⁻¹ 0, ?_⟩
  calc
    _ = A * A⁻¹ := by
      ext
      simp [mul_apply, Fin.sum_univ_castSucc, addRow_last, addRow_castSucc, A]
    _ = 1 := A.mul_nonsing_inv ((detEmb_ne_zero _).mp hx)

end OAI.NumberTheory.Langlands.Arch
