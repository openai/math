module

public import OAI.NumberTheory.Langlands.Arch.Gauss
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
import OAI.NumberTheory.Langlands.LocalFieldArch

/-!
# Archimedean Euclidean quadratic forms on vectors and matrices
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open Analysis.Langlands

open Matrix
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {K : Type} [NontriviallyNormedField K] [IsArch K]

variable {n : ℕ}

omit [IsArch K] in
lemma matQuad_transpose (x : Matrix ι κ K) :
    matQuad xᵀ = matQuad x :=
  Finset.sum_comm

lemma vecQuad_rowSize (x : Fin n → K) :
    vecQuad x = absDegree K * MGL.rowSize x ^ 2 := by
  unfold vecQuad scalQuad MGL.rowSize
  rw [← Finset.mul_sum, ite_eq_left (by infer_instance), Real.sq_sqrt (by positivity)]

lemma vecQuad_vecMul {g : MGL n K} (hg : g ∈ MGL.maxK n K) (x : Fin n → K) :
    vecQuad (x ᵥ* g.val) = vecQuad x := by
  rw [vecQuad_rowSize, vecQuad_rowSize, MGL.mem_maxK.mp hg x]

lemma matQuad_mul {g : MGL n K} (hg : g ∈ MGL.maxK n K) (x : Matrix ι (Fin n) K) :
    matQuad (x * g.val) = matQuad x :=
  Finset.sum_congr rfl fun i _ => vecQuad_vecMul hg (x i)

variable [LocalFld K]

lemma isPosQuad_scalQuad : IsPosQuad (scalQuad (K := K)) := by
  let j : K →ₐ[ℝ] ℂ := { archEmb K with commutes' := archEmb_realHom K }
  let q := (absDegree K : ℝ) •
    (LinearMap.BilinMap.toQuadraticMap (innerₗ ℂ)).comp j.toLinearMap
  have h (x : K) : q x = scalQuad x := by
    change _ * inner ℝ (archEmb K x) (archEmb K x) = _
    rw [real_inner_self_eq_norm_sq, norm_archEmb]
    rfl
  refine ⟨q, fun x hx => ?_, (funext h).symm⟩
  rw [h, scalQuad]
  have := absDegree_pos K
  positivity

private lemma piQuad {E : Type*} [AddCommGroup E] [Module ℝ E] {q : E → ℝ}
    (hq : IsPosQuad q) : IsPosQuad (fun x : ι → E => ∑ i, q (x i)) := by
  obtain ⟨q, hq, rfl⟩ := hq
  refine ⟨∑ i, q.comp (LinearMap.proj i), fun x hx => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    rw [_root_.sum_apply]
    exact Finset.sum_pos' (fun j _ => hq.nonneg (x j)) ⟨i, Finset.mem_univ _, hq _ hi⟩
  · funext x
    rw [_root_.sum_apply]
    rfl

lemma isPosQuad_vecQuad : IsPosQuad (vecQuad (ι := ι) (K := K)) :=
  piQuad isPosQuad_scalQuad

lemma isPosQuad_matQuad : IsPosQuad (matQuad (ι := ι) (κ := κ) (K := K)) :=
  piQuad isPosQuad_vecQuad

end OAI.NumberTheory.Langlands.Arch
