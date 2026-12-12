import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
A decomposition into copies of a vector space gives coordinate projections and finite expansions
used in tensor products.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts
open scoped Classical TensorProduct
open Function
variable {I J X Y X' Y' : Type}
variable [AddCommGroup X] [Module ℂ X]
variable [AddCommGroup Y] [Module ℂ Y]
variable [AddCommGroup X'] [Module ℂ X']
variable [AddCommGroup Y'] [Module ℂ Y']

def DirectSumBasis (f : I → X →ₗ[ℂ] Y) := Bijective (Finsupp.lsum ℂ f)

namespace DirectSumBasis

variable {f : I → X →ₗ[ℂ] Y} {g : J → X' →ₗ[ℂ] Y'}

def equiv (h : DirectSumBasis f) : (I →₀ X) ≃ₗ[ℂ] Y :=
  LinearEquiv.ofBijective _ h

lemma equiv_single (h : DirectSumBasis f) (i : I) (x : X) : h.equiv (Finsupp.single i x) = f i x :=
  Finsupp.lsum_single (S := ℂ) ..

def proj (h : DirectSumBasis f) (i : I) : Y →ₗ[ℂ] X :=
  Finsupp.lapply i ∘ₗ h.equiv.symm.toLinearMap

lemma proj_apply (h : DirectSumBasis f) (i j : I) (x : X) :
    h.proj i (f j x) = if i = j then x else 0 := by
  change h.equiv.symm (f j x) i = _
  rw [← h.equiv_single, LinearEquiv.symm_apply_apply, Finsupp.single_apply]
  congr 1; exact propext eq_comm

lemma independent (h : DirectSumBasis f) (x : I → X) (s : Finset I)
    (e : ∑ i ∈ s, f i (x i) = 0) (i : I) (hi : i ∈ s) : x i = 0 := by
  simpa [proj_apply, hi] using congrArg (h.proj i) e

lemma spans (h : DirectSumBasis f) (y : Y) :
    ∃ (x : I → X) (s : Finset I), ∑ i ∈ s, f i (x i) = y := by
  obtain ⟨x, rfl⟩ := h.equiv.surjective y
  exact ⟨x, x.support, rfl⟩

lemma of_equiv (e : (I →₀ X) ≃ₗ[ℂ] Y) (m : ∀ i x, e (Finsupp.single i x) = f i x) :
    DirectSumBasis f := by
  have t : Finsupp.lsum ℂ f = e.toLinearMap := by ext; simp [m]
  unfold DirectSumBasis
  exact t.symm ▸ (show Bijective e.toLinearMap from e.bijective)

lemma via (h : DirectSumBasis f) (l : I ≃ J)
    (a : X ≃ₗ[ℂ] X') (b : Y ≃ₗ[ℂ] Y')
    (m : ∀ i x, b (f i x) = g (l i) (a x)) : DirectSumBasis g := by
  apply of_equiv (Finsupp.lcongr l.symm a.symm ≪≫ₗ h.equiv ≪≫ₗ b)
  intro i x
  simp [equiv_single, m]

lemma inj_of_independent (a : ∀ x : I → X, ∀ s : Finset I,
      ∑ i ∈ s, f i (x i) = 0 → ∀ i ∈ s, x i = 0) : Injective (Finsupp.lsum ℂ f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  ext i
  by_contra h
  exact h (a x x.support hx i (Finsupp.mem_support_iff.mpr h))

lemma of_directSumBasis (a : ∀ x : I → X, ∀ s : Finset I,
      ∑ i ∈ s, f i (x i) = 0 → ∀ i ∈ s, x i = 0)
    (b : ∀ y, ∃ (x : I → X) (s : Finset I), ∑ i ∈ s, f i (x i) = y) :
    DirectSumBasis f := by
  refine ⟨inj_of_independent a, fun y => ?_⟩
  obtain ⟨x, s, rfl⟩ := b y
  exact ⟨∑ i ∈ s, Finsupp.single i (x i), by rw [map_sum]; simp⟩

lemma tensor (h : DirectSumBasis f) (k : DirectSumBasis g) :
    DirectSumBasis (fun i : I × J => TensorProduct.map (f i.1) (g i.2)) := by
  apply of_equiv ((finsuppTensorFinsupp ℂ ℂ X X' I J).symm ≪≫ₗ TensorProduct.congr h.equiv k.equiv)
  intro i x
  induction x using TensorProduct.inductionOn with
  | add => simp only [Finsupp.single_add,map_add, *]
  | tmul => simp [equiv_single]

end DirectSumBasis
end JetCharts

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetCharts.DirectSumBasis
open scoped Classical TensorProduct
open Function

variable {I X Y X' Y' : Type}
variable [AddCommGroup X] [Module ℂ X]
variable [AddCommGroup Y] [Module ℂ Y]
variable [AddCommGroup X'] [Module ℂ X']
variable [AddCommGroup Y'] [Module ℂ Y']
variable {f : I → X →ₗ[ℂ] Y}

/-- Change coordinates independently per row. -/
lemma vary (h : DirectSumBasis f) {g : I → X' →ₗ[ℂ] Y} (u : I → X' → X)
    (hu : ∀ i, Bijective (u i)) (e : ∀ i x, g i x = f i (u i x)) :
    DirectSumBasis g := by
  have z : ∀ i, u i 0 = 0 := fun i => by
    apply h.independent (fun i => u i 0) {i} _ i (by simp)
    simp [←e]
  refine of_directSumBasis ?_ ?_
  · intro x s H i hi
    simp only [e] at H
    exact (hu i).1 ((h.independent _ s H i hi).trans (z i).symm)
  · intro y
    obtain ⟨x, s, m⟩ := h.spans y
    choose x' t using fun i => (hu i).2 (x i)
    exact ⟨x', s, by simp [e, t, m]⟩

lemma basisLeft (b : Module.Basis I ℂ X) :
    DirectSumBasis (fun i => TensorProduct.mk ℂ X Y (b i)) := by
  apply of_equiv ((TensorProduct.finsuppScalarLeft ℂ Y I).symm ≪≫ₗ
    TensorProduct.congr b.repr.symm (.refl ℂ Y))
  intro i y
  simp

lemma basisRight (b : Module.Basis I ℂ Y) :
    DirectSumBasis (fun i => (TensorProduct.mk ℂ X Y).flip (b i)) := by
  refine (basisLeft (Y := X) b).via (.refl _) (.refl _ _) (TensorProduct.comm ..) ?_
  intro i x
  exact TensorProduct.comm_tmul ..

/-- Tensor on left. -/
lemma lTensor (h : DirectSumBasis f) (Z : Type) [AddCommGroup Z] [Module ℂ Z] :
    DirectSumBasis (fun i => (f i).lTensor Z) := by
  apply of_equiv ((TensorProduct.finsuppRight ℂ ℂ Z X I).symm ≪≫ₗ
    TensorProduct.congr (.refl ℂ Z) h.equiv)
  intro i x
  induction x using TensorProduct.inductionOn with
  | add => simp only [map_add, Finsupp.single_add, *]
  | tmul => simp [equiv_single]

lemma rTensor (h : DirectSumBasis f) (Z : Type) [AddCommGroup Z] [Module ℂ Z] :
    DirectSumBasis (fun i => (f i).rTensor Z) := by
  apply (h.lTensor Z).via (.refl _) (TensorProduct.comm ..) (TensorProduct.comm ..)
  intro i x
  induction x <;> simp [*]

end JetCharts.DirectSumBasis

end

end OAI.Geometry.ExoticSphere
