module
public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open scoped Quaternion Matrix

variable {I J K L : Type*}

/-- Forward-coordinate matrix of a function.
Its adjoint pulls back coordinate entries by precomposition. -/
def qpush (f : I → J) : Matrix J I ℍ := by
  letI := Classical.typeDecidableEq J
  exact (1 : Matrix J J ℍ).submatrix id f

theorem qpush_eq_submatrix [DecidableEq J] (f : I → J) :
    qpush f = (1 : Matrix J J ℍ).submatrix id f := by
  have he : (Classical.typeDecidableEq J) = (inferInstance : DecidableEq J) :=
    Subsingleton.elim ..
  unfold qpush
  rw [he]

theorem qpush_apply [DecidableEq J] (f : I → J) (j : J) (i : I) :
    qpush f j i = if j = f i then 1 else 0 := by
  rw [qpush_eq_submatrix]
  exact Matrix.one_apply

theorem qpushH_apply [DecidableEq J] (f : I → J) (i : I) (j : J) :
    (qpush f)ᴴ i j = if j = f i then 1 else 0 := by
  rw [Matrix.conjTranspose_apply, qpush_apply, apply_ite star, star_one, star_zero]

theorem qpushH_eq_submatrix [DecidableEq J] (f : I → J) :
    (qpush f)ᴴ = (1 : Matrix J J ℍ).submatrix f id := by
  rw [qpush_eq_submatrix, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]

theorem qpush_id [DecidableEq I] : qpush (id : I → I) = 1 := by
  rw [qpush_eq_submatrix, Matrix.submatrix_id_id]

theorem mul_qpush [Fintype J] (A : Matrix K J ℍ) (f : I → J) :
    A * qpush f = A.submatrix id f := by
  classical
  rw [qpush_eq_submatrix]
  exact Matrix.mul_submatrix_one (Equiv.refl _) _ _

theorem qpushH_mul [Fintype J] (f : I → J) (A : Matrix J K ℍ) :
    (qpush f)ᴴ * A = A.submatrix f id := by
  classical
  rw [qpushH_eq_submatrix]
  exact Matrix.one_submatrix_mul _ (Equiv.refl _) _

theorem submatrix_eq_qpush [Fintype K] [Fintype L] (A : Matrix K L ℍ)
    (f : I → K) (g : J → L) :
    A.submatrix f g = (qpush f)ᴴ * A * qpush g := by
  rw [mul_qpush, qpushH_mul]; rfl

theorem submatrix_qpush (f : I → J) (g : K → I) :
    (qpush f).submatrix id g = qpush (f ∘ g) := rfl

theorem qpush_comp [Fintype J] (g : J → K) (f : I → J) :
    qpush (g ∘ f) = qpush g * qpush f := by
  rw [mul_qpush, submatrix_qpush]

theorem qpush_symm (e : I ≃ J) :
    qpush e.symm = (qpush e)ᴴ := by
  classical
  ext i j : 1
  rw [qpush_apply, qpushH_apply, Equiv.eq_symm_apply]
  simp only [eq_comm]

theorem qpush_mul_apply [Fintype I] {f : I → J} (hf : Function.Injective f)
    (A : Matrix I K ℍ) (i : I) (k : K) :
    (qpush f * A) (f i) k = A i k := by
  classical
  simp [Matrix.mul_apply, qpush_apply, hf.eq_iff]

theorem qpush_mul_apply_of_notMem [Fintype I] {f : I → J} {j : J}
    (hj : j ∉ Set.range f) (A : Matrix I K ℍ) (k : K) :
    (qpush f * A) j k = 0 := by
  classical
  have hj' (i : I) : j ≠ f i := fun h => hj ⟨i, h.symm⟩
  simp [Matrix.mul_apply, qpush_apply, hj']

theorem mul_qpushH_apply [Fintype I] {f : I → J} (hf : Function.Injective f)
    (A : Matrix K I ℍ) (k : K) (i : I) :
    (A * (qpush f)ᴴ) k (f i) = A k i := by
  classical
  simp only [Matrix.mul_apply, qpushH_apply, hf.eq_iff]
  simp

theorem mul_qpushH_apply_of_notMem [Fintype I] {f : I → J} {j : J}
    (hj : j ∉ Set.range f) (A : Matrix K I ℍ) (k : K) :
    (A * (qpush f)ᴴ) k j = 0 := by
  classical
  have hj' (i : I) : j ≠ f i := fun h => hj ⟨i, h.symm⟩
  simp only [Matrix.mul_apply, qpushH_apply, ite_eq_right (hj' _)]
  simp

theorem qpushH_mul_qpush [Fintype J] [DecidableEq I]
    {f : I → J} (hf : Function.Injective f) :
    (qpush f)ᴴ * qpush f = 1 := by
  classical
  rw [qpushH_mul, qpush_eq_submatrix]
  exact Matrix.submatrix_one f hf

theorem qpushH_mul_qpush_of_disjoint [Fintype K]
    {f : I → K} {g : J → K} (h : ∀ i j, f i ≠ g j) :
    (qpush f)ᴴ * qpush g = 0 := by
  classical
  rw [qpushH_mul]
  ext i j : 1
  simp [qpush_apply, h]

theorem qpush_mul_qpushH [Fintype I] [DecidableEq J]
    {f : I → J} (hf : Function.Bijective f) :
    qpush f * (qpush f)ᴴ = 1 := by
  let e := Equiv.ofBijective f hf
  rw [← show ⇑e = f from rfl, ← qpush_symm, ← qpush_comp, Equiv.self_comp_symm, qpush_id]

theorem qpush_complete [Fintype I] [Fintype J] [DecidableEq K] {f : I → K} {g : J → K}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ i j, f i ≠ g j)
    (hc : ∀ k, (∃ i, f i = k) ∨ ∃ j, g j = k) :
    qpush f * (qpush f)ᴴ + qpush g * (qpush g)ᴴ = 1 := by
  ext k l : 1
  rw [Matrix.add_apply]
  obtain ⟨i, rfl⟩ | ⟨j, rfl⟩ := hc k
  · have hi : f i ∉ Set.range g := by rintro ⟨j, e⟩; exact h i j e.symm
    rw [qpush_mul_apply hf, qpush_mul_apply_of_notMem hi, add_zero, qpushH_eq_submatrix]
    rfl
  · have hj : g j ∉ Set.range f := by rintro ⟨i, e⟩; exact h i j e
    rw [qpush_mul_apply hg, qpush_mul_apply_of_notMem hj, zero_add, qpushH_eq_submatrix]
    rfl

end OAI.NumberTheory.BSD
