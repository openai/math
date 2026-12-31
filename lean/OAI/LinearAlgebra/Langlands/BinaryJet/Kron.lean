module

public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Multi-axis Kronecker operations
-/

@[expose] public section
namespace OAI.LinearAlgebra.Langlands.BinaryJet

open Matrix

variable {ι R S : Type*} [Fintype ι] [CommSemiring R] [CommSemiring S]
    {m n p : ι → Type*}

def kron (A : ∀ i, Matrix (m i) (n i) R) :
    Matrix (∀ i, m i) (∀ i, n i) R :=
  .of fun x y => ∏ i, A i (x i) (y i)

lemma kron_apply (A : ∀ i, Matrix (m i) (n i) R) (x y) :
    kron A x y = ∏ i, A i (x i) (y i) := rfl

lemma kron_transpose (A : ∀ i, Matrix (m i) (n i) R) :
    kron (fun i => (A i)ᵀ) = (kron A)ᵀ := rfl

lemma kron_map (f : R →+* S) (A : ∀ i, Matrix (m i) (n i) R) :
    kron (fun i => (A i).map f) = (kron A).map f := by
  ext
  rw [kron_apply, Matrix.map_apply, kron_apply, map_prod]
  rfl

lemma kron_nonzero {A : ∀ i, Matrix (m i) (n i) R} {x y} (h : kron A x y ≠ 0) (i) :
    A i (x i) (y i) ≠ 0 :=
  fun e => h (Finset.prod_eq_zero (Finset.mem_univ i) e)

lemma kron_one [∀ i, DecidableEq (m i)] :
    kron (fun i => (1 : Matrix (m i) (m i) R)) = 1 := by
  ext x y
  rw [one_apply]
  split_ifs with e
  · subst y
    simp [kron_apply]
  · obtain ⟨i, h⟩ := Function.ne_iff.mp e
    exact Finset.prod_eq_zero (Finset.mem_univ i) (one_apply_ne h)

lemma kron_mul [DecidableEq ι] [∀ i, Fintype (n i)]
    (A : ∀ i, Matrix (m i) (n i) R) (B : ∀ i, Matrix (n i) (p i) R) :
    kron (fun i => A i * B i) = kron A * kron B := by
  ext
  simp only [kron_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

end OAI.LinearAlgebra.Langlands.BinaryJet
