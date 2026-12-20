module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Independent elements in an algebra give nonzero evaluation determinant. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open scoped TensorProduct

variable {K F R T : Type} [CommRing F] [CommRing R] [CommRing T] {n : ℕ}

/-- Determinant at a sample. -/
def delta (φ : Fin n → F →+* R) (w : Fin n → F) : R :=
  (Matrix.of (fun i j => φ i (w j))).det

lemma map_delta (φ : Fin n → F →+* R) (w : Fin n → F) (g : R →+* T) :
    g (delta φ w) = delta (fun i => g.comp (φ i)) w := by
  rw [delta, RingHom.map_det]; rfl

variable [Field K] [Algebra K F]

private lemma exists_alg {w : Fin n → F} (h : LinearIndependent K w) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (f : Fin n → F →ₐ[K] R),
      delta (fun i => (f i).toRingHom) w ≠ 0 := by
  induction n with
  | zero => exact ⟨K,inferInstance,inferInstance,Fin.elim0,by simp [delta]⟩
  | succ n ih =>
    obtain ⟨R,_,_,f,d⟩ := ih (h.comp Fin.succ (Fin.succ_injective _))
    let T := R ⊗[K] F
    let a : R →ₐ[K] T := Algebra.TensorProduct.includeLeft
    let b : F →ₐ[K] T := Algebra.TensorProduct.includeRight
    let g : Fin (n+1) → F →ₐ[K] T := Fin.cons b (fun i => a.comp (f i))
    have lin : LinearIndependent R (fun j => b (w j)) :=
      Module.Flat.linearIndependent_one_tmul h
    refine ⟨T,inferInstance,inferInstance,g,fun e => ?_⟩
    rw [delta, Matrix.det_succ_row_zero] at e
    let D (j : Fin (n+1)) := delta (fun i => (f i).toRingHom) (w ∘ j.succAbove)
    have dd : (∑ j : Fin (n+1), ((-1 : R)^j.val * D j) • b (w j)) = 0 := by
      rw [← e]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, mul_right_comm]
      congr 1
      dsimp [D]
      rw [map_delta, delta]
      congr 1
    have := Fintype.linearIndependent_iff.mp lin _ dd 0
    exact d (by simpa [D] using this)

/-- Evaluation with common map on scalars. -/
lemma exists_delta {w : Fin n → F} (h : LinearIndependent K w) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsLocalRing T)
      (c : K →+* T) (φ : Fin n → F →+* T),
      delta φ w ≠ 0 ∧ ∀ i, (φ i).comp (algebraMap K F) = c := by
  obtain ⟨R,_,_,f,d⟩ := exists_alg h
  by_contra e
  apply d
  refine eq_zero_of_localization _ fun J hm => ?_
  rw [map_delta]
  let g := algebraMap R (Localization.AtPrime J)
  by_contra hz
  exact e ⟨_,inferInstance,inferInstance,g.comp (algebraMap K R),_,hz,
    fun i => RingHom.ext fun x => congrArg g ((f i).commutes x)⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
