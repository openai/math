module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Matrix actions for the numerical step -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

set_option autoImplicit false

namespace Droplet

variable {R S T X : Type} [Ring R] [AddCommGroup X] [Module R X] [Ring S] [Ring T]
  (x : S →+* Module.End R X)
variable {I J K : Type} [Fintype I] [Fintype J]

def play (A : Matrix K I S) (v : I → X) (k : K) : X :=
  ∑ i, x (A k i) (v i)

theorem play_mul (A : Matrix K J S) (B : Matrix J I S) (v : I → X) :
    play x (A * B) v = play x A (play x B v) := by
  ext k
  simp only [play, Matrix.mul_apply, map_sum, LinearMap.sum_apply, map_mul,
    Module.End.mul_apply]
  rw [Finset.sum_comm]

theorem play_map (f : T →+* S) (A : Matrix K I T) (v : I → X) :
    play x (A.map f) v = play (x.comp f) A v :=
  rfl

theorem play_zero (A : Matrix K I S) :
    play x A 0 = 0 := by simp [funext_iff, play]

theorem play_one [DecidableEq I] (v : I → X) : play x (1 : Matrix I I S) v = v := by
  ext i
  unfold play
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    simp [hj.symm]

theorem play_cancel [DecidableEq I] (A : Matrix I J S) (B : Matrix J I S)
    (hAB : A * B = 1) {v : I → X} (hv : play x B v = 0) : v = 0 := by
  rw [← play_one x v, ← hAB, play_mul, hv, play_zero]

omit [Fintype J] in
theorem play_sel [DecidableEq I] (j : J → I) (v : I → X) :
    play x ((1 : Matrix I I S).submatrix j id) v = v ∘ j := by
  ext i
  exact congr_fun (play_one x v) (j i)

theorem play_congr {A B : Matrix K I S} (h : ∀ k i, x (A k i - B k i) = 0)
    (v : I → X) : play x A v = play x B v := by
  simp only [map_sub, sub_eq_zero] at h
  ext k
  simp only [play, h]

theorem play_z {A : Matrix K I S} (h : ∀ k i, x (A k i) = 0)
    (v : I → X) : play x A v = 0 := by simp [funext_iff, play, h]

end Droplet
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
