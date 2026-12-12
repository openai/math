module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHRows

/-!
# Weight-adapted minors of split injections

Among the minors with nonzero determinant, choose one of least total row
weight. Multiplying by its adjugate then forces entries at lower weights
to vanish.
-/

@[expose] public section

namespace OAI.LinearAlgebra.Matrix

open _root_.Matrix

variable {I J R : Type} [Fintype J] [DecidableEq J] [CommRing R]

structure IsWeightAdaptedMinor (w : I → ℤ) (M : Matrix I J R) (f : J → I) : Prop where
  det_ne_zero : (M.submatrix f id).det ≠ 0
  zero_of_lt_weight (i j) : w i < w (f j) → (M * (M.submatrix f id).adjugate) i j = 0

theorem exists_weightAdaptedMinor [Fintype I] [Nontrivial R]
    (w : I → ℤ) (M : Matrix I J R) (P : Matrix J I R) (hp : P * M = 1) :
    ∃ f : J → I, IsWeightAdaptedMinor w M f := by
  classical
  let S := Finset.univ.filter fun f => (M.submatrix f id).det ≠ 0
  have ne : S.Nonempty := by
    by_contra h
    have he := OAI.NumberTheory.Transcendence.MumfordTate.M.RH.det_mul_rect P M
    rw [hp, det_one] at he
    refine one_ne_zero (he.trans (Finset.sum_eq_zero fun f hf => ?_))
    have : (M.submatrix f id).det = 0 :=
      not_not.mp fun hn => h ⟨f, Finset.mem_filter.mpr ⟨hf, hn⟩⟩
    rw [this, mul_zero]
  obtain ⟨f, hf, min⟩ := S.exists_min_image (fun f => ∑ j, w (f j)) ne
  refine ⟨f, (Finset.mem_filter.mp hf).2, ?_⟩
  intro i j lt
  change (M i ᵥ* (M.submatrix f id).adjugate) j = 0
  rw [← mulVec_transpose, adjugate_transpose, ← cramer_eq_adjugate_mulVec,
    cramer_transpose_apply]
  let g := Function.update f j i
  have e : (M.submatrix f id).updateRow j (M i) = M.submatrix g id := by
    ext k l
    rcases eq_or_ne k j with rfl | h
    · simp [g]
    · simp [g, h]
  rw [e]
  by_contra hn
  refine (min g (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)).not_gt ?_
  have gt : w (g j) < w (f j) := by simpa only [g, Function.update_self] using lt
  refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, gt⟩
  rcases eq_or_ne k j with rfl | h
  · exact gt.le
  · rw [show g k = f k from Function.update_of_ne h ..]
end OAI.LinearAlgebra.Matrix
