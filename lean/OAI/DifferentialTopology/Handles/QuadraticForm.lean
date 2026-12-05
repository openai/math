module

public import OAI.DifferentialTopology.MorseLemma
public import OAI.DifferentialTopology.Handles.SurgeryPieces
public import OAI.DifferentialTopology.OrthogonalSplitting
public import Mathlib.LinearAlgebra.QuadraticForm.Real

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open QuadraticMap WithLp

theorem standard_quadratic_form {n : ℕ} {w : Fin n → ℝ} (a : ∀ i, w i = -1 ∨ w i = 1) :
 ∃ (p q : ℕ) (u : (Fin n → ℝ) ≃ₗ[ℝ] euclidean p × euclidean q),
    ∀ x, weightedSumSquares ℝ w x = ‖(u x).2‖ ^ 2 - ‖(u x).1‖ ^ 2 := by
 classical
 let P i := w i = -1
 let Q i := ¬ P i
 let A := EuclideanSpace ℝ (Subtype P)
 let B := EuclideanSpace ℝ (Subtype Q)
 let r : (Fin n → ℝ) →ₗ[ℝ] A × B :=
    { toFun x := (toLp 2 fun i : Subtype P => x i, toLp 2 fun i : Subtype Q => x i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
 have d : Injective r := by
   intro x y e
   funext i
   by_cases l : P i
   · exact congrArg (fun z : A × B => z.1 ⟨i, l⟩) e
   · exact congrArg (fun z : A × B => z.2 ⟨i, l⟩) e
 have h : finrank ℝ (Fin n → ℝ) = finrank ℝ (A × B) := by
   rw [finrank_pi, finrank_prod]
   simp [A, B, Q]
   rw [Nat.add_sub_of_le (by simpa using Fintype.card_subtype_le P)]
 let e := LinearEquiv.ofInjectiveOfFinrankEq r d h
 let iA : A ≃ₗᵢ[ℝ] euclidean (finrank ℝ A) := linearIsometryOfDim (by rw [euclidean_rank])
 let iB : B ≃ₗᵢ[ℝ] euclidean (finrank ℝ B) := linearIsometryOfDim (by rw [euclidean_rank])
 refine ⟨_, _, e.trans (iA.toLinearEquiv.prodCongr iB.toLinearEquiv), fun x => ?_⟩
 change _ = ‖iB (r x).2‖ ^ 2 - ‖iA (r x).1‖ ^ 2
 rw [iA.norm_map, iB.norm_map, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
     weightedSumSquares_apply,← Fintype.sum_subtype_add_sum_subtype P, sub_eq_neg_add,← Finset.sum_neg_distrib]
 congr 1
 · apply Finset.sum_congr rfl
   rintro ⟨j, d⟩ _
   simp [show w j = -1 from d, r, pow_two]; rfl
 · apply Finset.sum_congr rfl
   rintro ⟨j, d⟩ _
   simp [(a j).resolve_left d, r, pow_two]; rfl

lemma normalize_quadratic_form {H : BilinearForm E} (i : H.IsInvertible) (s : ∀ u v, H u v = H v u) :
 ∃ (p q : ℕ) (u : E ≃L[ℝ] euclidean p × euclidean q),
     ∀ x, H x x = ‖(u x).2‖^2 - ‖(u x).1‖^2 := by
 let B : LinearMap.BilinMap ℝ E ℝ :=
   { toFun x := (H x).toLinearMap
     map_add' _ _ := by ext; simp
     map_smul' _ _ := by ext; simp }
 let Q := B.toQuadraticMap
 have d : (associated Q).SeparatingLeft := by
   intro x t
   apply i.injective
   ext y
   have := (associated_toQuadraticMap ℝ B x y).symm.trans (t y)
   change ⅟ (2 : ℝ) • (H x y + H y x) = 0 at this
   norm_num [←s x y, smul_eq_mul] at this
   simp
   linarith
 obtain ⟨w, t, ⟨l⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared Q d
 obtain ⟨p, q, u, b⟩ := standard_quadratic_form t
 exact ⟨_, _, (l.toLinearEquiv.trans u).toContinuousLinearEquiv, fun x =>
     (l.map_app x).symm.trans (b _)⟩

end DifferentialTopology.Handles

end

end

end OAI
