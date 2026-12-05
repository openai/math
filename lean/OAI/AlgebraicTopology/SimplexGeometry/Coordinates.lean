/-
Parts adapted from Mathlib.Analysis.Convex.StdSimplex.
Copyright (c) 2019 Alexander Bentkamp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Bentkamp, Yury Kudryashov, Yaël Dillies, Joël Riou
This file was modified.
-/
module

public import Mathlib.Analysis.Convex.StdSimplex

/-! The coordinate realization of a finite real simplex inherits the ambient sup metric.
We use this realization to estimate the diameters of singular simplices under subdivision. -/

@[expose] public noncomputable section
namespace OAI.AlgebraicTopology.SimplexGeometry

def simplexSet (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

variable (I : Type*) [Fintype I]

lemma weights_range : Set.range (fun t : Convexity.StdSimplex ℝ I => (t.weights : I → ℝ)) =
    simplexSet I := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  ext
  simp [simplexSet]

lemma convex_simplexSet : Convex ℝ (simplexSet I) := by
  rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ a b ha hb hab
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)), by
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, ex, ey] using hab⟩

lemma bounded_simplexSet : Bornology.IsBounded (simplexSet I) := by
  rw [← weights_range]
  exact Convexity.StdSimplex.isBounded_range_toFun_comp_weights I

instance : CompactSpace (simplexSet I) := by
  rw [← weights_range, ← isCompact_iff_compactSpace]
  exact isCompact_range (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ I).continuous

variable {I} {J K : Type*} [Fintype J] [Fintype K]

lemma diam_simplexSet_le : Metric.diam (simplexSet I) ≤ 1 := by
  rw [← weights_range]
  exact Convexity.StdSimplex.diam_range_toFun_comp_weights_subset_closedBall I

namespace simplexSet

instance : FunLike (simplexSet I) I ℝ where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

@[simp] lemma zero_le (x : simplexSet I) (i : I) : 0 ≤ x i := x.prop.1 i

@[simp] lemma sum_eq_one (x : simplexSet I) : ∑ i, x i = 1 := x.prop.2

@[simp] lemma le_one (x : simplexSet I) (i : I) : x i ≤ 1 := by
  rw [← sum_eq_one x]
  exact Finset.single_le_sum (fun j _ => zero_le x j) (Finset.mem_univ i)

instance : IsEmpty (simplexSet (Fin 0)) := ⟨by rintro ⟨x, _, h⟩; simp at h⟩

instance : Subsingleton (simplexSet (Fin 1)) where
  allEq x y := by
    apply Subtype.ext
    funext i
    have h := x.prop.2.trans y.prop.2.symm
    simpa [Fin.eq_zero i] using h

abbrev vertex [DecidableEq I] (i : I) : simplexSet I :=
  ⟨Pi.single i 1, by simp [simplexSet, Pi.single_apply]; intro j; split <;> simp⟩

@[simp] lemma vertex_coe [DecidableEq I] (i : I) : ⇑(vertex i) = Pi.single i 1 := rfl

def barycenter [Nonempty I] : simplexSet I :=
  ⟨fun _ => (Fintype.card I : ℝ)⁻¹, by simp [simplexSet]⟩

instance [Nonempty I] : Nonempty (simplexSet I) := ⟨barycenter⟩

def map (f : I → J) (x : simplexSet I) : simplexSet J :=
  ⟨FunOnFinite.linearMap ℝ ℝ f x, by
    classical
    constructor
    · intro j
      rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_nonneg fun i _ => zero_le x i
    · simp only [FunOnFinite.linearMap_apply_apply]
      exact (Finset.sum_fiberwise Finset.univ f x).trans (sum_eq_one x)⟩

@[simp] lemma map_coe (f : I → J) (x : simplexSet I) :
    ⇑(map f x) = FunOnFinite.linearMap ℝ ℝ f x := rfl

@[simp] lemma map_id_apply (x : simplexSet I) : map id x = x := by
  apply DFunLike.coe_injective
  simp

lemma map_comp_apply (f : I → J) (g : J → K) (x : simplexSet I) :
    map g (map f x) = map (g ∘ f) x := by
  apply DFunLike.coe_injective
  simp [FunOnFinite.linearMap_comp]

@[simp] lemma map_vertex [DecidableEq I] [DecidableEq J] (f : I → J) (i : I) :
    map f (vertex i) = vertex (f i) := by
  apply DFunLike.coe_injective
  simp

lemma continuous_map (f : I → J) : Continuous (map f) :=
  Continuous.subtype_mk ((FunOnFinite.continuous_linearMap ℝ ℝ f).comp continuous_subtype_val) _

end simplexSet

def simplexSetHomeomorphUnitInterval : simplexSet (Fin 2) ≃ₜ unitInterval where
  toFun x := ⟨x 1, simplexSet.zero_le x 1, simplexSet.le_one x 1⟩
  invFun x := ⟨![1 - x, x], Fin.forall_fin_two.2 ⟨sub_nonneg.2 x.prop.2, x.prop.1⟩, by simp⟩
  left_inv x := Subtype.ext <| funext <| Fin.forall_fin_two.2 <| by
    change 1 - x.val 1 = x.val 0 ∧ x.val 1 = x.val 1
    simp [← (show x.val 0 + x.val 1 = 1 by simpa using x.prop.2)]
  continuous_toFun := .subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _
  continuous_invFun := .subtype_mk (continuous_pi <| Fin.forall_fin_two.2
    ⟨continuous_const.sub continuous_subtype_val, continuous_subtype_val⟩) _

@[simp] lemma line_zero : simplexSetHomeomorphUnitInterval (simplexSet.vertex 0) = 0 := rfl
@[simp] lemma line_one : simplexSetHomeomorphUnitInterval (simplexSet.vertex 1) = 1 := rfl

end OAI.AlgebraicTopology.SimplexGeometry
