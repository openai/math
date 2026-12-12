module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VChart
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Adapted frames via spanning sets
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator
open Spec
variable {n : Type} [DecidableEq n] [Fintype n] {p : n → ℤ} {A B : Mat n}
open IteratedPeriods (standardFiltration)

-- As in `entered` in OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedLift.Standard.
lemma std_col (u : IsUnit A) (p : n → ℤ) (i : n) :
    A.col i ∈ push A (standardFiltration p) (p i) := by
  rw [← mulVec_single_one, mulVec_mem_push_iff u]
  exact OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.single_mem_standardFiltration i le_rfl

lemma std_col_eq (u : IsUnit A) (v : IsUnit B)
    (h : ∀ i, B.col i ∈ push A (standardFiltration p) (p i)) :
    push B (standardFiltration p) = push A (standardFiltration p) := by
  refine push_eq_of_maps v (fun _ => (finrank_push u _ _).le) (fun r x hx => ?_)
  rw [Matrix.mulVec_eq_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases e : p i < r
  · simp [hx i e]
  rw [op_smul_eq_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨w,hw,eq⟩ := h i
  exact ⟨w, fun k hk => hw k (hk.trans_le (not_lt.mp e)),eq⟩

lemma std_choose (u : IsUnit A) {K : n → Type} (f : (i : n) → K i → n → ℂ)
    (h : ∀ i, Submodule.span ℂ (range (f i)) = push A (standardFiltration p) (p i)) :
    ∃ k : ∀ i, K i, IsUnit (Matrix.of (fun i => f i (k i)))ᵀ := by
  let S i := push A (standardFiltration p) (p i)
  let g {i} (k : K i) : S i :=
    ⟨f i k, (h i).le (Submodule.subset_span (mem_range_self k))⟩
  have t i : Submodule.span ℂ (range (@g i)) = ⊤ := by
    apply Submodule.map_injective_of_injective (S i).subtype_injective
    rw [Submodule.map_subtype_top,Submodule.map_span,← range_comp]
    exact h i
  let D := detRowAlternating.toMultilinearMap.compLinearMap (fun i => (S i).subtype)
  simp only [isUnit_iff_isUnit_det,det_transpose,isUnit_iff_ne_zero]
  by_contra! c
  have e : D = 0 := MultilinearMap.ext_of_span_eq_top t c
  have z : Aᵀ.det = 0 :=
    congrArg (fun d => d (fun i => (⟨A.col i,std_col u p i⟩ : S i))) e
  rw [det_transpose] at z
  exact ((isUnit_iff_isUnit_det _).mp u).ne_zero z

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
