module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Approximation

/-!
# Topological closure of an algebraically closed field
-/

namespace OAI.Analysis.Langlands
open Polynomial

public lemma algClosedSubfield_iff {K : Type*} [Field K] [IsAlgClosed K] (S : Subfield K) :
    IsAlgClosed S ↔ ∀ x : K, IsAlgebraic S x → x ∈ S := by
  rw [← IsAlgClosed.algebraicClosure_eq_bot_iff S K, ← le_bot_iff]
  exact forall_congr' fun x => by
    rw [mem_algebraicClosure_iff, IntermediateField.mem_bot]
    exact imp_congr_right fun _ =>
      ⟨by rintro ⟨y,rfl⟩; exact y.2, fun h => ⟨⟨x,h⟩, rfl⟩⟩

variable {K : Type*} [NormedField K] [IsAlgClosed K]

public lemma isAlgClosed_topologicalClosure (S : Subfield K) [IsAlgClosed S] :
    IsAlgClosed S.topologicalClosure := by
  let D := S.topologicalClosure
  let : Algebra S D := (Subfield.inclusion S.le_topologicalClosure).toAlgebra
  have hd : DenseRange (algebraMap S D) := by
    rw [Metric.denseRange_iff]
    intro x ε hε
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp
      (show x.val ∈ closure (S : Set K) from x.2) ε hε
    exact ⟨⟨y,hy⟩, hxy⟩
  apply (algClosedSubfield_iff D).mpr
  intro x hx
  let f := minpoly D x
  have hf : f.Monic := minpoly.monic hx.isIntegral
  have hn : 0 < (f.natDegree : ℝ) := Nat.cast_pos.mpr (minpoly.natDegree_pos hx.isIntegral)
  change x ∈ closure (S : Set K)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := (ε / max ‖x‖ 1) ^ (f.natDegree : ℝ) / (f.natDegree + 1)
  have hm : 0 < max ‖x‖ 1 := lt_max_of_lt_right zero_lt_one
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨g,hg,hdeg,hc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hf hδ
  have hck (i : ℕ) :
      ‖(g.map (algebraMap S K)).coeff i - (f.map (algebraMap D K)).coeff i‖ < δ := by
    simp only [coeff_map] at hc ⊢
    exact hc i
  obtain ⟨y,hy,hxy⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hδ (a := x)
    (by rw [eval_map_algebraMap]; exact minpoly.aeval ..) (hf.map _) (hg.map _)
    (by rw [natDegree_map, natDegree_map, hdeg]) hck (IsAlgClosed.splits _)
  have hgy : aeval y g = 0 :=
    (eval_map_algebraMap ..).symm.trans (isRoot_of_mem_roots hy)
  refine ⟨y, (algClosedSubfield_iff S).mp inferInstance y ⟨g,hg.ne_zero,hgy⟩, ?_⟩
  rw [dist_eq_norm]
  dsimp only [δ] at hxy
  rwa [natDegree_map, mul_div_cancel₀ _ (by positivity),
    Real.rpow_rpow_inv (by positivity) hn.ne', div_mul_cancel₀ _ hm.ne'] at hxy

end OAI.Analysis.Langlands
