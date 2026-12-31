module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.SpCylAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

/-!
# Specialization and masking in the return-germ window

Transport through representatives by the germ rank API. Masking a cylinder
by specialization in the other factor costs the predicted factor of length,
by the evaluated local laws.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}

open ReturnGerm

public theorem GermSpecAPI.of_cylinder [GermCylinderAPI] [EvalRank] : GermSpecAPI where
  rk_sp := by
    intro R P γ hg A b X
    refine tendsto_nhds_unique ((γ.depthValid A b).tendsto_rk _)
      (((γ.tendsto_rk X).const_mul _).congr' ?_)
    filter_upwards [hg.eventually_spec] with i hi
    change max b 0 * rk (X i) =
      i.2.evaluation.len ((P.spec i.2.1).sp _ _ A (X i)).obj / _
    rw [i.2.evaluation.len_sp, depth_width, mul_right_comm, mul_div_cancel_right₀ _
      (deltaPrime_positive _).ne']
    rfl
  specialize_le := by
    intro R P γ hg A b X Y h
    apply (γ.depthValid A b).cutOf_le
    filter_upwards [hg.eventually_spec, h] with i hi h
    exact (P.spec _).sp_mono _ _ _ h
  forward_sp_le := by
    intro R P γ hg A B b f X
    rw [ReturnGerm.forward, specialize,
      (γ.depthValid A b).push_cutOf (γ.depthValid B b)]
    apply (γ.depthValid B b).cutOf_le
    filter_upwards [hg.eventually_spec] with i hi
    exact (P.spec _).push_sp_le _ _ A B f le_rfl
  project_sp := by
    intro R P γ hg A b c hc X
    rcases le_total c 0 with h|h
    · exact (γ.subsingleton_cut A h).elim ..
    rw [specialize, γ.project_cutOf]
    apply (γ.depthValid A c).cutOf_eq
    filter_upwards [hg.eventually_spec] with i hi
    exact (P.spec _).slide_suffix_push_sp (depthLo_anti _ hc) (depthLo_nonpos _ h) _ _
  left_sp := by
    intro R P γ hg A B b X
    rw [specialize, γ.left_cutOf]
    apply (γ.depthValid (A.tensor B) b).cutOf_eq
    filter_upwards [hg.eventually_spec] with i hi
    rw [← Sb.tensor_top]
    exact ((P.spec _).sp_lft _ _ _ _ _).symm
  right_sp := by
    intro R P γ hg A B b X
    rw [specialize, γ.right_cutOf]
    apply (γ.depthValid (A.tensor B) b).cutOf_eq
    filter_upwards [hg.eventually_spec] with i hi
    rw [← Sb.top_tensor]
    exact ((P.spec _).sp_rgt _ _ _ _ _).symm

section

variable [GermSpecAPI] (hg : γ.Good) (A B : R.Bundle) (b : ℝ)
include hg

private lemma sp_sup_of_inf (U V : PIndex P → A.Cut)
    (h : γ.specialize A b (U ⊓ V) = γ.specialize A b U ⊓ γ.specialize A b V) :
    γ.specialize A b (U ⊔ V) = γ.specialize A b U ⊔ γ.specialize A b V := by
  symm
  apply eq_of_le_of_rk_ge
  · exact sup_le (hg.specialize_le _ _ (.of_forall fun _ => le_sup_left))
      (hg.specialize_le _ _ (.of_forall fun _ => le_sup_right))
  · apply le_of_eq
    rw [← add_left_inj (rk (γ.specialize A b U ⊓ γ.specialize A b V)),
      rk_sup_add_rk_inf, ← h]
    simp only [hg.rk_sp, ← mul_add]
    congr 1
    exact tendsto_nhds_unique ((γ.tendsto_rk (U ⊔ V)).add (γ.tendsto_rk (U ⊓ V)))
      (((γ.tendsto_rk U).add (γ.tendsto_rk V)).congr fun i => (rk_sup_add_rk_inf ..).symm)

private lemma sp_tensor_aux (X : PIndex P → A.Cut) (Y : PIndex P → B.Cut) :
    γ.specialize (A.tensor B) b (fun i => (tRight B.gen).sub (X i) ⊓ (tLeft A.gen).sub (Y i)) =
      γ.left A B b (γ.specialize A b X) ⊓ γ.right A B b (γ.specialize B b Y) := by
  unfold specialize
  rw [γ.left_cutOf, γ.right_cutOf, ← γ.cutOf_inf]
  apply (γ.depthValid _ _).cutOf_eq
  filter_upwards [hg.eventually_spec] with i hi
  rw [← Sb.tensor_eq_inf]
  exact (P.spec _).sp_tensor _ _ _ _ _ _

end

public theorem GermMaskAPI.of_spec [SpCylAPI] [GermSpecAPI] : GermMaskAPI where
  sp_tensor := sp_tensor_aux
  sp_boxPlus := by
    intro R P γ hg A B b X Y
    rw [hg.left_sp, hg.right_sp]
    apply sp_sup_of_inf hg
    rw [← hg.left_sp, ← hg.right_sp]
    exact sp_tensor_aux hg ..
  rk_inf_left := by
    intro R P γ hg A B b X Y
    obtain ⟨V,rfl⟩ := γ.surjective_cutOf Y
    rw [inf_comm, specialize, γ.left_cutOf, γ.right_cutOf, ← γ.cutOf_inf, mul_comm]
    refine tendsto_nhds_unique ((γ.depthValid _ _).tendsto_rk _)
      (((γ.tendsto_rk X).mul ((γ.depthValid _ _).tendsto_rk V)).congr' ?_)
    filter_upwards [hg.eventually_spec] with i hi
    rw [PPoint.scaledLen, PPoint.scaledLen, ← mul_div_assoc]
    congr 1
    exact ((SpCylAPI.family (P.spec _) _ _ A B).left.len_inf _ _ _).symm
  rk_inf_right := by
    intro R P γ hg A B b Y X
    obtain ⟨V,rfl⟩ := γ.surjective_cutOf Y
    rw [inf_comm, specialize, γ.right_cutOf, γ.left_cutOf, ← γ.cutOf_inf, mul_comm]
    refine tendsto_nhds_unique ((γ.depthValid _ _).tendsto_rk _)
      (((γ.tendsto_rk X).mul ((γ.depthValid _ _).tendsto_rk V)).congr' ?_)
    filter_upwards [hg.eventually_spec] with i hi
    rw [PPoint.scaledLen, PPoint.scaledLen, ← mul_div_assoc]
    congr 1
    exact ((SpCylAPI.family (P.spec _) _ _ B A).right.len_inf _ _ _).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
