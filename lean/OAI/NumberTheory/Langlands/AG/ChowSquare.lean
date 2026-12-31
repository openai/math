module

public import OAI.NumberTheory.Langlands.AG.Cy.Expected
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Cut calculus on squares
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open Space CycleAPI

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k]
variable {X Y T U : Space k} [Good X] [Good Y] [Good T] [Good U]
variable {i d e : ℤ} {f : Y ⟶ X} {g : T ⟶ X} {a : U ⟶ Y} {b : U ⟶ T}

lemma dimLE_image {s : Set Y.Pt} (h : s ⊆ dimLE Y i) (f : Y ⟶ X) :
    ptMap f '' s ⊆ dimLE X i := by
  rintro _ ⟨y,hy,rfl⟩
  exact (ptMap_le f y).trans (h hy)

namespace Cy

lemma cut_push' (s : IsPullback a b f g) {z : Cy T} {α : Op f}
    (hα : α.HasDegree d) (hg : BProper g) (hz : z ∈ graded T i)
    (l : ptMap b ⁻¹' carrier z ⊆ dimLE U (i-d)) :
    cut α (push g z) = push a (cut (α.base s) z) := by
  apply cut_push s hg hα hz (closedMap hg _ (closed_carrier z))
  · exact supported_mono (Set.subset_preimage_image _ _) (supported_carrier z)
  · rw [← s.pt_image_preimage]
    exact dimLE_image l _

lemma cut_interchange (s : IsPullback a b f g) {z : Cy X} {α : Op f} {β : Op g}
    (hα : α.HasDegree d) (hβ : β.HasDegree e) (hz : z ∈ graded X i)
    (l : ptMap a ⁻¹' ptMap f ⁻¹' carrier z ⊆ dimLE U (i-d-e)) :
    cut (α.base s) (cut β z) = cut (β.base s.flip) (cut α z) := by
  have h : ptMap (a ≫ f) ⁻¹' carrier z ⊆ dimLE U (i-(d+e)) := by
    rw [← sub_sub]
    intro p hp
    apply l
    rw [Set.mem_preimage, Set.mem_preimage, ← ptMap_comp]
    exact hp
  rw [cut_cut rfl hα (hβ.base s.flip) hz h,
    cut_cut s.w.symm hβ (hα.base s) hz ((add_comm d e) ▸ h),
    Op.interchange _ _ (.of_good _) (.of_good _) s rfl]

end Cy

omit [Good X] [Good Y] [ChowBM k] [Biv (Space k)] [CycleAPI k] in
lemma mono_pt_injective (f : Y ⟶ X) [Mono f] : Function.Injective (ptMap f) := by
  have h : IsPullback (𝟙 Y) (𝟙 Y) f f := by
    refine .mk' rfl (fun _ _ _ e _ => (cancel_mono _).mp e) ?_
    intro Z a b e
    exact ⟨a, Category.comp_id _, (Category.comp_id _).trans ((cancel_mono f).mp e)⟩
  intro x y e
  obtain ⟨_,rfl,rfl⟩ := h.exists_pt x y e
  rfl

omit [Good Y] in
lemma BProper.embedding_of_injective (hf : BProper f) (hi : Function.Injective (ptMap f)) :
    Topology.IsClosedEmbedding (ptMap f) :=
  .of_continuous_injective_isClosedMap (continuous_ptMap f) hi (closedMap hf)

omit [Good Y] in
lemma BProper.embedding (hf : BProper f) [Mono f] :
    Topology.IsClosedEmbedding (ptMap f) :=
  hf.embedding_of_injective (mono_pt_injective f)

omit [Good Y] in
lemma BProper.iDim (hf : BProper f) [Mono f] (y : Y.Pt) :
    AG.iDim (ptMap f y) = AG.iDim y :=
  iDim_eq_of_dimCl (dimCl_of_closedEmbedding hf.embedding y)

end OAI.NumberTheory.Langlands.AG
