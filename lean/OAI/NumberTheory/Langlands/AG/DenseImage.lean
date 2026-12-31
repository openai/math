module

public import OAI.NumberTheory.Langlands.AG.Immersion
public import OAI.NumberTheory.Langlands.AG.MorphismsRed
public import OAI.NumberTheory.Langlands.AG.Finite

import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Reduced image and its restriction to opens -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}

lemma exists_dense_image [IsScheme X] (hw : Reduced W) (a : W ⟶ X) :
    ∃ (Y : Space k) (j : W ⟶ Y) (i : Y ⟶ X),
    j ≫ i = a ∧ DenseRange (ptMap j) ∧ Reduced Y ∧ ClosedImm i := by
  have hc := closedImm_red (X := X) (S := closure (Set.range (ptMap a))) isClosed_closure
  obtain ⟨j,e⟩ := hw.exists_red_lift a subset_closure
  refine ⟨_,j,_,e,?_,reduced_red _,hc⟩
  intro p
  rw [hc.pt.isEmbedding.closure_eq_preimage_closure_image,
      ← Set.range_comp, ← ptMap_comp', e, Set.mem_preimage]
  exact (range_red _).le ⟨p,rfl⟩

lemma OpenImm.of_denseRange_comp {i : Y ⟶ X} (hi : OpenImm i) (j : W ⟶ Y)
    (h : DenseRange (ptMap (j ≫ i))) :
    DenseRange (ptMap j) := by
  intro p
  rw [hi.pt.isEmbedding.closure_eq_preimage_closure_image,
      ← Set.range_comp, ← ptMap_comp']
  exact h _

lemma Immersion.isPullback_dense {j : W ⟶ Y} (hi : Immersion j)
    (hd : DenseRange (ptMap j)) (hr : Reduced Y) {f : Y ⟶ X} (hs : Separated f)
    {i : Z ⟶ X} (ho : OpenImm i) {g : W ⟶ Z} (hp : Proper g)
    (e : j ≫ f = g ≫ i) : IsPullback j g f i := by
  let l := pb.lift j g e
  have hv : OpenImm (pb.fst f i) := ho.pb_fst _
  have hm : Immersion l := .of_comp (by simpa [l]) hv.separated
  have hl : Proper l := .of_comp (by simpa [l]) (hs.pb_snd i)
  have hc := hl.universallyClosed.isClosed_range
  have hld := hv.of_denseRange_comp l (by simpa [l])
  have := (hm.closedImm hc).isIso_of_reduced (hv.reduced hr) (fun p => hc.closure_subset (hld p))
  have sq : IsPullback l g (pb.snd f i) (𝟙 Z) :=
    .of_horiz_isIso ⟨rfl⟩
  exact sq.paste_horiz (pb.isPullback f i)

/-- Graph-projection lemma: a dense immersion over an open is an isomorphism there. -/
lemma isPullback_dense_id {j : W ⟶ Y} (hd : DenseRange (ptMap j)) (hr : Reduced Y)
    {f : Y ⟶ X} (hs : Separated f) {i : W ⟶ X} (ho : OpenImm i) (e : j ≫ f = i) :
    IsPullback j (𝟙 W) f i :=
  (Immersion.of_comp (by rw [e]; exact ho.immersion) hs).isPullback_dense hd hr hs ho
    (CompStable.id _) e

lemma irreducible_denseRange [IrreducibleSpace W.Pt] {j : W ⟶ Y}
    (hd : DenseRange (ptMap j)) : IrreducibleSpace Y.Pt := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← hd.closure_range, ← Set.image_univ]
  exact ((IrreducibleSpace.isIrreducible_univ W.Pt).image _
    (continuous_ptMap j).continuousOn).closure

end OAI.NumberTheory.Langlands.AG
