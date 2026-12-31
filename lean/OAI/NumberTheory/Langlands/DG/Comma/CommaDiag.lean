module

public import OAI.NumberTheory.Langlands.DG.Comma
public import OAI.NumberTheory.Langlands.DG.SwapDiag
public import OAI.NumberTheory.Langlands.DG.EdgeRead
import OAI.NumberTheory.Langlands.DG.IsComma.CommaTransport
import OAI.NumberTheory.Langlands.DG.Strict.PostMapBijective
import OAI.NumberTheory.Langlands.DG.DGShrink

/-!
# Comma axioms on diagrams

View a diagram of comma objects as an arrow between diagrams in the
collage category. Via swap this view is fully faithful, with image
characterized just by endpoint restrictions. Fold to transport the
edge to the target.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Comma

open CategoryTheory Strict

-- The projections here transport through multiple reindexings of dg
-- categories. Unfolding declared constants earlier reduces elaboration cost.
set_option backward.isDefEq.lazyProjDelta false

universe u v w w'

variable {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}}
    (F : Strict C E) (G : Strict D E) (K : Shape)

/-- View as arrow in the diagrams in the collage. -/
@[expose] def view : Strict (K ⤇ comma F G) (arrow ⤇ K ⤇ Collage.cat F G) :=
  (swapDiag K arrow _).comp ((inc F G).post K)

lemma view_left : (vert _ false).comp (view F G K) =
    ((Collage.left F G).post K).comp ((p F G).post K) := by
  rw [view, ← comp_assoc, vert_swap, ← comp_post, vert₁, comp_post]

lemma view_right : (vert _ true).comp (view F G K) =
    ((Collage.right F G).post K).comp ((q F G).post K) := by
  rw [view, ← comp_assoc, vert_swap, ← comp_post, vert₂, comp_post]

lemma view_vert (i : K.Obj) :
    ((vert _ i).post arrow).comp (view F G K) =
      (inc F G).comp (vert _ i) := by
  rw [view, ← comp_assoc, post_vert_swap, vert_post]

private lemma factor {M : DGCat} {U : Type*} (e : U → Diag arrow M)
    (a : Diag arrow (K ⤇ M))
    (r : ∀ i, ∃ x, e x = ((vert M i).post arrow).obj a) :
    ∃ z, ((swapDiag K arrow M).comp (((arrow ⤇ M).reindexι e).post K)).obj z = a := by
  have w i : ((swapDiag arrow K M).obj a).ob i = ((vert M i).post arrow).obj a := by
    rw [← vert_swap, comp_obj]; rfl
  obtain ⟨z,hz⟩ := Diag.factor_reindex e ((swapDiag arrow K M).obj a)
    (fun i => by rw [w]; exact r i)
  exact ⟨z, by rw [comp_obj, hz, ← comp_obj, swapDiag_swapDiag]; rfl⟩

lemma view_range (X : Diag K C) (Y : Diag K D)
    (f : ((Collage.left F G).post K).obj X ⟶ ((Collage.right F G).post K).obj Y) :
    ∃ z, (view F G K).obj z = arrow.mk f := by
  rw [view, inc]
  exact factor K _ _ (fun i => pack_range F G _ (X.ob i) (Y.ob i) rfl rfl)

lemma view_ff : (view F G K).h.Full ∧ (view F G K).h.Faithful := by
  have : (swapDiag K arrow (Collage.cat F G)).h.IsEquivalence :=
    .mk' (swapDiag arrow K _).h
      (eqToIso (by rw [← comp_h, swapDiag_swapDiag, id_h]))
      (eqToIso (by rw [← comp_h, swapDiag_swapDiag, id_h]))
  have h := (inc F G).post_qff_of_bijective K fun _ _ => Function.bijective_id
  have := h.full
  have := h.faithful
  rw [view, comp_h]
  exact ⟨inferInstance,inferInstance⟩

/-- Fold the arrow to land in E. -/
@[expose] def edgeDiagram : Strict (K ⤇ comma F G) (arrow ⤇ K ⤇ E) :=
  (((Collage.fold F G).post K).post arrow).comp (view F G K)

private abbrev Edges :=
  ∀ X, (F.post K).obj (((p F G).post K).obj X) ⟶ (G.post K).obj (((q F G).post K).obj X)

private theorem spec :
    ∃ b : Edges F G K, IsComma (F.post K) (G.post K) ((p F G).post K) ((q F G).post K) b ∧
      ∀ X, ReadsEdge ((edgeDiagram F G K).obj X) (b X) := by
  obtain ⟨a,h⟩ := EdgeRead.exists_edge _ _ _ (view_left F G K) (view_right F G K)
  obtain ⟨_,_⟩ := view_ff F G K
  have l := (Collage.left F G).post_qff_of_bijective K fun _ _ => Function.bijective_id
  have r := (Collage.right F G).post_qff_of_bijective K fun _ _ => Function.bijective_id
  have := l.full
  have := l.faithful
  have := r.full
  have := r.faithful
  have m := IsComma.of_embedded _ h (view_range F G K)
  have L : ((Collage.fold F G).post K).comp ((Collage.left F G).post K) = F.post K := by
    rw [← comp_post, Collage.fold_left]
  have R : ((Collage.fold F G).post K).comp ((Collage.right F G).post K) = G.post K := by
    rw [← comp_post, Collage.fold_right]
  exact m.change_read ((Collage.fold F G).post K) _ h.reads
    (fun _ _ => post_h_bijective _ _ _ fun _ _ => Function.bijective_id) L R

/-- The edge realized on a diagram. -/
def arrPost (X : Diag K (comma F G)) :
    (F.post K).obj (((p F G).post K).obj X) ⟶ (G.post K).obj (((q F G).post K).obj X) :=
  (spec F G K).choose X

theorem isComma_post :
    IsComma (F.post K) (G.post K) ((p F G).post K) ((q F G).post K) (arrPost F G K) :=
  (spec F G K).choose_spec.1

lemma reads_arrPost (X) : ReadsEdge ((edgeDiagram F G K).obj X) (arrPost F G K X) :=
  (spec F G K).choose_spec.2 X

lemma edge_vert (i : K.Obj) :
    ((vert _ i).post arrow).comp (edgeDiagram F G K) =
      ((Collage.fold F G).post arrow).comp ((inc F G).comp (vert _ i)) := by
  rw [edgeDiagram, ← comp_assoc, ← comp_post, vert_post, comp_post, comp_assoc, view_vert]

lemma reads_arr (X) :
    ReadsEdge (((Collage.fold F G).post arrow).obj ((inc F G).obj X)) (arr F G X) := by
  refine ⟨rfl,rfl,heq_of_eq ?_⟩
  exact ((Collage.fold F G).post_arm _ arrow.arrow_gen).trans (by
    change (Collage.fold F G).h.map (pack F G X).arr = (arr F G X)
    rfl)

lemma atV_arrPost (X) (i : K.Obj) :
    atV (arrPost F G K X) i = arr F G (X.ob i) := by
  apply ((reads_arrPost F G K X).map (vert E i)).eq
  rw [← comp_obj, edge_vert]
  exact reads_arr F G _

lemma edge_pull {L : Shape} (r : K.Hom L) :
    (edgeDiagram F G K).comp (r.pull _) =
      ((r.pull E).post arrow).comp (edgeDiagram F G L) := by
  have v : (view F G K).comp (r.pull _) = ((r.pull _).post arrow).comp (view F G L) := by
    rw [view, comp_assoc, post_pull, ← comp_assoc, swap_pull_left, comp_assoc]; rfl
  rw [edgeDiagram, comp_assoc, v, ← comp_assoc, ← comp_post, post_pull, comp_post, comp_assoc]
  rfl

private lemma same {M : DGCat} {a b : Diag arrow M} {x y x' y'} {f : x ⟶ y} {g : x' ⟶ y'}
    (l : ReadsEdge a f) (r : ReadsEdge b g) (e : a = b) : f ≍ g := by
  cases e; exact l.heq.symm.trans r.heq

lemma pull_arrPost {L : Shape} (r : K.Hom L) (X) :
    arrPost F G K ((r.pull _).obj X) ≍ (r.pull _).h.map (arrPost F G L X) := by
  exact same (reads_arrPost F G K ((r.pull _).obj X)) ((reads_arrPost F G L X).map (r.pull E))
    (by rw [← comp_obj, edge_pull]; rfl)

end OAI.NumberTheory.Langlands.DG.Comma
