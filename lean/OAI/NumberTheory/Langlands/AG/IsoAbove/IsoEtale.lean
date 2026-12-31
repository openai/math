module

public import OAI.NumberTheory.Langlands.AG.IsoAbove
public import OAI.NumberTheory.Langlands.AG.SmoothDefs
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Étale tests on an isomorphism locus
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.IsoAbove
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k}
  {f : X ⟶ Y} {s : Set Y.Pt} (h : IsoAbove f s) {u : Z ⟶ X}

include h

lemma cart_comp (hs : Set.range (ptMap (u ≫ f)) ⊆ s) :
    IsPullback u (𝟙 _) f (u ≫ f) := by
  refine .mk' (Category.id_comp _).symm (fun _ _ _ _ e => (cancel_mono _).mp e) ?_
  intro T a b w
  refine ⟨b, ?_, Category.comp_id _⟩
  ext A x
  exact h.unique_app (fun p => hs ⟨point (b.app x) p, rfl⟩) (congrArg (·.app x) w.symm)

lemma etale_comp (ho : IsOpen s) (hu : Etale u) (hs : Set.range (ptMap (u ≫ f)) ⊆ s) :
    Etale (u ≫ f) := by
  let j := (Y.onSet s).ι
  have hj : OpenImm j := openImm_onSet ho
  have t := pb.isPullback f j
  obtain ⟨b,hb⟩ := hj.exists_lift (u ≫ f) (by simpa [j, range_ptMap_onSet])
  obtain ⟨v,hv,hv'⟩ := t.exists_lift u b hb.symm

  let := (hj.pb_fst f).mono
  have tv : IsPullback (𝟙 _) v u (pb.fst _ _) :=
    .of_horiz_isIso_mono ⟨by rw [Category.id_comp,hv]⟩
  let := h.base_isIso t (by simp [j, range_ptMap_onSet])
  rw [← hb, ← hv']
  exact ((hu.base tv).comp (OpenImm.of_isIso _).etale).comp hj.etale

end OAI.NumberTheory.Langlands.AG.IsoAbove
