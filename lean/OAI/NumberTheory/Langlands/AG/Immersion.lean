module

public import OAI.NumberTheory.Langlands.AG.ImageCover
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Immersions
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {W X Y Z : Space k}
  {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ClosedImm.immersion (h : ClosedImm f) : Immersion f :=
  ⟨Y, f, _, h, .of_isIso (𝟙 _), Category.comp_id _⟩

lemma OpenImm.immersion (h : OpenImm f) : Immersion f :=
  ⟨X, _, f, .of_isIso (𝟙 _), h, Category.id_comp _⟩

lemma Immersion.mono (h : Immersion f) : Mono f := by
  obtain ⟨_, _, _, hi, hj, rfl⟩ := h
  have := hi.mono
  have := hj.mono
  infer_instance

lemma Immersion.representable (h : Immersion f) : Representable f := by
  obtain ⟨_, _, _, hi, hj, rfl⟩ := h
  exact hi.representable.comp hj.representable

lemma Immersion.separated (h : Immersion f) : Separated f :=
  have := h.mono
  .of_mono _

lemma Immersion.pt (h : Immersion f) : Topology.IsEmbedding (ptMap f) := by
  obtain ⟨_, _, _, hi, hj, rfl⟩ := h
  rw [ptMap_comp']
  exact hj.pt.isEmbedding.comp hi.pt.isEmbedding

namespace Immersion

lemma base (h : Immersion f) {j : Z ⟶ Y} {u : W ⟶ X} {b : W ⟶ Z}
    (sq : IsPullback u b f j) : Immersion b := by
  obtain ⟨_, _, a, hi, ha, rfl⟩ := h
  exact ⟨_, _, _, hi.base (sq.of_bot' (pb.isPullback a j)), ha.pb_snd j,
    (pb.isPullback a j).lift_snd ..⟩

instance : BaseStable (k := k) Immersion where
  base h sq := h.base sq

lemma pb_fst (h : Immersion f) (j : Z ⟶ Y) : Immersion (pb.fst j f) :=
  h.base (pb.isPullback _ _).flip

lemma pb_snd (h : Immersion f) (j : Z ⟶ Y) : Immersion (pb.snd f j) :=
  h.base (pb.isPullback _ _)

lemma comp (hf : Immersion f) (hg : Immersion g) : Immersion (f ≫ g) := by
  obtain ⟨_, i, j, hi, hj, rfl⟩ := hf
  obtain ⟨U, hU, hr⟩ := hg.pt.isInducing.isOpen_iff.mp hj.isOpen
  obtain ⟨b, sq⟩ := hj.exists_isPullback (f := g) (openImm_onSet hU) (by rw [range_ptMap_onSet, hr])
  obtain ⟨_, i', j', hi', hj', e⟩ := hg.base sq
  exact ⟨_, _, _, hi.comp hi', hj'.comp (openImm_onSet hU),
    by rw [Category.assoc, ← Category.assoc i', e, ← sq.w, Category.assoc]⟩

lemma of_isIso (f : X ⟶ Y) [IsIso f] : Immersion f :=
  (OpenImm.of_isIso f).immersion

instance : CompStable (k := k) Immersion where
  id _ := of_isIso _
  comp := comp

lemma of_comp (h : Immersion (f ≫ g)) (hg : Separated g) : Immersion f :=
  Diag.cancel Immersion h hg.diagonal.immersion

lemma of_comp_diag (h : Immersion (f ≫ g)) (hg : Immersion (diagonal g)) : Immersion f :=
  Diag.cancel Immersion h hg

end Immersion

end OAI.NumberTheory.Langlands.AG

/-! ## Locality on the target around image points
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Immersion

open Langlands

open Space

variable {k : Type} [CommRing k] {X Y : Space k} {f : X ⟶ Y}

lemma exists_open (h : Immersion f) :
    ∃ (U : Space k) (j : U ⟶ Y), OpenImm j ∧
      Set.range (ptMap f) ⊆ Set.range (ptMap j) ∧ ClosedImm (pb.snd f j) := by
  obtain ⟨_, i, j, hi, hj, rfl⟩ := h
  have := hj.mono
  have sq : IsPullback (𝟙 _) i (i ≫ j) j := .of_horiz_isIso_mono ⟨Category.id_comp _⟩
  refine ⟨_, j, hj, ?_,
    BaseStable.factor ClosedImm sq hi (pb.isPullback _ _) _ (Category.id_comp j)⟩
  rintro _ ⟨p, rfl⟩
  exact ⟨_, (ptMap_comp _ _ _).symm⟩

variable [TargetLocal (k := k) ClosedImm]

lemma of_closedImm_at (hz : RelZariski f)
    (h : ∀ p : X.Pt, ∃ (U : Space k) (j : U ⟶ Y), OpenImm j ∧
      ptMap f p ∈ Set.range (ptMap j) ∧ ClosedImm (pb.snd f j)) : Immersion f := by
  obtain ⟨_, i, j, hj, e, hi⟩ := TargetLocal.factor_image ClosedImm hz h
  exact ⟨_, i, j, hi, hj, e⟩

lemma of_open_at (hz : RelZariski f)
    (h : ∀ p : X.Pt, ∃ (U : Space k) (j : U ⟶ Y), OpenImm j ∧
      ptMap f p ∈ Set.range (ptMap j) ∧ Immersion (pb.snd f j)) : Immersion f := by
  refine of_closedImm_at hz fun p => ?_
  obtain ⟨_, j, hj, hp, hi⟩ := h p
  obtain ⟨_, a, ha, hr, hc⟩ := hi.exists_open
  refine ⟨_, a ≫ j, ha.comp hj, ?_, ?_⟩
  · have : p ∈ Set.range (ptMap (pb.fst f j)) := by
      rw [(pb.isPullback _ _).range_ptMap]; exact hp
    obtain ⟨p, rfl⟩ := this
    obtain ⟨q, hq⟩ := hr ⟨p, rfl⟩
    exact ⟨q, by rw [ptMap_comp, hq, (pb.isPullback _ _).pt_comm]⟩
  · exact BaseStable.factor ClosedImm
      ((pb.isPullback _ _).paste_horiz (pb.isPullback f j))
      hc (pb.isPullback _ _) _ (Category.id_comp _)

lemma closedImm (h : Immersion f) (hr : IsClosed (Set.range (ptMap f))) : ClosedImm f := by
  obtain ⟨_, j, hj, hs, hc⟩ := h.exists_open
  apply TargetLocal.of_image_closed ClosedImm id h.representable.relZariski hr
  exact fun p => ⟨_, j, hj, hs ⟨p, rfl⟩, hc⟩

end OAI.NumberTheory.Langlands.AG.Immersion
