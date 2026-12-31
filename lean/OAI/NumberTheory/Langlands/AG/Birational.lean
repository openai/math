module

public import OAI.NumberTheory.Langlands.AG.NormalExtension
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Normalization

Here this refers to the usual notion for reduced spaces, integral and
birational from a normal space, with birational requiring dense open.
It applies to (possibly nonreduced) generically normal targets as well.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z W : Space k} {f : X ⟶ Y}

def IsBirational (f : X ⟶ Y) : Prop :=
  ∃ s : Set Y.Pt, IsOpen s ∧ Dense s ∧ IsoAbove f s ∧ Dense (ptMap f ⁻¹' s)

structure IsNormalization (f : X ⟶ Y) : Prop where
  normal : NormalP X
  integral : IntegralMap f
  birational : IsBirational f

lemma IsBirational.denseRange (h : IsBirational f) : DenseRange (ptMap f) := by
  obtain ⟨s, -, hd, hi, -⟩ := h
  refine hd.mono ?_
  intro p
  induction p using Pt.inductionField with
  | point A y =>
    intro hy
    obtain ⟨x, rfl, -⟩ := hi y (fun q => by rwa [Subsingleton.elim q ⊥])
    exact ⟨point x ⊥, rfl⟩

lemma IsBirational.surjective (h : IsBirational f) (hc : UniversallyClosed f) :
    Function.Surjective (ptMap f) := by
  intro p
  exact closure_minimal Set.Subset.rfl hc.isClosedMap.isClosed_range (h.denseRange p)


lemma IsBirational.preimage (h : IsBirational f) {t : Set Y.Pt} (ht : Dense t) :
    Dense (ptMap f ⁻¹' t) := by
  obtain ⟨s, hs, -, hi, hd⟩ := h
  let g := (Y.onSet s).ι
  let i := pb.fst f g
  let j := pb.snd f g
  have sq : IsPullback i j f g := pb.isPullback ..
  have hg : Set.range (ptMap g) = s := range_ptMap_onSet s
  have : IsIso j := hi.base_isIso sq hg.le
  have hop : OpenImm (i ≫ f) := by
    rw [sq.w]
    exact (OpenImm.of_isIso j).comp (openImm_onSet hs)
  have hid : DenseRange (ptMap i) := by rwa [DenseRange, sq.range_ptMap, hg]
  refine (hid.dense_image (continuous_ptMap _) ?_).mono (Set.image_preimage_subset ..)
  rw [← Set.preimage_comp, show ptMap f ∘ ptMap i = ptMap (i ≫ f) from (funext (ptMap_comp i f)).symm]
  exact ht.preimage hop.pt.isOpenMap

lemma IsBirational.base (h : IsBirational f)
    {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y} (sq : IsPullback a b f g) (hg : Smooth g) :
    IsBirational b := by
  obtain ⟨s, hs, hd, hi, h⟩ := h
  refine ⟨_, hs.preimage (continuous_ptMap g),
    hd.preimage (hg.flat.isOpenMap hg.locallyFinitePresentation), hi.base sq, ?_⟩
  rw [show ptMap b ⁻¹' ptMap g ⁻¹' s = ptMap a ⁻¹' (ptMap f ⁻¹' s)
    from Set.ext fun p => iff_of_eq (congrArg (· ∈ s) (sq.pt_comm p).symm)]
  have ha := hg.base sq.flip
  exact h.preimage (ha.flat.isOpenMap ha.locallyFinitePresentation)

/-- A birational integral morphism from a reduced space to a normal one is
an isomorphism. -/
lemma IsBirational.isIso (h : IsBirational f) (hf : IntegralMap f)
    (hx : Reduced X) (hy : NormalP Y) : IsIso f := by
  obtain ⟨s, hs, hd, hi, h'⟩ := h
  obtain ⟨g, hg, -⟩ := hf.exists_lift hi hs hy (g := 𝟙 Y) (by
    rwa [show ptMap (𝟙 Y) = id from funext ptMap_id, Set.preimage_id])
  exact ⟨g, hi.lift_unique hf.affine.separated hx h'
    (by rw [Category.assoc, hg, Category.comp_id]) (Category.id_comp _), hg⟩

namespace IsNormalization

lemma surjective (h : IsNormalization f) : Function.Surjective (ptMap f) :=
  h.birational.surjective h.integral.universallyClosed

lemma isIso (h : IsNormalization f) (hn : NormalP Y) : IsIso f :=
  h.birational.isIso h.integral h.normal.reduced hn

lemma base (h : IsNormalization f)
    {a : W ⟶ X} {b : W ⟶ Z} {g : Z ⟶ Y} (sq : IsPullback a b f g) (hg : Smooth g) :
    IsNormalization b :=
  ⟨h.normal.smooth (hg.base sq.flip), h.integral.base sq, h.birational.base sq hg⟩

lemma isoAbove (h : IsNormalization f) {s : Set Y.Pt}
    (hs : IsOpen s) (hn : NormalP (Y.onSet s).space) : IsoAbove f s :=
  IsoAbove.iff_isIso.mpr ((h.base ((Y.onSet s).isPullback_preimage f)
    (openImm_onSet hs).etale.smooth).isIso hn)

lemma exists_lift (h : IsNormalization f) {g : Z ⟶ Y}
    {s : Set Y.Pt} (hs : IsOpen s) (hn : NormalP (Y.onSet s).space)
    (hz : NormalP Z) (hd : Dense (ptMap g ⁻¹' s)) :
    ∃! i, i ≫ f = g :=
  h.integral.exists_lift (h.isoAbove hs hn) hs hz hd

lemma compare (h : IsNormalization f) {g : Z ⟶ Y} (hg : IsNormalization g) :
    ∃! i, i ≫ f = g := by
  obtain ⟨s, hs, hd, hi, -⟩ := h.birational
  exact h.integral.exists_lift hi hs hg.normal (hg.birational.preimage hd)

lemma exists_iso (h : IsNormalization f) {g : Z ⟶ Y} (hg : IsNormalization g) :
    ∃ e : X ≅ Z, e.hom ≫ g = f := by
  obtain ⟨i, hi, -⟩ := hg.compare h
  obtain ⟨j, hj, -⟩ := h.compare hg
  refine ⟨⟨i, j, ?_, ?_⟩, hi⟩
  · exact (h.compare h).unique (show _ ≫ _ = _ from by rw [Category.assoc, hj, hi]) (Category.id_comp _)
  · exact (hg.compare hg).unique (show _ ≫ _ = _ from by rw [Category.assoc, hi, hj]) (Category.id_comp _)


lemma normal_dense (h : IsNormalization f) :
    ∃ s : Set Y.Pt, IsOpen s ∧ Dense s ∧ NormalP (Y.onSet s).space := by
  obtain ⟨s, hs, hd, hi, -⟩ := h.birational
  refine ⟨s, hs, hd, ?_⟩
  have := IsoAbove.iff_isIso.mp hi
  exact NormalP.of_iso (asIso ((Y.onSet s).preimageMap f)).symm
    (h.base ((Y.onSet s).isPullback_preimage f) (openImm_onSet hs).etale.smooth).normal

end IsNormalization

end OAI.NumberTheory.Langlands.AG
