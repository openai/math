module

public import OAI.NumberTheory.Langlands.AG.ChartBuild.ChartedBuild
public import OAI.NumberTheory.Langlands.AG.ChartBuild.Sheaf
public import OAI.NumberTheory.Langlands.StalkSmooth
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed
public import OAI.NumberTheory.Langlands.AG.Cartesian

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.ChartBuild
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k}

abbrev ClosedRed (k : Type) [Field k] : Prop :=
  ∀ {X : Space k} [IsScheme X] {S : Set X.Pt}, IsClosed S → ClosedImm (X.red S).ι

lemma pbRed {f : X ⟶ Y} (hf : Etale f) (S : Set Y.Pt) :
    ∃ a, IsPullback (X.red (ptMap f ⁻¹' S)).ι a f (Y.red S).ι := by
  have h : X.red (ptMap f ⁻¹' S) = (Y.red S).preimage f :=
    Subsp.ext fun _ x => Smooth.red_iff hf.smooth x S
  rw [h]
  exact ⟨_, Subsp.isPullback_preimage ..⟩

lemma etaleSurj {f : X ⟶ Y} (hf : Etale f) (hs : Function.Surjective (ptMap f)) : FpqcSurj f :=
  have j : FpqcJoint (fun _ : Unit => f) := .of_flat_lfp (fun _ => hf.smooth.flat)
    (fun _ => hf.smooth.locallyFinitePresentation) (fun t => ⟨(), hs t⟩)
  fun _ y => (j y).mono fun _ ⟨_, yy⟩ => yy

lemma closedDesc (H : ClosedRed k) [FpqcSheaf Y] [IsScheme X] {f : X ⟶ Y}
    (hf : Etale f) (hs : Function.Surjective (ptMap f))
    {S : Set Y.Pt} (h : IsClosed S) : ClosedImm (Y.red S).ι := by
  apply FpqcLocal.of_surj _ (relFpqc _) (etaleSurj hf hs)
  obtain ⟨_, sq⟩ := pbRed hf S
  let pb := pb.isPullback (Y.red S).ι f
  rw [← pb.isoIsPullback_hom_snd _ _ sq.flip]
  exact (ClosedImm.of_isIso _).comp (H (h.preimage (continuous_ptMap _)))

lemma redRange {f : X ⟶ Y} (hf : Immersion f) (hx : Reduced X) {S : Set Y.Pt}
    (r : Set.range (ptMap f) = S) : Immersion (Y.red S).ι := by
  have := hf.mono
  obtain ⟨a, ea⟩ := hx.exists_red_lift f r.le
  obtain ⟨b, eb⟩ := hf.exists_lift (reduced_red S) _ (by rw [range_red, r])
  have : IsIso b := ⟨a, by rw [← cancel_mono (Y.red S).ι, Category.assoc, ea, eb, Category.id_comp],
    by rw [← cancel_mono f, Category.assoc, eb, ea, Category.id_comp]⟩
  rw [← eb]
  exact (Immersion.of_isIso b).comp hf

lemma redImmersion (H : ∀ {Z : Set Y.Pt}, IsClosed Z → ClosedImm (Y.red Z).ι)
    {S : Set Y.Pt} (h : IsLocallyClosed S) : Immersion (Y.red S).ι := by
  obtain ⟨U, Z, hu, hz, rfl⟩ := h
  have o := openImm_onSet (hu.preimage (continuous_ptMap (Y.red Z).ι))
  apply redRange (o.immersion.comp (H hz).immersion) (Smooth.reduced o.etale.smooth (reduced_red _))
  rw [ptMap_comp', Set.range_comp, range_ptMap_onSet, Set.image_preimage_eq_inter_range, range_red]

lemma mkCovers [AmpleAPI] [Basics k] (H : ClosedRed k) : Covers k where
  surj := etaleSurj
  root p _ _ _ _ _ _ h := Etale.rootProj p h
  bc p _ _ _ _ _ := fpqc_bc _ _
  redBase := pbRed
  red hx _ h := by
    have := hx.fpqcSheaf
    obtain ⟨_, _, hf, hs⟩ := hx.atlas
    have := scheme hf.domain
    exact redImmersion (closedDesc H hf.etale hs) h

end OAI.NumberTheory.Langlands.AG.ChartBuild
