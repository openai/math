module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.PerformanceOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Designated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.EyeSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Vertical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESESBand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push

/-!
# Arithmetic performances realize designated sequences exactly
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Rect.Backdrop
open Wide

private abbrev ExactOver {R : Type*} [Ring R] (S : Subring R)
    {A B C : Log.Raw R} (i : A ⟶ B) (p : B ⟶ C) : Prop :=
  ∃ t : Splitting i p, t.Over S

namespace ExactOver

section
variable {R : Type*} [Ring R] {S : Subring R} {A B C A' B' C' : Log.Raw R}
  {i : A ⟶ B} {p : B ⟶ C} {i' : A' ⟶ B'} {p' : B' ⟶ C'}
  {a : A ≅ A'} {b : B ≅ B'} {c : C ≅ C'}

private lemma mono {T : Subring R} (s : ExactOver S i p) (st : S ≤ T) : ExactOver T i p :=
  s.imp (fun _ h => h.mono st)

private lemma zero (ha : IsZero A) (hb : IsZero B) (hc : IsZero C) : ExactOver S i p :=
  ⟨⟨0,0,ha.eq_of_src ..,ha.eq_of_src .., hc.eq_of_src .., hb.eq_of_src ..⟩, .mk .zero .zero⟩

private lemma iso (s : ExactOver S i p) (fi : a.hom ≫ i' = i ≫ b.hom)
    (fp : b.hom ≫ p' = p ≫ c.hom)
    (ha : a.hom.over S) (hb : b.hom.over S) (hbi : b.inv.over S) (hc : c.inv.over S) :
    ExactOver S i' p' := by
  obtain ⟨s,h⟩ := s
  refine ⟨⟨b.inv ≫ s.r ≫ a.hom, c.inv ≫ s.s ≫ b.hom, ?_, ?_, ?_, ?_⟩,
    .mk (hbi.comp (h.r.comp ha)) (hc.comp (h.s.comp hb))⟩
  · rw [← cancel_epi a.hom,reassoc_of% fi,fp,s.zero_assoc,comp_zero,zero_comp]
  · rw [← cancel_epi a.hom,reassoc_of% fi,b.hom_inv_id_assoc,s.i_r_assoc,Category.comp_id]
  · rw [Category.assoc,Category.assoc,fp,s.s_p_assoc,c.inv_hom_id]
  · rw [← cancel_epi b.hom,Preadditive.comp_add,Category.assoc,b.hom_inv_id_assoc,
      Category.assoc,fi,reassoc_of% fp,c.hom_inv_id_assoc,← Category.assoc,← Category.assoc p,
      ← Preadditive.add_comp,s.total,Category.id_comp,Category.comp_id]

end

variable {C : Context}

private lemma pay {S : Set ℝ} {A B D : Log.Raw C.R.A}
    {i : A ⟶ B} {p : B ⟶ D} (h : ExactOver (C.inBlock S) i p) :
    ExactOver (C.inBlockQ S) ((payQ C).map i) ((payQ C).map p) := by
  obtain ⟨t,h⟩ := h
  exact ⟨t.map _, .mk (pay_hom h.r) (pay_hom h.s)⟩

private lemma band {R : Type*} [Ring R] {S : Subring R} {V : Type} [Nontrivial V]
    {X Y Z : Wide V (Log.Raw R)} {f : X ⟶ Y} {g : Y ⟶ Z}
    {F : X.Frame} {G : Y.Frame} {H : Z.Frame} (s : ESES f g)
    (hs : ∀ ⦃a⦄ (ha : s.ceil ≤ deg a), (s.split ha).Over S)
    (hg : g.Over S) (hx : F.Over S) (hy : G.Over S) (hz : H.Over S) (v : V) (k l : ℝ) :
    ExactOver S ((f.localMap v).app ((s.first v).refl k) ((s.first v).refl l))
      ((g.localMap v).app ((s.second v).refl k) ((s.second v).refl l)) := by
  have e : ESES.Tame (Log.Raw.supportSys S) (fun _ => 0) (fun _ : Unit => 0) (fun _ => s) :=
    fun _ _ _ _ => ⟨.const .., fun _ ha => Splitting.Tame.of_over (fun _ => hs (ha _))⟩
  have t := e.band (v := fun _ => v) (k := fun _ => k) (l := fun _ => l)
    hx.tame hy.tame hz.tame hg.tame (.const ..) (.const ..) (.const ..)
  exact ⟨s.band F G H v k l, .mk (t.r ()) (t.s ())⟩

end ExactOver

variable {C : Context} (D : Backdrop C) {p : Site} {Y Z W : Primary}
    (y : p.Admits Y) (z : p.Admits Z) (w : p.Admits W)
    {f : Y ⟶ Z} {g : Z ⟶ W} (h : Coeff.Designated f.hom g.hom) {s : p.cfg.Plays}

include h in
private lemma eArrow_exact (hs : Here C s.val.face) {c a} (ha : (D.rate p).High s c a) :
    ExactOver (D.apron s.val.face) (D.eArrow y z f hs ha) (D.eArrow z w g hs ha) :=
  ⟨_, Ribbon.primary_split_over (X := D.loom s) (D.ribbon_valid hs) h _
    (D.wideHigh y ha) (D.wideHigh z ha) (D.wideHigh w ha)⟩

include h in
private lemma bArrow_exact (hs : Here C s.val.face) (c v k l) :
    ExactOver (D.apron s.val.face) (D.bArrow f hs c v k l) (D.bArrow g hs c v k l) :=
  ExactOver.band (Ribbon.primary_eses (X := D.loom s) (D.ribbon_valid hs) h _)
    (fun _ _ => Ribbon.primary_split_over ..)
    (D.wArrow_over g hs c)
    (D.play_valid Y hs c).frame_over (D.play_valid Z hs c).frame_over
    (D.play_valid W hs c).frame_over v.val (D.depth _ k) (D.depth _ l)

/-- Vanishes off available axes. -/
public lemma perform_out {i : Frame p.cfg} (hi : ¬Here C i.face) : IsZero ((D.perform y).obj i) := by
  cases i with
  | eye i => exact D.K_out Y (D.item i) (by rwa [Lens.item_face])
  | high s c a => exact D.perform_high_zero y (fun e => hi e.1)
  | band s v k l => exact D.perform_band_zero y hi v k l

include h

/-- Supported splittings with enough room. -/
public theorem perform_splits_over
    {S : Set ℝ} (inf : S.Infinite) (incl : S ⊆ C.model.axes) (cl : C.halo S ⊆ S)
    {i : Frame p.cfg} (foot : D.foot i.face ⊆ S) :
    ∃ t : Wide.Splitting ((D.performMap y z f).app i) ((D.performMap z w g).app i),
      t.Over (C.inBlockQ S) := by
  have hs : Here C i.face := Set.subset_union_left.trans (foot.trans incl)
  cases i with
  | eye i =>
    refine D.designated_over inf incl (D.item i) ?_ h
    rw [Lens.item_face]
    exact (C.halo_mono foot).trans cl
  | high s c a =>
    refine ExactOver.mono ?_ (C.inBlockQ_mono foot)
    by_cases ha : (D.rate p).High s c a
    · exact (D.eArrow_exact y z w h hs ha).pay.iso
        (D.hatch_performMap y z f hs ha) (D.hatch_performMap z w g hs ha)
        (D.hatch_over y hs ha) (D.hatch_over z hs ha)
        (D.hatch_inv_over z hs ha) (D.hatch_inv_over w hs ha)
    · exact .zero (D.perform_high_zero y (fun e => ha e.2)) (D.perform_high_zero z (fun e => ha e.2))
        (D.perform_high_zero w (fun e => ha e.2))
  | band s v k l =>
    refine ExactOver.mono ?_ (C.inBlockQ_mono foot)
    exact (D.bArrow_exact h hs 0 v k l).pay.iso
      (D.porch_performMap y z f hs 0 v k l) (D.porch_performMap z w g hs 0 v k l)
      (D.porch_over y hs 0 v k l) (D.porch_over z hs 0 v k l)
      (D.porch_inv_over z hs 0 v k l) (D.porch_inv_over w hs 0 v k l)

/-- Splittings at every vertex of a designated primary sequence. -/
public theorem perform_splits (i) :
    Wide.Splits ((D.performMap y z f).app i) ((D.performMap z w g).app i) := by
  suffices ExactOver (C.inBlockQ C.model.axes)
    ((D.performMap y z f).app i) ((D.performMap z w g).app i) from ⟨this.choose⟩
  by_cases hi : Here C i.face
  · exact D.perform_splits_over y z w h C.model.infinite_axes le_rfl C.halo_axes.le
      (Set.union_subset hi D.axes)
  · exact .zero (D.perform_out y hi) (D.perform_out z hi) (D.perform_out w hi)

end BSD.P4.Rect.Backdrop

end OAI.NumberTheory.BirchSwinnertonDyer
