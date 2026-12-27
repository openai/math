module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.OpsAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireRefines
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Push
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.SectionMap

/-!
# Support and restrictions of tree wires

For support we work in a covering window with prescribed support;
for restriction arrows we construct a section map and identify
its band components by the local calculation of reading a restriction.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Log

variable {C : Context}

namespace WX.WireBox

variable {W : WX C} {x y : W.WireBox}

/-- Naturality of reading for restrictions. -/
lemma Valid.read_refines (hx : x.Valid) (hy : y.Valid) (r : x.Refines y)
    {a b : W.Cap} (ab : a ≤ b) (v : W.Plc) {k : W.Depth} (l)
    (hk : k ≤ -v.get b) :
    hx.read v l (hk.trans (neg_le_neg (v.get_mono ab))) ≫ (r.boxB v k l).hom =
      ((x.refinesE ab).trans (r.boxE b)).hom ≫ hy.read v l hk := by
  have := hy.iso_readB v l hk
  rw [← cancel_mono (y.refines_readB v k l b).hom,Category.assoc,
    Box.Refines.hom_comp,Category.assoc,hy.read_sup,Box.Refines.hom_comp]
  exact hx.read_hom _ _ _ ((x.refinesR v _ (sup_le_sup ab le_rfl)).trans (r.boxR ..))


namespace Records

variable {X Y : TreeWire C}
variable (hx : x.Records (fun _ => X)) (hy : y.Records (fun _ => Y))

include hx

lemma tracks : hx.Tracks X.fill.ops := by
  rw [TreeWire.ops_eq]
  exact hx.tracks_play


lemma over (i : W.α) : X.wide.Over (C.R.palette.live (W.support i)) where
  E ha := (hx.capE ha).vp.over i
  band v := ⟨fun k l => (hx.capB v k l).vp.over i, fun hk hl => (hx.tracks.tr v hk hl).over i⟩
  inc ha ab := (hx.tracks.inc ha ab).over i
  read v l ha hk := (hx.tracks.read v l ha hk).over i


lemma exists_frame (i : W.α) :
    ∃ F : X.wide.Frame, F.Over (C.R.palette.live (W.support i)) :=
  let F : X.wide.Frame := {
    localBasis v := ⟨fun hk hl => (hx.tracks.band v hk hl).some.map (VP.eval i)⟩
    bump ha h := (hx.tracks.bump ha h).some.map (VP.eval i)
    detect ha hb h := (hx.tracks.detect ha hb h).exists_splitMono.some.map (VP.eval i) }
  ⟨F, {
    obj := hx.over i
    band v := {
      obj := (hx.over i).band v
      split hk hl :=
        let s := (hx.tracks.band v hk hl).some
        ⟨s.r.over i,s.s.over i⟩ }
    bump ha h :=
      let s := (hx.tracks.bump ha h).some
      ⟨s.r.over i,s.s.over i⟩
    detect ha hb h :=
      (hx.tracks.detect ha hb h).exists_splitMono.some.retraction.over i }⟩


variable (r : x.Refines y)
include hy r

private lemma localE {a b} (ha : X.High a) (hb : Y.High b) (ab : a ≤ b) :
    (hx.capE ha).Lifts (hy.capE hb)
      ((x.refinesE (fun _ => ab)).trans (r.boxE (W.cap0 b))).hom
      (fun _ => (X.dressE a).res (Y.dressE b)) :=
  (hx.capE ha).lifts_res (hy.capE hb) _

private lemma localB (v k l) :
    (hx.capB v k l).Lifts (hy.capB v k l) (r.boxB ..).hom
      (fun _ => (X.dressB v k l).res (Y.dressB v k l)) :=
  (hx.capB ..).lifts_res (hy.capB ..) _


private lemma square (i : W.α) (v) {k} (l)
    {a b} (ha : X.High a) (hb : Y.High b) (ab : a ≤ b) (hk : k ≤ -b v) :
    X.wide.read v l ha (hk.trans (neg_le_neg (ab v))) ≫
        (X.dressB v k l).res (Y.dressB v k l) =
      (X.dressE a).res (Y.dressE b) ≫ Y.wide.read v l hb hk :=
  ((hx.tracks.read v l ha (hk.trans (neg_le_neg (ab v)))).comp
    (hx.localB hy r v k l)).point
    ((hx.localE hy r ha hb ab).comp (hy.tracks.read v l hb hk))
    (hx.valid.read_refines hy.valid r (fun _ => ab) _ _ (fun _ => hk))
    i


private lemma natural (i : W.α) {a b a' b'}
    (ha : X.High a) (hb : Y.High b) (aa : a ≤ a') (bb : b ≤ b')
    (ab : a ≤ b) (ab' : a' ≤ b') :
    X.wide.inc ha aa ≫ (X.dressE a').res (Y.dressE b') =
      (X.dressE a).res (Y.dressE b) ≫ Y.wide.inc hb bb :=
  ((hx.tracks.inc ha aa).comp (hx.localE hy r
    (ha.trans (Wide.deg_mono aa)) (hb.trans (Wide.deg_mono bb)) ab')).point
    ((hx.localE hy r ha hb ab).comp (hy.tracks.inc hb bb))
    (by rw [Box.Refines.hom_comp,Box.Refines.hom_comp]) i


end Records
end WX.WireBox


namespace TreeWire.Valid

variable {X Y : TreeWire C} (hx : X.Valid) (hy : Y.Valid)
include hx


lemma exists_supported_frame :
    ∃ F : X.wide.Frame, F.Over (C.inBlock X.support) := by
  obtain ⟨_,i,c,e⟩ := hx.block.exists_exact
  obtain ⟨_,h⟩ := hx.exists_records c
  have := h.exists_frame i
  rw [e] at this
  exact this


include hy

lemma exists_restriction (h : X.Refines Y.toTreeWireData) :
    ∃ (f : X.wide ⟶ Y.wide) (fits : f.Fits 1),
      (∀ {a b} (ha : X.High a) (hb : Y.High b) (ab : a ≤ b),
        f.onE ha hb (fits.le ab) = (X.dressE a).res (Y.dressE b)) ∧
      ∀ v k l, (f.localMap v).app ((fits v).refl k) ((fits v).refl l) =
        (X.dressB v k l).res (Y.dressB v k l) := by
  obtain ⟨_,i,c⟩ := (hx.block.union hy.block).exists_cover
  obtain ⟨x,gx⟩ := hx.exists_records (c.mono Set.subset_union_left)
  obtain ⟨y,gy⟩ := hy.exists_records (c.mono Set.subset_union_right)
  have r : x.Refines y := .of_shows c.one gx.toShows gy.toShows (i := i) h
  let p : Wide.SectionMap X.wide Y.wide 1 := {
    app {a b} _ _ _ := (X.dressE a).res (Y.dressE b)
    natural ha hb aa bb ab ab' :=
      gx.natural gy r i ha hb aa bb (by simpa using ab) (by simpa using ab') }
  have pe {a b} (ha : X.High a) (hb : Y.High b) (ab : a ≤ b) :
      p.hom.onE ha hb (p.fits.le ab) = (X.dressE a).res (Y.dressE b) :=
    p.onE ha hb (by simpa using ab)
  refine ⟨_,p.fits,pe,fun v k l => X.wide.band_ext _ _ (fun a ha hk => ?_)⟩
  obtain ⟨b,hb,ab,e⟩ := Y.wide.raise_away a v
  have hk' : k ≤ -b v := by rwa [e]
  rw [p.hom.read_app' ha hb (p.fits.le ab) v hk hk', pe ha hb ab]
  exact (gx.square gy r i v l ha hb ab hk').symm

end TreeWire.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
