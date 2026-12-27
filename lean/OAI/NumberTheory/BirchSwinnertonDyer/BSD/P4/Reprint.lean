module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadRelay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture

/-!
# Sheet and band gauges on arbitrary scrolls

Use step from master, after changing coefficients if needed.
Sheet gauges need only step; for bands, coherence safe through a
loose glass. We need sheet rep coherence when reindexing a scroll,
and that restriction in the gauge matches station restriction, up
to increase on band, at rat.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX.Step

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context} {W V : WX C} (s : W.Step V)
variable {g : Glass C.R}
variable {x : W.Tray} {y : V.Tray}
variable (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchTray x y)
variable {d : W.T} {d' : V.T} (ed : s.tm d = d')
variable {p q : W.vpG g}

lemma go_rel {n : W.T} {n' : V.T} (en : s.tm n = n')
    (l : d ≤ n) (l' : d' ≤ n')
    {A : RepBy ((x.box d).secG g) p}
    {B : RepBy ((x.box n).secG g) q}
    {A' : RepBy ((y.box d').secG g) ((s.pullG g).obj p)}
    {B' : RepBy ((y.box n').secG g) ((s.pullG g).obj q)}
    (a : A.Along (s.pullG g) A' (s.skip hx hy (e.box ed)))
    (b : B.Along (s.pullG g) B' (s.skip hx hy (e.box en)))
    {m : p ⟶ q} (h : A.Rel B ((Γ (x.slotG g)).go l) m) :
    A'.Rel B' ((Γ (y.slotG g)).go l') ((s.pullG g).map m) :=
  a.rel b h (s.go_skip hx hy e ed en l l')


lemma π_rel
    {A : RepBy ((x.leaf.box d).secG g) p}
    {B : RepBy ((x.box d).secG g) q}
    {A' : RepBy ((y.leaf.box d').secG g) ((s.pullG g).obj p)}
    {B' : RepBy ((y.box d').secG g) ((s.pullG g).obj q)}
    (a : A.Along (s.pullG g) A' (s.skip hx.leaf hy.leaf (e.toLeaf.box ed)))
    (b : B.Along (s.pullG g) B' (s.skip hx hy (e.box ed)))
    {m : p ⟶ q} (h : A.Rel B ((Γmap (x.πG g)).app d) m) :
    A'.Rel B' ((Γmap (y.πG g)).app d') ((s.pullG g).map m) :=
  a.rel b h (s.π_skip hx hy e ed)

end BSD.P4.WX.Step


namespace BSD.P4.Bead.Scroll

open _root_.CategoryTheory CategoryTheory P2 Log SharedCat

variable {C : Context} {P Q : Width} (S : Scroll C)

abbrev fromMaster : (master C).Batch :=
  ⟨_,S.b,S.x,S.light,S.stem.linLe⟩

abbrev useHub := S.fromMaster.pull
abbrev useG (g : Glass C.R) := S.stem.pullG g

abbrev via (g : Glass C.R) : Hub C ⥤ S.W.vpG g :=
  S.stem.hopF g
lemma via_map {X Y : Hub C} (g : Glass C.R) (a : X ⟶ Y) :
    (S.via g).map a = (S.useG g).map ((through g).map a) := rfl

lemma batchStep : S.fromMaster.step = S.stem := rfl

variable {s : Spec} (w : Wrd Unit)

theorem blank : (S.sheetTray w).Blank := (S.sheetSolid w).blank

namespace Batch

variable {S} (f : S.Batch)
include f

theorem word_id :
    f.step.word (fun _ => w) = fun _ => w := by
  funext i
  exact WW.reaxis_id _

theorem sheet_match (P) :
    f.step.MatchBox (S.sheet w P) (f.dst.sheet w P) :=
  ⟨⟨f.word_id w, .refl _⟩, step_twist f.step P⟩

theorem pane_match (n : S.Run) (P) :
    f.step.MatchBox (n.paneBox w P) ((f.run n).paneBox w P) :=
  ⟨⟨f.word_id w, List.Perm.of_eq (congrArg (fun x => [x]) (f.cut_z n))⟩, step_twist f.step P⟩

lemma tm_band (s : Spec) (τ) : f.step.tm.cut (S.band s τ) = f.dst.band s τ := by
  have h := f.step.tm_beadCut S.light () s f.dst.light τ
  rewrite [show f.step.e () = () from rfl] at h
  exact h

theorem band_match (s τ) :
    f.step.MatchTray (S.bandTray s w τ) (f.dst.bandTray s w τ) :=
  ⟨f.word_id w, List.Perm.of_eq (congrArg (fun x => [x])
    (f.tm_band s τ))⟩

end Batch

variable {w} (A : Book C s w)

/-- Sheet VP in this scroll. -/
abbrev page (P) := S.useHub.obj (A.vp P)

theorem sheet_sound (hp : eaves C s w ≤ P) : (S.sheet w P).Sound :=
  S.fromMaster.step.sound (eaves_sound hp) (S.blank _) (S.fromMaster.sheet_match w P)

def pageRep (hp : eaves C s w ≤ P) : RepBy (S.sheet w P).sec (S.page A P) :=
  S.fromMaster.step.stepRep ((master C).blank _) (S.blank _)
    (S.fromMaster.sheet_match w P) (A.rep hp)

abbrev pageMore (hp : eaves C s w ≤ P) (g : Glass C.R) :
    RepBy ((S.sheet w P).secG g) ((S.via g).obj (A.vp P)) :=
  (S.sheet w P).moreRep (g := .clear _) g (S.pageRep A hp)

lemma pageRep_wire (hp : eaves C s 1 ≤ P) :
    S.pageRep (wireBook C s) hp = S.wireRep ((eaves_nominal _ _ _).trans hp) :=
  S.fromMaster.stepRep_wire _

lemma pageRep_master (hp : eaves C s w ≤ P) :
    (master C).pageRep A hp = A.rep hp :=
  WX.Step.stepRep_refl ((master C).blank w) (A.rep hp)

namespace Batch

variable {S} (f : S.Batch)

lemma stepRep_page (hp : eaves C s w ≤ P) :
    f.step.stepRep (S.blank _) (f.dst.blank _) (f.sheet_match w P) (S.pageRep A hp) =
      f.dst.pageRep A hp :=
  S.fromMaster.step.stepRep_trans f.step ((master C).blank w)
    (S.blank w) (f.dst.blank w) (S.fromMaster.sheet_match w P) (f.sheet_match w P) (A.rep hp)

lemma page_along (hp : eaves C s w ≤ P) :
    (S.pageRep A hp).Along f.pull (f.dst.pageRep A hp)
      (f.step.skip (S.blank _) (f.dst.blank _) (f.sheet_match w P)) := by
  rewrite [← f.stepRep_page A hp]
  exact f.step.along_step ..

end Batch

variable {g : Glass C.R}

lemma page_more_along (hp : eaves C s w ≤ P) (g : Glass C.R) :
    ((A.leaf hp).more g).Along (S.useG g) (S.pageMore A hp g)
      (S.fromMaster.step.skip (((master C).blank _).push g) ((S.blank _).push g)
        (S.fromMaster.sheet_match w P)) := by
  have he : S.pageMore A hp g = S.fromMaster.step.stepRep (((master C).blank _).push g)
      ((S.blank _).push g) (S.fromMaster.sheet_match w P) ((A.leaf hp).more g) :=
    S.fromMaster.step.stepRep_more ((master C).blank w) (S.blank w)
      (S.fromMaster.sheet_match w P) (A.rep hp) g
  rewrite [he]
  exact S.fromMaster.step.along_step ..

section

variable (s w) (τ : ℕ) (hg : S.W.Loose g)

abbrev groundMore (hg : S.W.Loose g) :
    RepBy (((S.bandTray s w τ).box S.datum).secG g)
      ((S.via g).obj (ground C s w τ)) :=
  S.fromMaster.step.stepRep ((hub_blank ..).push g) (S.band_blank _ _ _ hg)
    ((S.fromMaster.band_match w s τ).box S.fromMaster.step.tm_base) ((groundLeaf C s w τ).more g)

abbrev bandMore (P) (hg : S.W.Loose g) :
    RepBy (((S.bandTray s w τ).box (S.twist P)).secG g)
      ((S.via g).obj (bandVP C s w P τ)) :=
  S.fromMaster.step.stepRep ((hub_blank ..).push g) (S.band_blank _ _ _ hg)
    ((S.fromMaster.band_match w s τ).box (step_twist S.fromMaster.step P))
    ((bandLeaf C s w P τ).more g)

lemma ground_more_along :
    ((groundLeaf C s w τ).more g).Along (S.useG g) (S.groundMore s w τ hg)
      (S.fromMaster.step.skip ((hub_blank ..).push g) (S.band_blank _ _ _ hg)
        ((S.fromMaster.band_match w s τ).box S.fromMaster.step.tm_base)) :=
  S.fromMaster.step.along_step ..

lemma band_more_along (P) :
    ((bandLeaf C s w P τ).more g).Along (S.useG g) (S.bandMore s w τ P hg)
      (S.fromMaster.step.skip ((hub_blank ..).push g) (S.band_blank _ _ _ hg)
        ((S.fromMaster.band_match w s τ).box (step_twist S.fromMaster.step P))) :=
  S.fromMaster.step.along_step ..

lemma ground_elevate (hp : nominal C ≤ P) :
    (S.groundMore s w τ hg).Rel (S.bandMore s w τ P hg)
      ((Γ ((S.bandTray s w τ).slotG g)).go (S.datum_le hp))
      ((S.via g).map (elevate C s w hp τ)) := by
  rewrite [S.via_map]
  exact S.stem.go_rel ((hub_blank ..).push g) (S.band_blank _ _ _ hg)
    (x := tray C s w τ) (y := S.bandTray s w τ) (d := (master C).datum) (d' := S.datum)
    (n := (master C).twist P) (n' := S.twist P)
    (m := (through g).map (elevate C s w hp τ))
    (S.fromMaster.band_match w s τ) S.stem.tm_base (step_twist S.fromMaster.step P)
    ((master C).datum_le hp) (S.datum_le hp)
    (S.ground_more_along s w τ hg) (S.band_more_along s w τ hg P)
    (Leaf.more_go (u := tray C s w τ) (groundLeaf C s w τ)
      (bandLeaf C s w P τ) ((master C).datum_le hp) g)

lemma ground_scalar :
    S.groundMore s 1 τ hg = S.W.beadBoxRep S.light () s 1 τ hg :=
  ((S.stem.along_hop (hub_blank ..)
    (S.W.beadTray_blankG S.light () s 1 τ hg) (S.W.match_beadBox ..) (boxRep C s 1 τ))).eq
    (S.W.beadBox_along S.light () s 1 τ hg) rfl

lemma ground_plus (V : Primary) (c : ℝ) :
    S.groundMore s (plus V c) τ hg = S.W.beadBoxRep S.light () s (plus V c) τ hg :=
  (S.stem.along_hop (hub_blank ..)
    (S.W.beadTray_blankG S.light () s (plus V c) τ hg) (S.W.match_beadBox ..)
    (boxRep C s (plus V c) τ)).eq
    (S.W.beadBox_along S.light () s (plus V c) τ hg) rfl

end

lemma page_take (hp : eaves C s w ≤ P) (τ) (hg : S.W.Loose g) :
    (S.pageMore A hp g).Rel (S.bandMore s w τ P hg)
      ((Γmap ((S.bandTray s w τ).πG g)).app (S.twist P))
      ((S.via g).map (A.take hp τ)) := by
  rewrite [S.via_map]
  exact S.stem.π_rel ((hub_blank ..).push g) (S.band_blank _ _ _ hg)
    (x := tray C s w τ) (y := S.bandTray s w τ) (d := (master C).twist P) (d' := S.twist P)
    (m := (through g).map (A.take hp τ))
    (S.fromMaster.band_match w s τ) (step_twist S.fromMaster.step P)
    (S.page_more_along A hp g) (S.band_more_along s w τ hg P)
    ((bandLeaf C s w P τ).more_take (A.leaf hp) g)

abbrev gq (C : Context) : Glass C.R := .rat _
abbrev pageQ (hp : eaves C s w ≤ P) := S.pageMore A hp (gq C)
abbrev groundQ (s : Spec) (w : Wrd Unit) (τ : ℕ) := S.groundMore s w τ S.W.loose_rat

abbrev pageRestrict (P : Width) (τ) :
    (S.via (gq C)).obj (A.vp P) ⟶ (S.via (gq C)).obj (ground C s w τ) :=
  (S.useG (gq C)).map (A.restrict P τ)


lemma restrict_elevate (hp : eaves C s w ≤ P) (τ) :
    S.pageRestrict A P τ ≫ (S.via (gq C)).map
      (elevate C s w ((eaves_nominal _ _ _).trans hp) τ) =
        (S.via (gq C)).map (A.take hp τ) := by
  rw [S.via_map, S.via_map]
  exact ((S.useG (gq C)).map_comp (A.restrict P τ) ((hubQ C).map
    (elevate C s w ((eaves_nominal _ _ _).trans hp) τ))).symm.trans
      (congrArg _ (A.restrict_elevate hp τ))

/-- Restriction formula in scroll gauges. `hp`: above eaves. -/
lemma page_restriction (hp : eaves C s w ≤ P) (τ) :
    (S.pageQ A hp).back (S.groundQ s w τ) (S.pageRestrict A P τ) ≫
      (S.bandΓ s w τ).go (S.datum_le ((eaves_nominal _ _ _).trans hp)) =
        (Γmap ((S.bandTray s w τ).πG (gq C))).app (S.twist P) := by
  have h := ((S.pageQ A hp).rel_back (S.groundQ s w τ)
    (S.pageRestrict A P τ)).comp
    (S.ground_elevate s w τ S.W.loose_rat ((eaves_nominal _ _ _).trans hp))
  rewrite [S.restrict_elevate A hp] at h
  exact h.inject (S.page_take A hp τ S.W.loose_rat)

end BSD.P4.Bead.Scroll

end OAI.NumberTheory.BirchSwinnertonDyer
