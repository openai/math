module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Rim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Air
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.SatAdd

/-!
# Crossing coefficients

Naturality of arithmetic unary actions for coefficient operations
(in particular cutoff arrows).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Scroll
variable {C : Context} {z u : Wrd Unit} {P Q : Width}
variable (B : Bead C) (X : hubX C z ⟶ hubX C u)

abbrev slotX (τ) := QSlot.map [hubCut C B.toSpec τ] X

section
variable (hz : B.top z ≤ P) (hu : B.top u ≤ P)

abbrev pageXfam :=
  ((B.score z).rep hz).send ((B.score u).rep hu) ((Γmap X).app ((master C).twist P))

lemma rel_pageX :
    ((B.score z).rep hz).Rel ((B.score u).rep hu)
      ((Γmap X).app ((master C).twist P)) (B.pageXfam X hz hu) :=
  RepBy.rel_send ..

abbrev pageX : B.verse z P ⟶ B.verse u P :=
  (B.pageXfam X hz hu).raw B.x
end

variable (τ : ℕ)

abbrev wordXfam :=
  (boxRep C B.toSpec z τ).send (boxRep C B.toSpec u τ) (deskAction C B.toSpec τ X)

abbrev wordX : B.word z τ ⟶ B.word u τ :=
  (B.wordXfam X τ).raw B.x

lemma rel_wordX :
    (boxRep C B.toSpec z τ).Rel (boxRep C B.toSpec u τ)
      ((Γmap (B.slotX X τ)).app (master C).datum) (B.wordXfam X τ) :=
  RepBy.rel_send ..

abbrev bandXfam (P) :=
  (bandRep C B.toSpec z P τ).send (bandRep C B.toSpec u P τ)
    ((Γmap (B.slotX X τ)).app ((master C).twist P))

abbrev bandX (P) : B.bandObj z P τ ⟶ B.bandObj u P τ := (B.bandXfam X τ P).raw B.x

lemma rel_bandX (P) :
    (bandRep C B.toSpec z P τ).Rel (bandRep C B.toSpec u P τ)
      ((Γmap (B.slotX X τ)).app ((master C).twist P)) (B.bandXfam X τ P) :=
  RepBy.rel_send ..

lemma wordX_rise (hp : nominal C ≤ P) :
    B.rise z hp τ ≫ B.bandX X τ P = B.wordX X τ ≫ B.rise u hp τ := by
  have t := (rel_elevate C B.toSpec z hp τ).comp (B.rel_bandX X τ P)
  erw [(Γmap (B.slotX X τ)).go_naturality] at t
  exact congrArg (fun f => f.raw B.x)
    (t.unique ((B.rel_wordX X τ).comp (rel_elevate C B.toSpec u hp τ)))

section
variable (hz : B.top z ≤ P) (hu : B.top u ≤ P)

lemma take_bandX :
    B.takeW z hz τ ≫ B.bandX X τ P =
    B.pageX X hz hu ≫ B.takeW u hu τ := by
  have t := ((B.score z).rel_take hz τ).comp (B.rel_bandX X τ P)
  erw [← NatTrans.comp_app, ← Γmap_comp, QSlot.π_map, Γmap_comp, NatTrans.comp_app] at t
  exact congrArg (fun f => f.raw B.x)
    (t.unique ((B.rel_pageX X hz hu).comp ((B.score u).rel_take hu τ)))

open P3 Proj.Hom in
lemma file_wordX :
    B.fileW z P τ ≫ (B.wordX X τ).rational =
    (B.pageX X hz hu).rational ≫ B.fileW u P τ := by
  rw [← cancel_mono (B.raiseW u hu τ).rational, Category.assoc, Category.assoc,
    fileW_raise, ← rational_comp, ← wordX_rise, rational_comp,
    ← Category.assoc, B.fileW_raise z hz, ← rational_comp, B.take_bandX X τ hz hu,
    rational_comp]
end

variable {B}

abbrev CrossOK (f : (hub C).α → WOp z u) :=
  (hub C).station.Works .glob 0 f

abbrev cross (f : (hub C).α → WOp z u) : hubX C z ⟶ hubX C u :=
  (hub C).station.evalX0 f

variable {f : (hub C).α → WOp z u}
variable (hf : CrossOK f) (free : ∀ a, (f a).cost = 0)
variable {m : B.Move} (h : B.Bell z m P Q) (k : B.Bell u m P Q)

namespace Day
variable (d : B.Day)

abbrev listened : d.house z ⟶ d.house u := (hf.has.listened d.k).nat

lemma peer_cross (hz : B.top z ≤ P) (hu : B.top u ≤ P) :
    (d.pageView (B.score z) hz).peer (d.pageView (B.score u) hu)
      ((Γmap (d.listened hf)).app (d.date P)) =
    d.red.map (B.pageX (cross f) hz hu) :=
  WX.Box.peer_slot d.k ((master C).sheetSolid z) ((master C).sheetSolid u)
    (B.rel_pageX (cross f) hz hu) (hf.has.listenedRel d.k)

include hf free

lemma cross_wind :
    (h.wind d z).append (d.listened hf) = (k.wind d u).prepend (d.listened hf) := by
  let F : d.watch.Air (STw.path d.p (fee P Q)) :=
    ⟨h.wind d, fun w => d.watch.wind_eta w h.f⟩
  have hg := F.glide_single (ps := []) (hf.has.admits d.k).ready (by simp [free])
    (WKey.wfAt_glob _) (hf.single _) Sense.listens_glob
  erw [← Sat.Sq.ofNat_iff, listened, Sat.ofNat_nat]
  erw [Sense.Air.Glides, Sense.Air.flow, Sense.Air.flow, Sat.qslot_nil, Sat.qslot_nil] at hg
  exact (hg.flip.relax _).flip

lemma cross_peer :
    h.peer d ≫ d.red.map (B.pageX (cross f) h.cod k.cod) =
    d.red.map (B.pageX (cross f) h.dom k.dom) ≫ k.peer d :=
  Viewer.peer_square _ _ _ _ (d.peer_cross hf h.dom k.dom)
    (d.peer_cross hf h.cod k.cod)
    (Sat.across (d.due h.feeLe) (d.cross_wind hf free h k))

end Day

variable {τ}

section
include hf free

lemma Bell.toll_cross :
    h.toll ≫ B.pageX (cross f) h.cod k.cod =
    B.pageX (cross f) h.dom k.dom ≫ k.toll := by
  apply Day.red_joint (B := B) ⟨2,Nat.prime_two⟩
  intro n
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    ← h.peer_toll, ← k.peer_toll]
  exact Day.cross_peer hf free h k _

open P3 Proj.Hom in
lemma enactW_cross (ht : Small τ) (fit : B.Fit m) :
    B.enactW z m τ ≫ (B.wordX (cross f) τ).rational =
    (B.wordX (cross f) τ).rational ≫ B.enactW u m τ := by
  let R := B.top z ⊔ B.top u
  obtain ⟨_,a,b⟩ := ((Bell.eventually fit (show _ ≤ R from le_sup_left)).and
    (Bell.eventually fit (show _ ≤ R from le_sup_right))).exists
  have := B.fileW_epi z a.dom ht
  rw [← cancel_epi (B.fileW z R τ), ← Category.assoc,
    a.fileW_enactW ht, Category.assoc, B.file_wordX _ _ a.cod b.cod,
    ← Category.assoc (B.fileW ..), B.file_wordX _ _ a.dom b.dom,
    Category.assoc, b.fileW_enactW ht, ← Category.assoc,
    ← rational_comp, a.toll_cross hf free b, rational_comp, Category.assoc]
end

variable (B) (ht : Small τ) (fit : B.Fit m)
include ht fit

lemma enactW_family {g : ground C B.toSpec z τ ⟶ ground C B.toSpec u τ} (ok : CrossOK f)
    (h0 : ∀ a, (f a).cost = 0)
    (rel : (boxRep C B.toSpec z τ).Rel (boxRep C B.toSpec u τ)
      (deskAction C B.toSpec τ (cross f)) g) :
    B.enactW z m τ ≫ (g.raw B.x).rational =
    (g.raw B.x).rational ≫ B.enactW u m τ := by
  rw [← rel.send]
  exact enactW_cross ok h0 ht fit

lemma enactW_asc (V : Primary) :
    B.enactW (plus V B.lo) m τ ≫ (B.asc V τ).rational =
    (B.asc V τ).rational ≫ B.enactW (plus V B.hi) m τ :=
  B.enactW_family ht fit ((hub C).beadPlus_cutoff (hub_light C) () B.toSpec V)
    (fun _ => rfl) (boxRep_asc C B.toSpec V τ)

lemma enactW_pmap (V Y : Primary) (g : Coeff.GeoMap V.obj Y.obj) (c) :
    B.enactW (plus V c) m τ ≫ (B.pmap V Y g c τ).rational =
    (B.pmap V Y g c τ).rational ≫ B.enactW (plus Y c) m τ :=
  B.enactW_family ht fit ((hub C).beadPlus_geo (hub_light C) () V Y g c)
    (fun _ => rfl) (boxRep_pmap C B.toSpec V Y g c τ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
