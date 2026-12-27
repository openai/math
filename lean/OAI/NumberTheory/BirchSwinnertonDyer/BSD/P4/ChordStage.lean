module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Chord.Slip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bracket
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Delve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Capture
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ZipOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works

/-!
# The unary step as a split cokernel

## Two arrows on unary legs

Read ascent and shortening under the packet-slot change of gauge.
Use the unary hub window and its calibrated representatives to compare.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4

open _root_.CategoryTheory CategoryTheory SharedCat P2

namespace WX
open Bead
variable {C : Context} (W : WX C) (h : W.b.Light) (r : W.I) (s : Spec) (V : Primary)

-- Generalize proof of `WX.beadAsc_zero` here to thicker legs.
private lemma beadAsc_zip (l : W.Loose (.clear _))
    (m : ℕ) {k : ℤ} (w : V.obj.DRWeights m k) :
    QSlot.map [W.beadCut h r s m] (W.beadAsc r s V) = 0 := by
  have u := W.works_zipUp h r s V l m w
  have sm : m • (W.beadCut h r s).val = (W.beadCut h r s m).val := by
    rw [coe_beadCut_one, coe_beadCut, map_nsmul, map_nsmul]
  rw [sm] at u
  have t : -(W.beadCut h r s m).val ≤ 0 := neg_nonpos.mpr (W.beadCut h r s m).prop
  let f : Sat (W.XG (.clear _) (W.beadPlus r V s.lo))
      (W.XG (.clear _) (W.beadPlus r V s.hi)) (-(W.beadCut h r s m).val) :=
    W.station.evalX _ (W.zipUp r s V m)
  have e : W.beadAscSat r s V = f.relax t :=
    ((W.bead_works_cutoff h r s V).eval_eq (u.relax t)
      (by simp [beadCutoffOp, zipUp])).trans (u.has.eval_relax t)
  rw [← beadAscSat_nat, ← Sat.nat_qslot, e, f.qslot_relax_eq_zero t (by simp)]
  rfl

end WX

namespace Bead
open Rect

variable {C : Context} (B : Bead C) (V : Primary)
local notation "s" => B.toSpec
local notation "H" => hub C

private lemma look (w τ) : (box C s w τ).Sees B.x (B.dress w τ) :=
  (hub_captures C s w τ 0 ((H).beadBase_zero ..).symm).sees B.x

private lemma read_look {u w τ υ f g}
    (h : (boxRep C s u τ).Rel (boxRep C s w υ) f g) :
    g.raw B.x = (B.look u τ).send (B.look w υ) f := by
  have ca (u τ) := hub_calibrated C s u τ 0 ((H).beadBase_zero ..).symm
  exact (Category.comp_id _).symm.trans
    (((ca u τ).rel (ca w υ) B.x h).trans (Category.id_comp _))

private lemma refine_one (W : WX C) (w d) {p q : Cut W.T} (h : q ≤ p) :
    WX.Box.Refines (W := W) ⟨⟨w,[p]⟩,d⟩ ⟨⟨w,[q]⟩,d⟩ := by
  refine .of_le rfl le_rfl ?_
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨_, List.mem_singleton.mpr rfl, h⟩

private lemma down (w) : (box C s w 2).Refines (box C s w 1) :=
  refine_one H (fun _ => w) (LegTwist.base (H).ref) (hubCut_le_two C s)

private lemma desk_down (w) : (B.down w).hom = shortDesk C s w :=
  ((B.down w).sendsG (.clear _)).hom_eq_res_same (ps := [hubCut C s])

private lemma short_read (w) :
    B.shortWord w = (B.look w 2).send (B.look w 1) (shortDesk C s w) :=
  B.read_look (hub_short C s w)

private lemma shortWord_res (w) :
    B.shortWord w = (B.dress w 2).res (B.dress w 1) := by
  rw [B.short_read, ← B.desk_down]
  exact WX.Box.SeesG.send_res ..

local notation "l" => plus V B.lo
local notation "u" => plus V B.hi

private abbrev arrow (τ) : (box C s l τ).sec ⟶ (box C s u τ).sec :=
  deskAction C s τ ((H).beadAsc () s V)

private lemma ascent (τ) :
    B.asc V τ = (B.look l τ).send (B.look u τ) (B.arrow V τ) :=
  B.read_look (boxRep_asc ..)

private lemma asc_zip (m : ℕ) {k : ℤ} (w : V.obj.DRWeights m k) : B.asc V m = 0 := by
  have z : B.arrow V m = 0 := by
    change (Γmap (QSlot.map [hubCut C s m] ((H).beadAsc () s V))).app _ = _
    rw [(H).beadAsc_zip (hub_light C) () s V (hub_loose C _) m w]
    simp
  rw [B.ascent, z, WX.Box.SeesG.send_zero]

local notation "n" => V.height
local notation "N" => Rect.Backdrop.nominal C
local notation "P" => Rect.Packet.step B.scene B.slab

private lemma view_tag (c : ℝ) :
    (box C s (plus V c) n).Sees B.x (B.tagAlong V c n 0) where
  blank := (B.look _ _).blank
  valid := B.tagAlong_valid ..
  subset := by
    change (N).foot B.scene.face ⊆ _
    rw [B.slab_support]
    exact (B.look (plus V c) n).subset
  addr := (B.look _ _).addr.trans (B.tagAlong_zero ..).symm

private lemma read_tag :
    (B.view_tag V B.lo).send (B.view_tag V B.hi) (B.arrow V n) =
      (N).ratchetZ V (p := P) B.here 0 B.lt.le := by
  have g := (H).bead_works_cutoff (hub_light C) () s V
  have ag : B.arrow V n = (Γmap ((H).station.eval0 [hubCut C s n]
      ((H).beadCutoffOp () s V))).app (LegTwist.base (H).ref) :=
    deskAction_eq_eval C s n l u _ g.has
  rw [ag]
  exact WX.send_ratchetZ V B.here B.lt.le _ _ g
    (g.has.qslot (tray_solid C s l n) (tray_solid C s u n))
    (by simp [WX.beadCutoffOp])

private lemma send_tag_res (c : ℝ) :
    (B.look (plus V c) n).send (B.view_tag V c) (𝟙 _) =
      (B.dress (plus V c) n).res (B.tagAlong V c n 0) :=
  WX.Box.SeesG.send_id_res _ _

private lemma tagAlong_asc :
    B.asc V n ≫ (B.dress u n).res (B.tagAlong V B.hi n 0) =
      (B.dress l n).res (B.tagAlong V B.lo n 0) ≫
        (N).ratchetZ V (p := P) B.here 0 B.lt.le := by
  rw [B.ascent, ← B.send_tag_res, ← B.send_tag_res, ← B.read_tag]
  refine (WX.Box.SeesG.send_comp ..).symm.trans (Eq.trans ?_ (WX.Box.SeesG.send_comp ..))
  exact congrArg _ ((Category.comp_id _).trans (Category.id_comp _).symm)

end Bead
end BSD.P4

/-!
## The unary step as a split cokernel

Gauge transfer across the packet-slot nozzle. In particular in [0,1] at
thickness 1 this identifies step with J; in [2,2] at thickness 2
with the full D.
-/

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Limits Rect Log

section
variable {R : Type} [Ring R] {A B C D : Raw R} {S : Subring R}
variable {f : A ⟶ B} {g : B ⟶ C} {k : B ⟶ D}

private lemma top_half (h : Half S f g) : Half (⊤ : Subring R) f g :=
  let ⟨σ,τ,e,d,_⟩ := h.split
  ⟨fun _ _ => trivial, h.zero, σ, τ, e, d, fun _ _ => trivial, fun _ _ => trivial⟩

private lemma through (h : Half S f g) (hk : f ≫ k = 0) : ∃ l, g ≫ l = k := by
  obtain ⟨σ,τ,-,e,-⟩ := h.split
  refine ⟨σ ≫ k, ?_⟩
  conv_rhs => rw [← Category.id_comp k, ← e]
  rw [Preadditive.add_comp, Category.assoc, Category.assoc, hk, comp_zero, add_zero]

private lemma compare_half (h : Half S f g) (j : Half S f k) :
    ∃ i : C ≅ D, g ≫ i.hom = k := by
  obtain ⟨u,hu⟩ := through h j.zero
  obtain ⟨v,hv⟩ := through j h.zero
  have := h.epi
  have := j.epi
  refine ⟨⟨u,v, ?_,?_⟩, hu⟩
  · rw [← cancel_epi g, ← Category.assoc, hu, hv, Category.comp_id]
  · rw [← cancel_epi k, ← Category.assoc, hv, hu, Category.comp_id]

private lemma iso_half (h : Half S f g) (hf : f = 0) : IsIso g := by
  obtain ⟨σ,τ,r,e,-⟩ := h.split
  rw [hf, comp_zero, add_zero] at e
  exact ⟨σ,e,r⟩

end

variable {C : Context} (B : Bead C) (V : Primary)
local notation "n" => V.height
local notation "N" => Backdrop.nominal C
local notation "P" => Rect.Packet.step B.scene B.slab

private lemma slot_half {c : ℝ} (ec : B.slab.bottom = c) (le : c ≤ B.hi) :
    Half (⊤ : Subring _) ((N).ratchet V (p := P) B.here 0 le)
      ((N).stepMap V B.scene B.slab B.hi 0) := by
  subst c
  rw [Backdrop.stepMap, (N).vent_eq]
  exact top_half ((N).nozzle_half V B.here B.slab le_rfl 0)

private lemma stage_half {τ} (hτ : n = τ) :
    Half (⊤ : Subring _) ((B.asc V τ).rational) (B.stageAt V τ hτ) := by
  subst τ
  have t (c : ℝ) :
      IsoOver (C.Q.map ((B.dress (plus V c) n).res (B.tagAlong V c n 0))) (⊤ : Subring _) :=
    ⟨B.tagAlong_res_isIso V n c le_rfl, fun _ _ => trivial, fun _ _ => trivial⟩
  refine (B.slot_half V (B.slab.bottom_eq B.lt.le) B.lt.le).iso (t _) (t _) ?_
  exact (C.Q.map_comp ..).symm.trans
    ((congrArg C.Q.map (B.tagAlong_asc V)).trans (C.Q.map_comp ..))

private lemma proj_half :
    Half (⊤ : Subring _) ((B.asc V).rational) ((B.projJ V).rational) := by
  have g := (B.bipro V).map C.Q
  refine ⟨fun _ _ => trivial, ?_, C.Q.map (B.incJ V),
    C.Q.map (B.projF V) ≫ C.Q.map (B.liftF V), g.jp, ?_, fun _ _ => trivial, fun _ _ => trivial⟩
  · change C.Q.map _ ≫ C.Q.map _ = _
    rw [← C.Q.map_comp, asc_projJ, C.Q.map_zero]
  · rw [add_comm, Category.assoc]
    change _ ≫ _ ≫ C.Q.map _ + _ = _
    rw [← C.Q.map_comp (B.liftF V), lift_asc]
    exact g.sum

namespace Back

public lemma stage_proj (e : n = 1) :
    ∃ i : (N).step V B.scene B.slab ≅ (B.J V).rational,
      B.stageAt V 1 e ≫ i.hom = (B.projJ V).rational :=
  compare_half (B.stage_half V e) (B.proj_half V)

public lemma stage_iso (e : n = 2) (w : V.obj.DRWeights 2 2) :
    IsIso (B.stageAt V 2 e) := by
  refine iso_half (B.stage_half V e) ?_
  have t := B.asc_zip V 2 (k := 2) (by simpa using w)
  change C.Q.map _ = _
  rw [t, C.Q.map_zero]

public lemma bill_short {a : Rect.Caps} (ha : 0 ≤ a) (h : ((N).wide V B.scene B.hi).High a) :
    B.bill V 2 a ≫ (B.shortD V).rational = B.bill V 1 a := by
  rw [shortD, B.shortWord_res]
  exact B.bill_shrink V ha h

end Back
end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
