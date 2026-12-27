module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Airwave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Legging
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PsiAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step.StepPeer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Skiff


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat Rect Bead

variable {C : Context} {W : WX C}

local notation "Q" => Glass.rat C.R
local notation "D₀" => Backdrop.nominal C

/-! ## The cutoff change is the ratchet -/

namespace Stair
variable (s : W.Stair) (Y : Primary)
variable {ps : List (Cut W.T)} {d : W.T}
variable {D : Backdrop C} {p : Rect.Packet} {i : W.α} {a : Rect.Caps}

private abbrev B (ps d) := (W.shelf ps (s.lo Y)).box d
private abbrev T (ps d) := (W.shelf ps (s.hi Y)).box d

private abbrev pitch (ps d) :
    (s.B Y ps d).secG Q ⟶ (s.T Y ps d).secG Q :=
  (Γmap (W.runG Q ps 0 (s.rise Y)).nat).app d

private lemma sent_pitch
    {V : WX C} (z : W.Step V) (t : V.Stair)
    {qs d'} {j : V.α} (one : Subsingleton V.α)
    {X Y' : Dress C}
    (u : (s.B Y ps d).SeesG Q (z.r j) X)
    (v : (s.T Y ps d).SeesG Q (z.r j) Y')
    (u' : (t.B Y qs d').SeesG Q j X)
    (v' : (t.T Y qs d').SeesG Q j Y') :
    u.send v (s.pitch Y ps d) = u'.send v' (t.pitch Y qs d') := by
  have m := z.matchBox_of_addr j one (u.addr.trans u'.addr.symm)
  have n := z.matchBox_of_addr j one (v.addr.trans v'.addr.symm)
  have h := (s.exchange Y).works
  have k := (t.exchange Y).works
  have matchOp : z.Matches [] [] (s.rise Y) (t.rise Y) :=
    .of_glob h.single k.single (fun _ _ _ => by rw [rise,rise,WOp.mat_cutoff,WOp.mat_cutoff])
  exact Box.SeesG.send_stepNat z u v u' v' m.toMatchTray n.toMatchTray m.d
    (matchOp.rel_runG h.has k.has _ _ _ _ _ _ (by simp)).nat

private lemma sent (hp : Here C p.face) {τ}
    (u : (s.B Y ps d).SeesG Q i (D.cuff Y p (s.q i) a τ))
    (v : (s.T Y ps d).SeesG Q i (D.cuff Y p (s.r i) a τ)) :
    u.send v (s.pitch Y ps d) = D.ratchet Y hp a (s.le i) τ := by
  obtain ⟨⟨V,j⟩,e,k⟩ := ((W.large_extends i).and (D.foot_block p hp).covers).exists
  obtain ⟨qs,x,b⟩ := k.anchor τ
  let t : V.Stair := ⟨x,_,_,b.light,.const ..,.const ..,fun _ => s.le i⟩
  have u' := b.cuff Q (b.deck a) Y (s.q i)
  have v' := b.cuff Q (b.deck a) Y (s.r i)
  erw [s.sent_pitch Y e.step t b.one u v u' v']
  rw [pitch,runG_eq _ (t.exchange Y).works.has
    (b.orderly (t.valid_lo Y)) (b.orderly (t.valid_hi Y))]
  exact (b.ratchet_eq Y (b.deck a) (s.le i)).symm

end Stair

open LegTwist

namespace Box

private lemma self_comp {D : Type*} [Category* D] {X Y : D} {f g : X ⟶ Y}
    (h : f ≫ 𝟙 _ = 𝟙 _ ≫ g) : f = g := by simpa using h

private lemma send_cut {g : Glass C.R} {x : W.Box} {p : Cut W.T} {i X Y}
    (a : x.SeesG g i X) (b : (x.cut p).SeesG g i Y) :
    a.send b ((Γmap (QSlot.π (x.slotG g) [p])).app x.d) = g.push.map (X.res Y) := by
  have r := (Refines.refl x).cut_right p
  rw [← (r.sendsG g).hom_eq_π]
  exact a.send_resG b r

end Box

namespace Airwave

variable (t : W.Airwave) {g : BandTag W}

private abbrev cut (τ) := W.beadCut t.light t.x t.s τ
private abbrev pulse (g τ) := (W.shelf (t.strip τ) (t.word g)).box t.d
private abbrev left (w : Wrd Unit) (τ) (i) :=
  (W.beadBox_captures t.light t.x t.s w τ W.loose_rat).sees i
private abbrev right (h : t.Tall g) (i) :=
  ((t.capture h).push Q).sees i

private lemma look (τ) (i)
    (hw : W.Valid (t.word g))
    (v : ((t.B i).wideSlot (g.val i) τ (t.a i)).Valid) :
    (t.pulse g τ).SeesG Q i ((t.B i).wideSlot (g.val i) τ (t.a i)) := by
  have sound : (t.pulse g τ).SoundG Q :=
    W.loose_rat.soundG_of_length hw (W.beadCut_forest ..) t.one.symm
  refine ⟨sound.blank,v,?_,?_⟩
  · change (D₀).foot (t.B i).scene.face ⊆ _
    rw [(t.B i).slab_support]
    exact Set.singleton_subset_iff.mpr (W.beadAt_mem ..)
  · rw [Backdrop.pocket_cell, Bead.cuts_slab]
    refine TCell.ext (WW.reaxis_reaxis ..)
      (congrArg (fun v => ({v} : Multiset _)) (W.stamp_beadCut ..)) ?_
    change W.stamp i (base W.ref + W.pole t.x t.a) = _
    rw [TMap.add,stamp_base,stamp_pole]
    rfl

attribute [local irreducible] Γ Γmap QSlot.π

private lemma played (h : t.Tall g)
    {w : Wrd Unit} {τ} (f : W.slat [] (t.word g) ⟶ t.slot τ w) (i)
    (l : ((W.shelf (t.strip τ) (t.low w)).box t.d).SeesG Q i
      ((t.B i).wideSlot w τ (t.a i))) :
    (t.answer h f).raw i ≫ (t.B i).legFee w τ (t.a i) =
      (t.right h i).send l ((Γmap f).app _) := by
  have ca : ((t.capture h).push Q).Calibrated (t.gem h) :=
    (t.capture h).calibrated.more Q
  have cb := W.beadBox_calibrated t.light t.x t.s w τ W.loose_rat
  have a : (t.answer h f).raw i = (t.right h i).send (t.left w τ i) (t.reply f) :=
    Box.self_comp (ca.rel cb i ((t.gem h).rel_send _ (t.reply f)))
  have b : (t.B i).legFee w τ (t.a i) =
      (t.left w τ i).send l ((Γ _).go t.le) :=
    ((t.left w τ i).send_raise l t.le).symm
  rw [a,b]
  exact ((t.right h i).send_comp (t.left w τ i) l ..).symm.trans
    (congrArg ((t.right h i).send l) (t.reply_eq f))

private lemma prop (h : t.Tall g) {τ} (i)
    (l : (t.pulse g τ).SeesG Q i ((t.B i).wideSlot (g.val i) τ (t.a i))) :
    (t.right h i).send l ((Γmap (W.propπ (t.strip τ) _)).app _) =
      (t.B i).deposit (g.val i) τ (t.a i) :=
  Box.send_cut (p := t.cut τ) (t.right h i) l

public lemma readLegS_raw (h : t.Tall 1) (τ) (i) :
    (t.peelS h τ).raw i = (t.B i).readLegS τ (t.a i) := by
  have := (t.B i).scalarFee_iso τ (t.nonneg i)
  erw [← cancel_mono ((t.B i).legFee 1 τ (t.a i)), (t.B i).readLegS_legFee _ (t.nonneg i)]
  have l := t.look (g := 1) τ i W.valid_paper ((t.B i).scalarSlot_valid ..)
  exact (t.played h _ i l).trans (t.prop h i l)

end Airwave

namespace Transmitter

variable (t : W.Transmitter)

private abbrev loTag : BandTag W := ⟨fun _ => t.mid,.const ..⟩

attribute [local irreducible] Γ Γmap QSlot.π

public lemma readLegY_raw (h : t.High) (τ) (i) :
    (t.peel h τ).raw i = (t.B i).readLegY t.Y τ (t.under i) (t.a i) := by
  have := (t.B i).legCharge_iso t.Y τ (t.under i) (t.nonneg i)
  erw [← cancel_mono ((t.B i).legCharge t.Y τ (t.under i) (t.a i)),
    (t.B i).readLegY_legCharge _ _ _ (t.nonneg i)]
  have l := t.look (g := t.loTag) τ i (t.stair.valid_lo t.Y) ((t.B i).slip_valid ..)
  have m := t.look (g := t.tag) τ i (t.stair.valid_hi t.Y) ((t.B i).tagAlong_valid ..)
  have w : (t.B i).legRise t.Y τ (t.under i) (t.a i) =
      l.send m ((Γmap (t.hop τ)).app _) :=
    (t.stair.sent t.Y (p := .step (t.scene i) (t.B i).slab) (t.B i).here l m).symm
  have g : (t.peel h τ).raw i ≫ (t.B i).toll t.Y τ (t.a i) =
      (t.right h i).send l ((Γmap (t.mark τ)).app _) :=
    t.played h (t.mark τ) i l
  erw [Bead.legCharge, w, ← Category.assoc, g, ← Box.SeesG.send_comp,
      ← NatTrans.comp_app, ← Γmap_comp, mark_hop]
  exact t.prop h i m

public lemma row_real (τ) (j) (i) :
    (t.row τ j).raw i = (t.B i).psi t.Y j τ :=
  ((t.B i).psi_access ..).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Transmitter
