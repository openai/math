module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Swell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Gush
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict.Concord

/-!
# Checking a pulse
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Raw.Cabin

open _root_.CategoryTheory CategoryTheory SharedCat P2 P4 P5 PF
open Ribbon WX

variable {C : Context} {b : Cabin C} {z : Zone}
variable {X L : Ribbon} {v : Pair b.I} {d : Tw b.I}
variable {j : ℝ}

lemma title_one (x : X.Solo C j) (pane : X.pane = L)
    (hi : b.k v.i = L.star.root) (hj : b.k v.j = j)
    (cap : b.Caption (v.node z.mark d) (reel C z L)) :
    b.title (v.patch z.mark (seamMix (spokeCut (X.star.spoke j))) d) =
      (reel C z X).cell := by
  subst L
  rw [title_patch,v.cut_seamMix,seam_eng,hi,hj,cap.title]
  refine TCell.ext rfl ?_ rfl
  change X.cut j ::ₘ _ ::ₘ X.pane.cuts = _ ::ₘ X.cuts
  rw [Multiset.cons_swap]
  simp [cuts,x.one]
  rfl

lemma cap_one (x : X.Solo C j) (pane : X.pane = L)
    (hi : b.k v.i = L.star.root) (hj : b.k v.j = j)
    (cap : b.Caption (v.node z.mark d) (reel C z L))
    (room : X.axes C ⊆ b.range) :
    b.Caption (v.patch z.mark (seamMix (spokeCut (X.star.spoke j))) d) (reel C z X) :=
  ⟨x.valid.dressB ..,room,title_one x pane hi hj cap⟩

variable {H : Ribbon} {w : Current C H z} (p : Pulse w)

namespace Spring

def fee := stud z.v.spare (p.branch.cost p.Y p.Y.pane)
def stripe := stud z.v.spare p.n
def drift := poleMix p.shoot.p

def jet (p : Pulse w) (v : Pair b.I) (d : Tw b.I) : Jet b.I where
  v := v
  K := z.mark
  G := fee p
  d := d
  e := d - (v.cut (drift p)).val
  F := seamMix (spokeCut w.spoke)
  A := seamMix (spokeCut (w.A.star.spoke w.j))
  B := seamMix (spokeCut (w.B.star.spoke w.j))
  P := seamMix p.shoot.pad
  Z := poleMix (stripe p)
  H := drift p
  diff := (sub_add_cancel ..).symm
  a := ⟨(le_add_of_nonneg_right (w.B.star.spoke w.j).seam_nonneg).trans_eq w.ok.sum,le_rfl⟩
  b := ⟨(le_add_of_nonneg_left (w.A.star.spoke w.j).seam_nonneg).trans_eq w.ok.sum,le_rfl⟩
  apart := fun x => (z.spare x).symm.imp_right fun e => by simp [fee,stud,e]

lemma title_node_plus (v : Pair b.I) (K) (d t : Tw b.I) :
    b.title (v.node K (d+t)) = (b.title (v.node K d)).shift (b.engrave.lin t) :=
  TCell.ext rfl rfl (b.engrave.add ..)

lemma gap :
    w.X.twist = p.Y.twist + LegTwist.unary w.j p.shoot.p.val := by
  refine LegTwist.ext (Twist.ext (funext fun i => ?_) ?_) ?_
  · by_cases e : i = w.j
    · simpa [twist,Twist.unary,e,Shoot.p,coe_stud _ p.shoot.diff_nn]
        using! p.lift.shift w.j
    simpa [twist,Twist.unary,e] using (p.lift.fixed i (by rwa [p.solo.one, Finset.mem_singleton])).symm
  · exact (add_zero _).symm
  · exact (add_zero _).symm

lemma bear :
    (reel C z H).cell =
    (reel C z p.Y.pane).cell.shift (LegTwist.unary w.j p.shoot.p.val) := by
  refine (congrArg (fun X => (reel C z X).cell) w.pane.symm).trans ?_
  refine TCell.ext ?_ ?_ ?_
  · change w.X.pane.word = p.Y.pane.word
    simp [word,p.solo.scalar,w.solo.scalar]
  · change (LegTwist.pinCut w.X.star.root z.mark) ::ₘ w.X.pane.cuts =
      (LegTwist.pinCut p.Y.star.root z.mark) ::ₘ p.Y.pane.cuts
    simp [p.lift.star,cuts]
  · change w.X.twist + LegTwist.unary w.X.star.root _ =
      p.Y.twist + LegTwist.unary p.Y.star.root _ + _
    rw [gap p,p.lift.star,add_right_comm]

lemma plan (v : Pair b.I) (d) : (jet p v d).s = p.plan := by
  unfold Jet.s Pulse.plan Shoot.plan
  congr 1
  · exact add_comm _ _
  · apply Subtype.ext
    refine Prod.ext (add_zero _) ?_
    change p.shoot.p.val + (stud p.shoot.v p.shoot.n).val = _
    rw [Shoot.p,coe_stud _ p.shoot.diff_nn,coe_stud _ p.shoot.n0,
      ← add_smul,sub_add_cancel]
    exact (coe_stud _ (p.shoot.n0.trans (p.shoot.lt.le.trans p.shoot.le))).symm

local notation "t" => jet p v d
local notation "setback" => paidReel C z p.branch p.Y p.Y.pane

variable (hi : b.k v.i = H.star.root) (hj : b.k v.j = w.j)

include hj in
lemma lo (cap : b.Caption (t).hi (reel C z H))
    (room : p.Y.pane.axes C ⊆ b.range) :
    b.Caption (t).lo (reel C z p.Y.pane) := by
  refine ⟨p.solo.board.valid.dressB ..,room,?_⟩
  have hi : b.title (v.node z.mark ((t).e + (v.cut (drift p)).val)) = (reel C z H).cell :=
    (congrArg (fun d => b.title (v.node z.mark d)) (t).diff.symm).trans cap.title
  rw [title_node_plus,drift,v.cut_poleMix] at hi
  erw [pin_lin,hj,bear p] at hi
  simpa only [TCell.shift_shift,add_neg_cancel,TCell.shift_zero] using!
    congrArg (·.shift (-LegTwist.unary w.j p.shoot.p.val)) hi

include hi hj

lemma engraving :
    b.engrave.lin (v.cut (seamMix p.shoot.pad)).val = p.branch.padTwist p.Y := by
  rw [v.cut_seamMix]
  have e := congrArg Subtype.val (seam_eng v.j v.i p.shoot.pad)
  rw [hi,hj, ← p.root] at e
  apply e.trans
  change LegTwist.pair _ _ (w.spoke.pad (w.spoke.mass - p.n)) = _
  rw [← p.spoke]
  rfl

lemma middle (low : b.Caption (t).lo (reel C z p.Y.pane)) :
    b.title (t).mid = (reel C z p.Y.pane).cell.shift (p.branch.padTwist p.Y) := by
  exact (title_node_plus _ _ _ _).trans (congrArg₂ TCell.shift low.title (engraving p hi hj))

lemma walk (low : b.Caption (t).lo (reel C z p.Y.pane))
    (cover : b.W.Covers (p.Y.axes C) ()) :
    b.W.Enact (X := reel C z p.Y) (Y := reel C z p.Y.pane) ()
      (b.title (t).mid) (b.title (t).gate) (b.title (t).lock) p.spill := by
  have mid : b.title (t).mid = p.branch.midCell p.Y (reel C z p.Y).cell setback :=
    middle p hi hj low
  have gate : b.title (t).gate = p.branch.gateCell p.Y (reel C z p.Y).cell setback := by
    refine (title_patch _ _).trans (congrArg₂ TCell.cut mid ?_)
    change b.engrave.cut (v.cut (seamMix (spokeCut w.spoke))) = _
    rw [v.cut_seamMix,seam_eng,hj,hi,← p.root,← p.spoke]
    rfl
  have point : b.engrave.cut (v.cut (poleMix (stripe p))) = p.branch.pinCut p.Y.pane := by
    rw [v.cut_poleMix,pin_eng,hj]
    apply congrArg (LegTwist.pinCut _)
    apply Subtype.ext
    change (stud _ p.n).val = |p.n| • _
    rw [coe_stud _ p.solo.nn,abs_of_nonneg p.solo.nn]
  have raised : b.title (v.node z.mark (t).paid) = (setback).shift (p.branch.padTwist p.Y) := by
    refine (title_node_plus v _ (t).center (Twist.unary v.i (fee p).val)).trans ?_
    change (b.title (t).mid).shift _ = _
    rw [middle p hi hj low,pin_lin,fee,coe_stud _ (p.branch.cost_nonneg ..),hi,← p.root,
      paidReel,TCell.shift_shift,TCell.shift_shift,add_comm]
    rfl
  have lock : b.title (t).lock = p.branch.lockCell p.Y p.Y.pane setback :=
    (title_patch _ _).trans (congrArg₂ TCell.cut raised point)
  rw [mid,gate,lock]
  exact enact_remove p.run z.v.spare_ne.symm cover

omit hi hj in
lemma played {X Y : Ribbon} (r : X.Restrict Y)
    (x : X.Valid C) (y : Y.Valid C) (z) :
    (reel C z X).res (reel C z Y) = bandRes C X Y z := by
  rw [(r.tight x y _).bandRes_eq,r.res_app x y]

attribute [local irreducible] Γ
attribute [local instance_reducible] jet

lemma spring (c : BasinView v H z d) (M : ModuleCat.{0} ℤ) [Finite M] :
    Runs (X:=Post (b.studio M) v.i z.mark) v p.plan
      (c.toCaption.printIso M).inv
      ((C.R.eval.obj M).map p.out ≫ (c.toCaption.printIso M).inv) := by
  have xr : w.X.axes C ⊆ b.range := by
    have r : H.axes C ⊆ b.range := c.support
    rintro i (h|h)
    · by_cases e : i = w.X.star.root
      · exact ⟨_,hi.trans (e.trans w.root).symm⟩
      have m := w.X.mem_leaves.mpr ⟨h,e⟩
      rw [w.solo.one,Finset.mem_singleton] at m
      exact ⟨_,hj.trans m.symm⟩
    exact r (w.front (fun L => i ∈ L.axes C) (.inr h))
  have yr : p.Y.axes C ⊆ b.range := by
    rintro i (h|h)
    · rw [p.lift.star] at h; exact xr (.inl h)
    by_cases e : i ∈ p.Y.leaves
    · rw [p.solo.one,Finset.mem_singleton] at e
      exact ⟨_,hj.trans e.symm⟩
    rw [p.lift.fixed _ e] at h; exact xr (.inr h)
  have low := lo p hj c.toCaption ((p.Y.live_pane _).trans yr)
  have x : b.Caption (t).entrance (reel C z p.Y) := by
    change b.Caption (v.patch _ (seamMix (spokeCut w.spoke)) _) _
    rw [← p.spoke]
    exact cap_one p.solo rfl (hi.trans p.root.symm) hj low yr
  have a : b.Caption (t).port (reel C z w.A) :=
    cap_one (w.solo.shrink w.a w.va) (w.a.paneEq.symm.trans w.pane)
      hi hj c.toCaption ((w.a.live _).ge.trans xr)
  have brake : b.Caption (t).side (reel C z p.brake) :=
    cap_one (p.solo.shrink p.brake_shrink p.brake_valid) p.brake_shrink.paneEq.symm
      (hi.trans p.root.symm) hj low ((p.brake_shrink.live _).ge.trans yr)
  rw [← plan p v d,Pulse.out,← played p.exit.restrict p.solo.board.valid w.board.valid]
  refine gush M t c.toCaption low x a brake p.inLow p.spill ?_ ?_
    (walk p hi hj low ⟨inferInstanceAs (Subsingleton Unit),yr⟩)
  · rw [played (p.rise.trans w.a.ret) p.solo.valid w.va,
      played w.visit w.board.valid w.va]
    exact p.yes
  rw [played p.brake_shrink.ret p.solo.valid p.brake_valid]
  exact p.no

end Spring
end BSD.P3.Raw.Cabin

namespace BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Raw P5 PF

variable {C : Context} {H : Ribbon} {z : Zone} {J : Type}
variable (h : H.Board C) (w : J → Current C H z) (p : ∀ x, Pulse (w x))

def panel : Panel ℝ J := ⟨H.star.root,fun x => (w x).j,fun x => (w x).ne⟩

lemma pulse_scene [Fintype J] :
    Scene (panel w) z.mark (fun x => (p x).plan) (fun x => h.turn (p x).out) := by
  have block : C.Block (Set.range (panel w).j) := by
    refine ⟨Set.finite_range _,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (w x).solo.valid.subset (.inl ((w x).X.mem_leaves.mp (w x).solo.mem).1)
  obtain ⟨b,r⟩ := Cabin.exists_cabin (block.union (Context.Block.union
    ⟨h.valid.finite,h.valid.subset⟩ ⟨Box.finite_live _,(h.plain z).live⟩))
  have room : H.axes C ⊆ b.range := fun _ a => r (.inr (.inl a))
  have hou : b.Housed (panel w) :=
    ⟨room (.inl H.star.root_mem),fun x => r (.inl ⟨x,rfl⟩)⟩
  have hd : b.Seated (H.plate C z) :=
    ⟨fun _ a => r (.inr (.inr a)),(h.plain z).width⟩
  refine ⟨b,hou,hd,fun M _ => ⟨b.printing.screen M,fun x => ?_⟩⟩
  obtain ⟨d,c⟩ := Cabin.exists_view (hou.panel.pair x) h room (b.k_axis hou.i) z hd
  exact c.pull h hd (Cabin.Spring.spring (p x) (b.k_axis hou.i)
    (b.k_axis (hou.j x)) c M)

lemma leaf_plate (w : Current C H z) :
    (H.plate C z w.j).width = w.X.width w.j := by
  rw [w.width,plate,w.board.valid.frameRect_ne _ _ _ w.ne]
  rfl

end BSD.P4.Ribbon

namespace BSD.P4.Ribbon
open _root_.CategoryTheory CategoryTheory SharedCat P2 P3.Raw P5 PF
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ} {H : I → Ribbon} {z : I → Zone}
variable {J : I → Type} [∀ i, Fintype (J i)]
variable {w : ∀ i, J i → Current C (H i) (z i)}

structure Eddy (u : I → ℝ) (w : ∀ i, J i → Current C (H i) (z i)) : Prop where
  zone : Zone.Small u z
  board : ∀ i, (H i).Board C
  skinny : Skinny C u H
  card : Lin u (fun i => Fintype.card (J i))
  inj : ∀ i, Function.Injective (fun x => (w i x).j)
  geo : Geo (u ∘ Sigma.fst) (fun a => (w a.1 a.2).X)
  guard : ExpLin (u ∘ Sigma.fst) (fun a => (w a.1 a.2).gain.val.width)

lemma Eddy.pulse (e : Eddy u w) (p : ∀ i x, Pulse (w i x))
    (less : ExpLin (u ∘ Sigma.fst) (fun a =>
      ((w a.1 a.2).spoke.mass - (p a.1 a.2).n)⁻¹)) :
    SubQ u (fun i => nprod Finset.univ (fun x => (p i x).out)) := by
  have fee := Shoot.costs (s:=fun a : Sigma J => (p a.1 a.2).shoot)
    (r:=fun a => (w a.1 a.2).request)
    (e.geo.spoke (fun a => (w a.1 a.2).solo.mem))
    ((ExpLin.const _ 3).of_le' fun _ =>
      (abs_of_nonneg (Nat.cast_nonneg _)).le.trans (by norm_cast; exact Place.size_spare _))
    (e.geo.width _) less e.guard
  have cost := freeze (a:=fun i => panel (w i))
    (e.skinny.slim_plate e.zone) e.card e.inj
    (fun i => width_plate ..)
    (fun i x => (p i x).shoot.bill (w i x).request)
    (fun i x => by
      rw [show (panel _).j x = (w i x).j from rfl,leaf_plate]
      exact (p i x).shoot.paid (w i x).ok)
    (fun i x => (p i x).shoot.fresh (w i x).ok (z i).spare) fee
    (fun i => pulse_scene (e.board i) _ (p i))
  have eq i := ((e.board i).eq (z i)).symm
  apply Affordable.of_eq_square eq eq cost
  intro i; rw [← Board.turn_nprod,Board.turn]
  simp

end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
