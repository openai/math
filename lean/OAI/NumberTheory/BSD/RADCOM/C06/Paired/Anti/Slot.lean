module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Geometry
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Augment
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD

import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Vertical
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Place
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals

/-! Vertical lanes through the event pencil. -/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired.Leg

open SF Sheet Coh

variable {p : Finset Pos} {T : Tower} {W : Coh} [W.Coords] [EvalTheory]
  {P : GoodSet} [W.RRegular P] {v : VMark T .M W P} {m : Matchup T W Site}
  {L : Leg v p m} {K : ℝ} {u c : HMat ℕ}

lemma event_valid (L : Leg v p m) :
    L.event.Valid L.k.B (yAxes p) :=
  L.k.valid_event L.seat.pin.pair_subset

lemma stroke_on (L : Leg v p m) :
    L.stroke :ₒ L.axisH L.short ⟶ L.axisH L.target :=
  W.actAt_on ..

lemma wall_hom (L : Leg v p m) :
    (L.split L.short).HomOn (L.split L.target) L.wall L.lane :=
  (Pen.HomOn.refl L.vert L.lane).tensR L.stroke_on

@[expose] def mark [T.CoreBridge] (L : Leg v p m) (t : T.A) :=
  (W.place m.p).redArr m.d (W.mark T L.short L.target t)

variable [T.CoreBridge] in
@[expose] def Exchange (L : Leg v p m) : Prop :=
  Exchanges (L.split L.short) (L.split L.target) (L.cut L.short) (L.cut L.target) L.wall

namespace Ready

variable (H : L.Ready K)
include H

lemma penY : (v.vertical L.k.B 1).PD (yAxes p) :=
  H.ses.strong.vertical_pd ..

lemma split_supp (c) : (L.split c).supp = yAxes p := H.penY.supp

lemma vert_sub : L.lane ⊆ (v.vertical L.k.B 1).dom :=
  fun _ hu => H.penY.mem (H.pd hu)

variable [T.Laws] [T.Levels] [T.Bridge]

section
variable [VMark.PECTheory] [W.TorComplete]

lemma pec : v.PECLaw (yAxes p) (zAxes p) 1 :=
  H.ses.strong.pec H.ses.goodE H.ses.room

lemma events : v.EventCuts (yAxes p) (zAxes p) 1 (pairing p) :=
  H.pec.events (pairing_valid _) (pairing_signed _)

lemma generic_stable : L.slot.gen.Stable L.generic :=
  (H.events.pec L.event_valid 1).flat.toStable

private lemma slot_spec :
    (v.slot (zAxes p) L.k.B 1).SpecPEC L.slot.dom L.generic (W.place m.p) m.d :=
  (H.ses.strong.spec_pec H.ses.goodE H.ses.room H.prime H.pos.le).event
    (pairing_valid _) (pairing_signed _) L.event_valid 1

lemma slot_ex : L.slotRed.Ex := H.slot_spec.fine.toEx

lemma kernel_flat : L.slotRed.FlatCut L.kernel := H.slot_spec.flat

end

variable [VMark.JointTheory]

private lemma joint_law : v.JointLaw (yAxes p) (zAxes p) :=
  H.ses.strong.jointLaw (axes_disjoint ..)

private lemma joint :
    ((v.slot (zAxes p) L.k.B 1).red (W.place m.p) m.d).Joint
      ((v.vertical L.k.B 1).red (W.place m.p) m.d)
      ((W.marker T (zAxes p)).red (W.place m.p) m.d) :=
  (H.joint_law.slot_product ..).toJoint.red _ _

private lemma slot_supp : L.slotRed.supp = yAxes p ∪ zAxes p :=
  (H.joint_law.slot_pd L.k.B 1).supp

variable [MarkerAPI]

private lemma slice_eq (hc : L.Zside c) :
    (L.slotRed.slice (yAxes p) c).EqOn (L.split c) L.lane := by
  have z := W.marker_pd T (zAxes p)
  have e := (H.joint.slice_left (z.toAct.red ..) (z.mem (H.zpd hc))).mono H.vert_sub
  exact ⟨e.obj, e.map⟩

lemma split_obj (hu : u ∈ L.lane) (hc : L.Zside c) :
    L.slotRed.obj (u+c) = (L.split c).obj u :=
  (H.slice_eq hc).obj hu

private lemma zmap (hu : u ∈ L.lane) {t} (ht : t ∈ T.H L.step) :
    L.slotRed.map (u + L.short) (u + L.target) t =
      (L.vert.obj u).id * (W.place m.p).redArr m.d (W.mark T L.short L.target t) :=
  H.joint.map_right (H.penY.toAct.red ..) (H.vert_sub hu)
    ((W.marker_pd T _).mem (H.zpd H.zshort))
    ((W.marker_pd T _).mem H.target_dp.toPD)
    (by rwa [L.short_eq, sub_sub_cancel])

variable [VMark.PECTheory] [W.TorComplete]

lemma split_ex (hc : L.Zside c) : (L.split c).Ex :=
  (H.slice_eq hc).symm.ex
    (H.slot_ex.slice (H.slot_supp ▸ Finset.subset_union_left) _)
    (H.split_supp _).subset
    (fun _ hu => ⟨H.domain.width hu, H.slot_mem hu hc⟩)
    (H.split_supp _ ▸ H.domain)

lemma cut_flat (hc : L.Zside c) : (L.split c).FlatCut (L.cut c) :=
  (H.kernel_flat.slice ..).change (fun _ hu => ⟨H.domain.width hu, H.slot_mem hu hc⟩)
    (H.slice_eq hc)

lemma detect (hu : u ∈ L.lane) {s t} (pen : T.Pencil L.step s t) :
    ((L.vert.obj u).id * L.mark s).comap (L.cut L.target u) ⊓
    ((L.vert.obj u).id * L.mark t).comap (L.cut L.target u) = L.cut L.short u := by
  rw [mark, mark, ← H.zmap hu pen.left, ← H.zmap hu pen.right, cut, cut]
  have a := H.slot_mem hu H.zshort
  have b := H.slot_mem hu H.ztarget
  rw [← L.rise, ← add_assoc] at b ⊢
  exact le_antisymm (H.kernel_flat.detect a b H.step pen) (le_inf
    (H.kernel_flat.le_comap a b (by simpa using pen.left))
    (H.kernel_flat.le_comap a b (by simpa using pen.right)))

lemma exchange [Pen.Steps] (pull : ∀ u : HMat ℕ, u ∈ L.lane → u.DP (yAxes p) →
    (L.wall u).comap (L.cut L.target u) = L.cut L.short u) :
    L.Exchange :=
  Exchanges.of_cofinal rfl (H.split_ex H.zshort).toLex (H.split_ex H.ztarget)
    (H.cut_flat H.zshort) (H.cut_flat H.ztarget) L.wall_hom Set.inter_subset_left
    (H.split_supp L.short ▸ H.cofinal) (fun u hu => pull u hu.1 hu.2)


omit [VMark.JointTheory] [MarkerAPI] in
private lemma bill_unit (hm : u ∈ L.slot.dom) :
    m.ω.len.gap (L.slotRed.obj u).full (L.kernel u) =
      m.d * ((L.slot.gen.obj u).quot (L.generic u)).rk := by
  have bun : W.Bundle (L.slot.obj u) := W.bundle_vertex _ _
  have le := H.generic_stable.le hm
  have dom := (W.extended m.p).dom ⟨bun, le⟩
  rw [LocLen.gap, inf_of_le_right (H.kernel_flat.le hm), Ob.rk_quot le, mul_sub]
  congr 1
  · change m.ω.len ((W.place m.p).red m.d _).full = _
    rw [← (W.place m.p).spec_full H.pos.le bun]
    exact m.ω.len_spec H.pos.le (bun.dom_full _)
  · exact m.ω.len_spec H.pos.le dom

private lemma fee {A C : HMat ℕ} (ha : A.On (yAxes p)) (hc : C.On (zAxes p))
    (hu : L.k.s • A ∈ L.lane) (hz : L.Zside (L.k.c • C)) :
    m.ω.len.gap ((L.split (L.k.c • C)).obj (L.k.s • A)).full
        (L.cut (L.k.c • C) (L.k.s • A)) =
      m.d * L.k.unit p * L.reading (A + C) := by
  change _ = _ * (_ / _)
  rw [← H.split_obj hu hz, cut, H.bill_unit (H.slot_mem hu hz), mul_assoc,
    mul_div_cancel₀ _ (H.k.unit_pos p).ne', L.k.expand_split ha hc]
  rfl

omit [VMark.PECTheory] [W.TorComplete] in
lemma split_local (hu : u ∈ L.lane) (hc : L.Zside c) :
    m.ω.len.Local ((L.split c).obj u).full := by
  rw [← H.split_obj hu hc]
  exact m.ω.local_full ((W.place m.p).local_red H.pos.le _)

lemma cost_eq (e : L.Exchange) (wu : u.On (yAxes p)) (hu : L.k.s • u ∈ L.lane) :
    L.player.cost (L.k.s • u) =
      m.d * L.k.unit p * L.seat.bill L.q L.reading u := by
  rw [Seat.bill, mul_sub, ← H.fee wu H.seat.target_dp.on hu H.ztarget,
    ← H.fee wu (H.seat.short_width H.coeff).on hu H.zshort]
  exact Exchanges.gap e hu (H.split_local hu H.zshort) (H.split_local hu H.ztarget)

end Ready

lemma vertical_bundle (L : Leg v p m) (u) : W.Bundle (L.vertical.obj u) :=
  W.bundle_vertex _ _

namespace Ready

variable (H : L.Ready K)
include H

lemma v_obj (hu : u.DP (yAxes p)) : L.vertical.obj u = v.q.S u L.k.B 1 :=
  congrArg (W.vertex P (.slot L.k.B 1)).ob (H.ses.strong.obj hu)

lemma vert_rank {a : ℚ} (ha : 0 < a) :
    W.r (L.vertical.obj (L.k.s • L.seat.Y a)) = L.yRank * (a : ℝ)^2 := by
  have dp := (H.seat.dpY ha).rat_smul H.k.s_pos
  rw [H.v_obj dp]
  change (v.q.gS _ _ _).rk = _
  rw [H.ses.strong.full.rk_gS dp.wallPD.valid, yRank,
    dp.pd.restr.detP_eq, det_y dp, volY_rat_smul, H.seat.volY_eq]
  ring

variable [T.CoreBridge]

lemma rank_final : W.r (L.player.vert.obj m.finish) = L.yRank * (wide : ℝ)^2 := by
  rw [H.finish]
  exact H.vert_rank (by unfold wide; positivity)

variable [HorizontalAPI]

lemma horiz_bundle : W.Bundle L.player.horiz :=
  (W.neutral_horiz T.E H.target_dp.toPD).bundle

lemma horiz_rank : W.r L.player.horiz = L.zRank := by
  change W.r (W.horiz T.E L.target) = _
  rw [W.r_horiz _ H.target_dp.toPD, det_z H.target_dp, target, volZ_rat_smul,
    H.seat.volZ_eq, zRank, ← mul_assoc]
  norm_num

lemma cost_upper (u) :
    L.player.cost u ≤ m.d * (W.r (L.vertical.obj u) * L.zRank) := by
  have b := (L.vertical_bundle u).mul H.horiz_bundle
  unfold Player.cost
  change m.ω.len.gap ((W.place m.p).red m.d (L.vertical.obj u) *
    (W.place m.p).red m.d L.player.horiz).full _ ≤ _
  rw [Place.red_mul_red]
  apply le_trans (m.ω.len.gap_le
    (m.ω.local_full ((W.place m.p).local_red H.pos.le _)) _)
  rw [← Place.spec_full _ H.pos.le b, m.ω.len_spec H.pos.le (b.dom_full _),
    ← H.horiz_rank, ← W.r_mul]
  exact le_rfl

lemma cost_first :
    L.player.cost (L.k.s • L.seat.first) ≤
      m.d * (L.yRank * 101^2 * L.zRank) := by
  apply (H.cost_upper _).trans
  rw [Seat.first, H.vert_rank (by norm_num)]
  norm_num

end Ready
end OAI.NumberTheory.BSD.RADCOM.Paired.Leg
