module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Slot
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Local
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C07.A.NetBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Rectangle

/-!
# Event detectors

A detector consists of two vertical axis packets, two horizontal,
and a vertical subbox kernel. We can intersect detectors on suitable
loci to recover event kernels. A detector on a full box at selected
depths witnesses that a kernel projects to zero in a four-packet rectangle.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired.Leg

open SF Cones Sheet Coh

variable {p : Finset Pos} {T : Tower} {W : Coh} [W.Coords] [EvalTheory]
  {P : GoodSet} [W.RRegular P] {v : VMark T .M W P} {m : Matchup T W Site}
  {L : Leg v p m} {K : ℝ} {u : HMat ℕ}

variable (L)

abbrev active := yAxes L.seat.pin.pair

abbrev Gen (r : Grant Site) := L.event.Generator L.k.B L.active r

def net (u : HMat ℕ) : Net Site W.C.Cut :=
  (v.loom u L.target).locNet L.k.B 1 m.p m.d

abbrev detector (u) := (L.net u).rect (pairing p) L.active

def vRect (u) (r : Grant Site) :=
  L.vPacket u L.seat.pin.x.b (r.g L.seat.pin.x.b) (r.y L.seat.pin.x.b) ⊔
  L.vPacket u L.seat.pin.y.b (r.g L.seat.pin.y.b) (r.y L.seat.pin.y.b)

def hRect (r : Grant Site) :=
  L.hPacket L.seat.pin.x.a (r.g L.seat.pin.x.b) (r.z L.seat.pin.x.b) ⊔
  L.hPacket L.seat.pin.y.a (r.g L.seat.pin.y.b) (r.z L.seat.pin.y.b)

lemma xb : L.seat.pin.x.b ∈ yAxes p := b_mem_yAxes.mpr L.seat.pin.x_mem
lemma yb : L.seat.pin.y.b ∈ yAxes p := b_mem_yAxes.mpr L.seat.pin.y_mem
lemma xa : L.seat.pin.x.a ∈ zAxes p := a_mem_zAxes.mpr L.seat.pin.x_mem
lemma ya : L.seat.pin.y.a ∈ zAxes p := a_mem_zAxes.mpr L.seat.pin.y_mem

lemma bne : L.seat.pin.x.b ≠ L.seat.pin.y.b := Pos.b_injective.ne L.seat.pin.ne
lemma ane : L.seat.pin.x.a ≠ L.seat.pin.y.a := Pos.a_injective.ne L.seat.pin.ne

lemma active_eq : L.active = {L.seat.pin.x.b, L.seat.pin.y.b} := by
  rw [active, Pin.pair, yAxes, Finset.image_insert, Finset.image_singleton]

lemma event_active : L.event.Valid L.k.B L.active :=
  L.k.valid_event (Finset.Subset.refl _)

lemma active_sub : L.active ⊆ yAxes p := yAxes_mono L.seat.pin.pair_subset

namespace Ready

variable {L} (H : L.Ready K) {i : ℕ}
include H

lemma good : T.E.Good m.p := H.ses.goodE _ H.prime

lemma vobj (hu : u.DP (yAxes p)) :
    L.vert.obj u = (W.place m.p).red m.d (v.q.S u L.k.B 1) :=
  congrArg _ (H.v_obj hu)

lemma vfam (hu : u.DP (yAxes p)) :
    IsFanFam ⊥ (L.vert.obj u).full (yAxes p) u.diagonal (L.vPacket u) := by
  rw [H.vobj hu]
  exact H.ses.strong.full.spec_fam hu.wallPD.valid hu.pd hu.diag H.prime H.pos.le _ _

lemma vRect_le (hu : u.DP (yAxes p)) (r) : L.vRect u r ≤ (L.vert.obj u).full :=
  sup_le (((H.vfam hu).fan L.xb).le_hi ..) (((H.vfam hu).fan L.yb).le_hi ..)

lemma vgaze : (L.vGaze m.finish).Valid (L.vert.obj m.finish) wide := by
  have c := (H.vfam H.finish_dp).compat L.xb L.yb L.bne
  rw [H.finish_diag L.seat.pin.pair_sw.left, H.finish_diag L.seat.pin.pair_sw.right] at c
  exact ⟨H.k.s_pos',c⟩

lemma hfam [HJetAPI] :
    IsFanFam ⊥ (L.axisH L.target).full (zAxes p) L.target.diagonal L.hPacket :=
  W.fam_hdyAt _ H.good H.pos.le H.target_dp (Finset.Subset.refl _) (fun _ => H.seat.color_mem)

lemma hRect_le [HJetAPI] (r) : L.hRect r ≤ (L.axisH L.target).full :=
  sup_le ((H.hfam.fan L.xa).le_hi ..) ((H.hfam.fan L.ya).le_hi ..)

lemma hgaze [HJetAPI] : L.hGaze.Valid (L.axisH L.target) 100 := by
  have c := H.hfam.compat L.xa L.ya L.ane
  rw [H.target_diag L.seat.pin.pair_sw.left, H.target_diag L.seat.pin.pair_sw.right] at c
  exact ⟨H.k.c_pos',c⟩

lemma net_hi (hu : u.DP (yAxes p)) :
    (L.net u).hi = ((L.vert.obj u) * L.axisH L.target).full := by
  rw [H.vobj hu, axisH, Place.red_mul_red]; rfl

section
variable [HorizontalAPI]

private lemma hbun : W.Bundle (W.horiz T.E L.target) :=
  (W.neutral_horiz T.E H.target_dp.toPD).bundle

private lemma box (hu : u.DP (yAxes p)) (A) :
    ∃ x ≤ (L.vert.obj u).full, (L.net u).box A = x * (L.axisH L.target).full := by
  unfold net
  have typed : (W.η.arr ((v.loom u L.target).R.res L.k.B A 1)).src =
      W.η.ob ((v.loom u L.target).R.S L.k.B 1) :=
    (W.η.arr_on (((W.isRF (v.q.X u)).res_hom L.k.B A).on 1)).src
  have h : W.Host ((v.loom u L.target).R.S L.k.B 1)
      (W.η.arr ((v.loom u L.target).R.res L.k.B A 1)).ker :=
    ⟨v.q.bundle_S .., by rw [← typed]; exact Arr.ker_le_full _⟩
  rw [Loom.locNet_box _ H.pos.le h H.hbun, H.vobj hu]
  exact ⟨_, ((W.extended _).dom h).spec_le H.pos.le, rfl⟩

lemma net_y (hu : u.DP (yAxes p)) (hi : i ∈ yAxes p) (g d) :
    (L.net u).y i g d = L.vPacket u i g d * (L.axisH L.target).full := by
  unfold net
  rw [Loom.locNet_y _ H.pos.le ⟨v.q.bundle_S ..,
    H.ses.strong.full.le hu.wallPD.valid (.axis hi) ..⟩ H.hbun]
  rfl

variable [HJetAPI]

lemma net_z (hu : u.DP (yAxes p)) (hi : i ∈ zAxes p) (g d) :
    (L.net u).z i g d = (L.vert.obj u).full * L.hPacket i g d := by
  unfold net
  rw [Loom.locNet_z _ H.pos.le (v.q.bundle_S ..) ⟨H.hbun,
    (((W.fam_hdy T.E H.target_dp (Finset.Subset.refl _) (fun _ => H.seat.color_mem)).fan hi).le_hi ..)⟩,
    H.vobj hu]
  rfl

lemma detector_eq (hu : u.DP (yAxes p)) (r) :
    L.detector u r = (L.net u).box r.b ⊔
      (L.vert.obj u).cross (L.axisH L.target) (L.vRect u r) (L.hRect r) := by
  rw [detector, Net.rect, L.active_eq, fjoin_insert, fjoin_singleton]
  simp only [pairing_tag, pairing_j, mate_b]
  rw [H.net_y hu L.xb, H.net_y hu L.yb, H.net_z hu L.xa, H.net_z hu L.ya,
    Ob.cross, vRect, hRect, Cut.sup_mul_cut, Cut.mul_sup_cut]
  ac_rfl

lemma detector_cross (hu : u.DP (yAxes p)) (r) :
    ∃ x ≤ (L.vert.obj u).full,
      L.detector u r = (L.vert.obj u).cross (L.axisH L.target) x (L.hRect r) := by
  obtain ⟨x,b,e⟩ := H.box hu r.b
  refine ⟨x ⊔ L.vRect u r, sup_le b (H.vRect_le hu r), ?_⟩
  rw [H.detector_eq hu, e, Ob.cross, Ob.cross, Cut.sup_mul_cut, sup_assoc]

end

variable [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete] [VMark.PECTheory]

lemma law (hu : u.DP (yAxes p)) :
    (L.net u).Law L.k.B (.diag (yAxes p) (zAxes p) u L.target)
      W.charge (m.d * (v.loom u L.target).mult) (pairing p) :=
  (H.pec.loom hu H.target_dp (pairing_valid _) (pairing_signed _)).loc
    _ _ H.prime H.pos.le

lemma cut_net (hu : u.DP (yAxes p)) :
    L.cut L.target u = (L.net u).event L.k.B (pairing p) L.event :=
  H.events.spec_dp L.event_valid hu H.target_dp H.prime H.pos.le 1

lemma cut_detector (hu : u.DP (yAxes p)) {r} (hr : L.Gen r) :
    L.cut L.target u ≤ L.detector u r :=
  H.cut_net hu ▸ (H.law hu).event_le_rect L.active_sub L.event_active hr

lemma le_cut [PairedThm.{0,1}] (hu : u.DP (yAxes p)) {U : ℕ → Set Site}
    (inf : ∀ i ∈ L.active, (U i).Infinite)
    {x} (hx : x ≤ ((L.vert.obj u) * L.axisH L.target).full)
    (le : ∀ r, L.Gen r → (∀ i ∈ L.active, r.g i ∈ U i) → x ≤ L.detector u r) :
    x ≤ L.cut L.target u := by
  rw [H.cut_net hu, (H.law hu).paired.generation L.active_sub L.event_active inf]
  exact (H.law hu).le_span L.active_sub (fun _ hr => hr.1.1)
    (by rwa [H.net_hi hu]) (fun r hr => le r hr.1 hr.2)

lemma cut_rectangle [HorizontalAPI] [HJetAPI] (hu : u.DP (yAxes p)) {r} (hr : L.Gen r)
    (hb : r.b = L.k.B) :
    L.cut L.target u ≤ (L.vert.obj u).cross (L.axisH L.target) (L.vRect u r) (L.hRect r) := by
  apply (H.cut_detector hu hr).trans
  rw [H.detector_eq hu, hb, (H.law hu).grid.root]
  exact sup_le bot_le le_rfl

end Ready

def label (r : Grant Site) :=
  r.g L.seat.pin.y.b - L.mate (r.g L.seat.pin.x.b)

def quarter (j : Site) : Grant Site where
  b := L.k.B
  g i := if i = L.seat.pin.x.b then j else L.mate j
  y _ := L.k.s / 4
  z _ := L.k.c / 4

lemma label_quarter (j) : L.label (L.quarter j) = 0 := by
  simp only [label, quarter, ite_eq_right L.bne.symm, ite_eq_left, sub_self]

lemma vRect_quarter (u j) : L.vRect u (L.quarter j) = (L.vGaze u).rect j := by
  simp only [vRect, quarter, ite_eq_right L.bne.symm, ite_eq_left]
  rfl

lemma hRect_quarter (j) : L.hRect (L.quarter j) = L.hGaze.rect j := by
  simp only [hRect, quarter, ite_eq_right L.bne.symm, ite_eq_left]
  rfl

namespace Ready
variable {L} (H : L.Ready K)
include H

lemma quarter (j) : L.Gen (L.quarter j) := by
  have s := div_nonneg H.k.s_pos'.le (by norm_num : (0:ℝ) ≤ 4)
  refine ⟨⟨le_rfl, fun _ _ => s, fun _ _ => div_nonneg H.k.c_pos'.le (by norm_num)⟩,
    (L.k.event_allows ..).mpr fun i _ => (L.k.test_allows ..).mpr fun x hx => ?_⟩
  exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.1.2) s) le_rfl)
    (H.k.quarter.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hx.2.2 L.k.B.nuHi_pos.le) _))

lemma price {r} (hr : L.Gen r) {i} (hi : i ∈ L.active) :
    0 ≤ r.z i ∧ r.z i ≤ L.k.c := by
  have h := (L.k.test_allows ..).mp ((L.k.event_allows ..).mp hr.2 i hi)
    (r.b.hi,0) ⟨Band.hi_mem_cc, le_rfl, r.b.h_nonneg⟩
  simp only [mul_zero, sub_zero] at h
  exact ⟨hr.1.z i hi,
    (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hr.1.y i hi))).trans
      (h.trans H.k.level.le)⟩

lemma avoid :
    ∃ U : ℕ → Set Site, (∀ i ∈ L.active, (U i).Infinite) ∧
      ∀ r : Grant Site, (∀ i ∈ L.active, r.g i ∈ U i) → L.label r ≠ 0 := by
  let f := Infinite.natEmbedding Site
  refine ⟨fun i => if i = L.seat.pin.x.b then L.mate ⁻¹' Set.range (fun n => f (2*n))
    else Set.range (fun n => f (2*n+1)), ?_, ?_⟩
  · intro i _
    beta_reduce
    split
    · apply Set.Infinite.preimage _ (fun x _ => H.gauss.perm.2 x)
      exact Set.infinite_range_of_injective (fun _ _ h => by have := f.injective h; omega)
    · exact Set.infinite_range_of_injective (fun _ _ h => by have := f.injective h; omega)
  · intro r mem e
    simp only [L.active_eq, Finset.forall_mem_insert, Finset.mem_singleton,
      forall_eq, ite_eq_left, ite_eq_right L.bne.symm] at mem
    obtain ⟨⟨n,x⟩,⟨n',y⟩⟩ := mem
    have := f.injective (y.trans ((sub_eq_zero.mp e).trans x.symm))
    omega


/-- At each detector the horizontal rectangle is hit by a matched wall.
Its label is the difference between one site and the mate of the other. -/
lemma matched {r} (hr : L.Gen r) :
    ∃ (g : ℕ → Site) (d : ℕ → ℝ),
      MatchedWall T.E .M (zAxes p) (zAxes L.seat.pin.pair)
        (L.seat.row L.q) (L.label r).val (3 * L.k.c) (fun i => (g i).val) d ∧
      L.hRect r = (zAxes L.seat.pin.pair).sup (fun i => L.hPacket i (g i) (d i)) := by
  let idx (i) := (Function.invFun Pos.a i).b
  have ix (x : Pos) : idx x.a = x.b := congrArg Pos.b (Function.leftInverse_invFun Pos.a_injective x)
  have cost (i) (hi : i ∈ zAxes L.seat.pin.pair) :
      0 ≤ r.z (idx i) ∧ r.z (idx i) ≤ L.k.c := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    rw [ix]
    exact H.price hr (b_mem_yAxes.mpr hx)
  have sub := zAxes_mono L.seat.pin.pair_subset
  refine ⟨(fun i => r.g (idx i)), (fun i => r.z (idx i)),
    ⟨sub, fun i hi => H.seat.color_mem (sub hi), H.ray, (L.label r).property, H.rate_pos.le,
      fun i _ => (r.g (idx i)).property, ?_, fun i hi => (cost i hi).1, ?_⟩, ?_⟩
  · simpa only [ix, label] using H.gauss.wall (fun i => r.g (idx i))
  · apply (Finset.sum_le_sum fun i hi => (cost i hi).2).trans
    rw [Finset.sum_const, card_zAxes, L.seat.pin.card_pair, nsmul_eq_mul]
    push_cast
    linarith only [H.k.c_pos']
  · simp only [zAxes, Pin.pair, Finset.image_insert, Finset.image_singleton,
      Finset.sup_insert, Finset.sup_singleton, ix, hRect]

variable [HJetAPI]

lemma stroke_kills (j) : L.stroke.im ≤ L.hGaze.rect j := by
  obtain ⟨g,d,mat,eq⟩ := H.matched (H.quarter j)
  rw [L.label_quarter] at mat
  rw [← L.hRect_quarter, eq, stroke, L.short_eq]
  exact W.actAt_wall_matched T.E H.good H.pos.le H.target_dp
    (L.short_eq ▸ H.zpd H.zshort) mat

variable [T.Laws] [T.Levels] [T.Bridge] [MarkerAPI]

lemma seen [W.TorComplete] [VMark.PECTheory] (j) :
    L.player.cut m.finish ≤ L.player.endY.cross L.player.z (L.player.up.rect j) (L.player.across.rect j) := by
  apply sup_le
  · have le := H.cut_rectangle H.finish_dp (H.quarter j) rfl
    rw [L.vRect_quarter, L.hRect_quarter] at le
    exact le
  · rw [wall, Arr.im_mul, Ob.im_id]
    exact le_sup_of_le_right (mul_le_mul_right (H.stroke_kills j) _)

variable [LitMult.Arithmetic] [Tower.BaseMultAPI] [HWallsAPI] [WallDetTheory]

lemma turn {r} (hr : L.Gen r) (ne : L.label r ≠ 0) {s t} (pen : T.Pencil L.step s t) :
    Orients (L.axisH L.short) (L.axisH L.target) L.stroke (L.mark s) (L.mark t) (L.hRect r) := by
  obtain ⟨g,d,mat,eq⟩ := H.matched hr
  rw [eq, stroke, mark, mark, L.short_eq]
  have h := Switch.orients W (a := .M) (T := T) H.good H.pos (g := g) (j := 0) (j' := L.label r)
    H.buffer mat ne.symm pen
  exact h

lemma turn_detector (hu : u.DP (yAxes p)) {r} (hr : L.Gen r) (ne : L.label r ≠ 0)
    {s t} (pen : T.Pencil L.step s t) :
    (L.wall u).comap (L.detector u r) =
      ((L.vert.obj u).id * L.mark s).comap (L.detector u r) ⊓
      ((L.vert.obj u).id * L.mark t).comap (L.detector u r) := by
  obtain ⟨x,b,e⟩ := H.detector_cross hu r
  rw [e]
  refine ((H.turn hr ne pen).cross b).exchange (ℓ := W.charge.loc) ?_
  rw [Charge.loc_local, H.vobj hu, axisH, Place.red_mul_red]
  exact ((W.place m.p).tor_red H.pos.le _).strict

variable [W.TorComplete] [VMark.PECTheory] [PairedThm.{0,1}]

omit [MarkerAPI] [HJetAPI] [LitMult.Arithmetic] [Tower.BaseMultAPI] [HWallsAPI] [WallDetTheory] in
private lemma le_comap (hu : u.DP (yAxes p)) {B : W.C.Ob} {f : W.C.Arr}
    (on : f :ₒ B ⟶ (L.vert.obj u * L.axisH L.target)) (x : W.C.Cut) :
    x ≤ f.comap (L.cut L.target u) ↔
      x ≤ B.full ∧ ∀ r, L.Gen r → L.label r ≠ 0 → x ≤ f.comap (L.detector u r) := by
  rw [← on.src]
  constructor
  · exact fun h => ⟨h.trans (f.comap_le_full _), fun _ hr _ =>
      h.trans (f.comap_mono (H.cut_detector hu hr))⟩
  · rintro ⟨hx,h⟩
    obtain ⟨U,inf,avoid⟩ := H.avoid
    rw [← Arr.map_le_iff_le_comap hx]
    refine H.le_cut hu inf (on.tgt ▸ f.map_le_full _) ?_
    exact fun r hr g => (Arr.map_le_iff_le_comap hx).mpr (h r hr (avoid r g))

lemma wall_detect (hu : u.DP (yAxes p)) {s t} (pen : T.Pencil L.step s t) :
    (L.wall u).comap (L.cut L.target u) =
      ((L.vert.obj u).id * L.mark s).comap (L.cut L.target u) ⊓
      ((L.vert.obj u).id * L.mark t).comap (L.cut L.target u) := by
  have idn : (L.vert.obj u).id :ₒ L.vert.obj u ⟶ L.vert.obj u := by wt
  have mark (z) : L.mark z :ₒ L.axisH L.short ⟶ L.axisH L.target :=
    (W.place m.p).redArr_on m.d (W.mark_on ..)
  apply eq_of_forall_le_iff
  intro x
  rw [le_inf_iff, H.le_comap hu (f := L.wall u) (idn.mul L.stroke_on),
    H.le_comap hu (idn.mul (mark s)), H.le_comap hu (idn.mul (mark t))]
  constructor
  · rintro ⟨b,h⟩
    refine ⟨⟨b, ?_⟩, ⟨b, ?_⟩⟩ <;> intro r hr ne <;>
      specialize h r hr ne <;> rw [H.turn_detector hu hr ne pen] at h
    · exact h.trans inf_le_left
    · exact h.trans inf_le_right
  · rintro ⟨⟨b,h⟩,⟨_,k⟩⟩
    exact ⟨b,fun r hr ne => H.turn_detector hu hr ne pen ▸ le_inf (h r hr ne) (k r hr ne)⟩

variable [Pen.Steps] [VMark.JointTheory]

lemma switch : L.Exchange := by
  obtain ⟨s,t,pen⟩ := T.exists_pencil H.step
  exact H.exchange (fun _ hu dp => (H.wall_detect dp pen).trans (H.detect hu pen))

lemma plays : L.player.Plays where
  end_bundle := L.vertical_bundle _
  horiz_bundle := H.horiz_bundle
  horiz_pos := H.horiz_rank ▸ H.zRank_pos
  up := H.vgaze
  across := H.hgaze
  lex := (H.split_ex H.ztarget).toLex
  mid := H.mid_mem
  finish := H.finish_mem
  cut := Exchanges.lex H.switch
  seen := H.seen

end Ready
end OAI.NumberTheory.BSD.RADCOM.Paired.Leg
