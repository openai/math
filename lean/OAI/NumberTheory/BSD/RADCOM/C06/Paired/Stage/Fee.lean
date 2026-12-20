module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Approx
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Pricing
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetCost
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory

import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Sheet
import OAI.NumberTheory.BSD.RADCOM.C03.Quotient.Cost
import OAI.NumberTheory.BSD.RADCOM.Pencil.Wall.WallPD
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

/-!
# Cheap rectangles

The generic slot pen here is at tape coordinate 1. Use the tape
itself at coordinate box mass, so evaluation reaches slot at mass
by a generic iso. Follow by radial to 1, also generically iso.

On split diagonal widths this factors into the vertical map times
horizontal identity. Thus the pullback to generic tape of a matched
rectangular kernel is the cross of:
* pullback of vertical packet, equivalently pullback from slot at
  mass under evaluation alone;
* literal horizontal packet.

Per ambient rank both have vanishing quotient cost by packet prices
and horizontal jet estimates.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired.Stage

open SF HMat Cones Filter
open Sheet Sheet.Arr Sheet.Ob

variable {W : Coh}

/-- Natural transformation tape to unit-coordinate slot (generic). -/
def shine (k : Chamber) (r : Nat.Primes) (X : W.C.RF) : W.G.Arr :=
  W.η.arr (((X.slot k.B).rad r k.B.mass 1) ⊚ X.eval k.B k.B.mass)

variable {k : Chamber} {r : Nat.Primes}

/-- Well typed. -/
lemma shine_on {X : W.C.RF} (x : X.Valid) (k : Chamber) (r : Nat.Primes) :
    shine k r X :ₒ W.η.ob (X.T k.B.mass) ⟶ W.η.ob (X.S k.B 1) := by
  exact W.η.arr_on (((x.slot k.B).rad ..).comp (x.eval ..))

lemma shine_nat {X Y : W.C.RF} (x : X.Valid) (y : Y.Valid) {m}
    (h : X.IsHom Y m) (k : Chamber) (r : Nat.Primes) :
    W.η.arr (m (.slot k.B 1)) ⊚ shine k r X =
      shine k r Y ⊚ W.η.arr (m (.tape k.B.mass)) := by
  have a := (x.slot k.B).rad r k.B.mass 1
  have b := x.eval k.B k.B.mass
  have c := (y.slot k.B).rad r k.B.mass 1
  have d := y.eval k.B k.B.mass
  have e := h.on (.slot k.B 1)
  have f := h.on (.slot k.B k.B.mass)
  have g := h.on (.tape k.B.mass)
  rw [shine, shine, ← W.η.arr_compT, ← W.η.arr_compT, ← comp_assoc,
    (h.slot k.B).rad, comp_assoc, h.eval, comp_assoc] <;> wt

variable {P : GoodSet} [W.Coords]

lemma shine_right {X : W.C.RF} (x : X.Valid) (Z : W.C.Ob)
    (k : Chamber) (r : Nat.Primes) :
    shine k r (X.right Z) = shine k r X * (W.η.ob Z).id := by
  have a := (x.slot k.B).rad r k.B.mass 1
  have b := x.eval k.B k.B.mass
  change W.η.arr ((((X.slot k.B).rad r k.B.mass 1) * Z.id) ⊚
    (X.eval k.B k.B.mass * Z.id)) = _
  rw [← comp_mul_comp, comp_id, W.η.arr_mul, W.η.arr_id, shine] <;> wt

lemma shine_iso [SlotTheory] (g : k.Good) (hr : r ∈ P)
    {X : W.C.RF} (h : X.IsRF P) : (shine k r X).Iso := by
  have m := h.maxEval
  have e : (W.η.arr (X.eval k.B k.B.mass)).Iso :=
    ⟨m.eval_mono le_rfl, m.eval_epi le_rfl⟩
  have a := (h.valid.slot k.B).rad r k.B.mass 1
  have b := h.valid.eval k.B k.B.mass
  rwₒ [shine, W.η.arr_compT]
  exact (h.isogeny_rad hr k.B g.mass_le).generic.comp e (by wt)

section Rate

private def Pays (Z : W.C.Ob) (u : W.G.Cut) (d : ℝ) : Prop :=
  W.Reg Z u ∧ W.qdeg Z u ≤ W.r Z * d

omit [W.Coords] in
private lemma qdeg_nonneg {Z : W.C.Ob} (n : W.Neutral Z) {u} (h : W.Reg Z u) :
    0 ≤ W.qdeg Z u := by
  rw [Coh.qdeg, n.eq]
  exact sub_nonneg.mpr (n.le h)

private lemma pays_cross {Y Z : W.C.Ob} (m : W.Neutral Y) (n : W.Neutral Z)
    {u v : W.G.Cut} {a b : ℝ} (y : Pays Y u a) (z : Pays Z v b) :
    Pays (Y * Z) ((W.η.ob Y).cross (W.η.ob Z) u v) (a+b) := by
  refine ⟨y.1.cyl z.1, ?_⟩
  rw [y.1.qdeg_cross z.1, W.r_mul, mul_add, add_comm]
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_left (codim_le ..) (qdeg_nonneg m y.1))
    rw [mul_right_comm _ _ a]
    exact mul_le_mul_of_nonneg_right y.2 (W.r_nonneg _)
  · apply le_trans (mul_le_mul_of_nonneg_right (codim_le ..) (qdeg_nonneg n z.1))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left z.2 (W.r_nonneg _)

private lemma shine_packet [SlotTheory] {E : Curve} {X : W.C.RF}
    (g : k.Good) (hr : r ∈ P) (h : X.IsRF P)
    {a : ℝ} {σ : W.RFPacket E} (pkt : X.IsRFPacket P a σ)
    {t b d} (fee : Pays (X.S k.B k.B.mass) (σ k.B k.B.mass t b) d) :
    Pays (X.T k.B.mass) ((shine k r X).comap (σ k.B 1 t b)) d := by
  have rad := (h.valid.slot k.B).rad r k.B.mass 1
  have ev := h.valid.eval k.B k.B.mass
  have fan : FanMap (W.η.ob (X.S k.B k.B.mass)) (W.η.ob (X.S k.B 1))
      (W.η.arr ((X.slot k.B).rad r k.B.mass 1)) a (σ k.B k.B.mass) (σ k.B 1) :=
    ⟨W.η.arr_on rad, pkt.fan .., pkt.fan .., pkt.map_rad _ _ _ _⟩
  rwₒ [shine, W.η.arr_compT, comap_comp, fan.comap_of_mono
    (h.isogeny_rad hr k.B g.mass_le).generic.mono]
  refine ⟨(W.integral_eta (h.bundle_T ..) (h.bundle_S ..) ev).reg_comap fee.1, ?_⟩
  rw [h.rank_T, max_eq_left k.B.mass_nonneg, ← h.rank_S k.B k.B.mass]
  exact (sub_nonneg.mp (h.qdeg_eval (h.maxEval.eval_epi le_rfl) fee.1).1).trans fee.2

private lemma shine_cross [SlotTheory] {E : Curve} {X : W.C.RF}
    (g : k.Good) (hr : r ∈ P) (h : X.IsRF P)
    {a : ℝ} {σ : W.RFPacket E} (pkt : X.IsRFPacket P a σ)
    {Z : W.C.Ob} (n : W.Neutral Z)
    {t b d} (y : Pays (X.S k.B k.B.mass) (σ k.B k.B.mass t b) d)
    {v d'} (z : Pays Z v d') :
    Pays ((X.right Z).T k.B.mass)
      ((shine k r (X.right Z)).comap
        ((W.η.ob (X.S k.B 1)).cross (W.η.ob Z) (σ k.B 1 t b) v))
      (d + d') := by
  have on := shine_on h.valid k r
  rw [shine_right h.valid, ← on.tgt,
    comap_mul_id_cross (by rw [on.tgt]; exact (pkt.fan ..).le_hi t b) z.1.le, on.src]
  exact pays_cross (h.tape.neutral _) n (shine_packet g hr h pkt y) z

end Rate

variable {T : Tower} {h : Color} [W.RRegular P] {v : VMark T h W P} {K : ℝ}
  {p : Finset Pos} {A C : HMat ℕ}

section Joint

variable [T.Laws] [T.Levels] [T.Bridge]

/-- The joint RF at an arbitrary width. -/
abbrev family (v : VMark T h W P) (p : Finset Pos) (A : HMat ℕ) :=
  W.rf ((v.joint (zAxes p)).obj A)

omit [T.Laws] [T.Levels] in
lemma isRF (v : VMark T h W P) (p A) : (family v p A).IsRF P :=
  W.isRF _

variable [VMark.JointTheory]

lemma jointLaw (S : Session v p K) : v.JointLaw (yAxes p) (zAxes p) :=
  VMark.JointTheory.joint S.strong.toActions S.room.disjoint

variable [Coh.HorizontalAPI]

lemma family_split (S : Session v p K) (a : A.DP (yAxes p)) (c : C.DP (zAxes p)) :
    family v p (A+C) = (v.q.rf A).right (W.horiz T.E C) := by
  have hz : C ∈ (W.nmarker T (zAxes p)).dom := c.toPD
  have eq : ((W.nmarker T (zAxes p)).obj C).widen = W.horiz T.E C :=
    Pen.Narrow.widen_ob (W.neutral_horiz T.E c.toPD)
  rw [family, (jointLaw S).joint_product.obj (S.strong.pd.mem a.toPD) hz, S.strong.obj a,
    W.rf_star, eq]

lemma family_expand (S : Session v p K) (g : k.Good) (f : Split p A C) :
    family v p (k.expand p (A+C)) = (v.q.rf (k.s • A)).right (W.horiz T.E (k.c • C)) := by
  rw [f.expand]
  exact family_split S (f.y_scaled g) (f.z_scaled g)

lemma slot_obj (S : Session v p K) (g : k.Good) (f : Split p A C) :
    W.η.ob ((v.slot (zAxes p) k.B 1).obj (k.expand p (A+C))) = obj v k A C := by
  change W.η.ob ((family v p _).S k.B 1) = _
  rw [family_expand S g f]
  rfl

lemma tape_rank (S : Session v p K) (g : k.Good) (f : Split p A C) :
    W.r ((family v p (k.expand p (A+C))).T k.B.mass) = k.unit p * volume p (A+C) := by
  have l := isRF v p (k.expand p (A+C))
  rw [l.rank_T, max_eq_left k.B.mass_nonneg, ← l.rank_S k.B 1,
    ← obj_rank S g f, ← slot_obj S g f]
  rfl

end Joint

private def yRate {E : Curve} (K : ℝ) (t : E.dyadic) (α d : ℝ) (k : Chamber) :=
  K * PacketRF.coeff t (α / d) * (k.B.nuLo * (k.B.h / k.B.ell + k.s * d))

private def zRate {E : Curve} (t : E.dyadic) (d : ℝ) (k : Chamber) :=
  k.c * d * E.jetRate t

section

variable (S : Session v p K) (f : Split p A C) (g : k.Good)
    {x : Pos} (hx : x ∈ p) (t : (h.curve T.E).dyadic)
include S f g hx

private lemma pay_y [PacketRF.Pricing] (α : ℝ) :
    Pays ((v.q.rf (k.s • A)).S k.B k.B.mass)
      (v.q.axes (k.s • A) x.b k.B k.B.mass t (k.s * α))
      (yRate K t α (A.diagonal x.b) k) := by
  have a := f.y_scaled g
  have hy := b_mem_yAxes.mpr hx
  have y := PacketRow.axis hy
  have span : (k.s • A).span (yAxes p) (.unitRow x.b) = k.s * A.diagonal x.b := by
    rw [a.pd.span_unitRow (fun _ hij => a.diag hij) hy, diagonal_rat_smul]
  have d : k.s * α = (α / A.diagonal x.b) * (k.s • A).span (yAxes p) (.unitRow x.b) := by
    rw [span, mul_left_comm, div_mul_cancel₀ _ (f.y.pos hy).ne']
  refine ⟨S.strong.full.packet_reg a.wallPD.valid y _ _ _ _, ?_⟩
  rw [yRate, ← span, ← mul_assoc (K * _)]
  exact S.strong.full.qdeg_cut_le a.wallPD.valid a.pd y k.B t (.inl d)

private lemma pay_z [Coh.HorizontalAPI] [Coh.HJetAPI] [JetLaw]
    {β : ℝ} (hb : 0 < β) (hb' : β ≤ C.diagonal x.a) :
    Pays (W.horiz T.E (k.c • C))
      (W.hdy T.E h (k.c • C) x.a t (k.c * β))
      (zRate t (C.diagonal x.a) k) := by
  have c := f.z_scaled g
  have hz := a_mem_zAxes.mpr hx
  refine ⟨W.reg_hjet _ c hz (S.room.color hz) .., ?_⟩
  rw [zRate, ← diagonal_rat_smul]
  refine W.qdeg_hjet_le T.E c hz h t (mul_pos g.c_pos' hb) ?_
  rw [diagonal_rat_smul]
  exact mul_le_mul_of_nonneg_left hb' g.c_pos'.le

variable [W.TorComplete] [LoomTheory]

omit hx in
private lemma rect_eq (α β : ℝ) :
    rect v k p A C x α β t =
      (W.η.ob ((v.q.rf (k.s • A)).S k.B 1)).cross (W.η.ob (W.horiz T.E (k.c • C)))
        (v.q.axes (k.s • A) x.b k.B 1 t (k.s * α))
        (W.hdy T.E h (k.c • C) x.a t (k.c * β)) := by
  have e : (net v k A C).box k.B = ⊥ := (law S g f).grid.root
  change (net v k A C).box k.B ⊔ (net v k A C).y x.b t (k.s * α) ⊔
    (net v k A C).z (mate x.b) t (k.c * β) = _
  rw [e, bot_sup_eq, mate_b]
  rfl

end

variable [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete]
variable [Coh.HorizontalAPI] [Coh.HJetAPI] [JetLaw] [VMark.JointTheory]
variable [LoomTheory] [SlotTheory] [PacketRF.Pricing]

private lemma fee (S : Session v p K) (f : Split p A C) (g : k.Good) (hr : r ∈ P)
    {x : Pos} (hx : x ∈ p) (α : ℝ) {β : ℝ} (hb : 0 < β) (hb' : β ≤ C.diagonal x.a)
    (t : (h.curve T.E).dyadic) :
    Pays ((family v p (k.expand p (A+C))).T k.B.mass)
      ((shine k r (family v p (k.expand p (A+C)))).comap (rect v k p A C x α β t))
      (yRate K t α (A.diagonal x.b) k + zRate t (C.diagonal x.a) k) := by
  have a := f.y_scaled g
  rw [family_expand S g f, rect_eq S f g]
  exact shine_cross g hr (W.isRF _)
    (S.strong.full.packet a.wallPD.valid a.pd (.axis (b_mem_yAxes.mpr hx)))
    (W.neutral_horiz T.E (f.z_scaled g).toPD)
    (pay_y S f g hx t α) (pay_z S f g hx t hb hb')

open scoped Topology

/-- The full chamber cut, pulled back to the tape by `shine`, admits
approximation by cheap families. -/
lemma tape_clear [PairedThm.{0,1}] (S : Session v p K) (f : Split p A C)
    {L : Filter ℕ} {k : ℕ → Chamber} (shr : Chamber.Shrinks L k) (hr : r ∈ P) :
    AlmostCheap L (fun n => (k n).unit p)
      (fun n => (family v p ((k n).expand p (A+C))).T (k n).B.mass)
      (fun n => (shine (k n) r (family v p ((k n).expand p (A+C)))).comap
        (cut v (k n) p p A C)) := by
  have floor : Floor L (fun n => (k n).unit p)
      (fun n => (family v p ((k n).expand p (A+C))).T (k n).B.mass) :=
    ⟨shr.good.mono (fun _ g => g.unit_pos p), .of_forall fun _ => W.neutral_tape ..⟩
  refine almostCheap S f shr floor
    (shr.good.mono fun _ g => shine_iso g hr (isRF ..)) ?_
  intro x hx α β _ _ hb hb' t
  have hy : Tendsto (fun n => yRate K t α (A.diagonal x.b) (k n)) L (𝓝 0) := by
    simpa only [yRate, mul_zero] using (shr.packet (A.diagonal x.b)).const_mul
      (K * PacketRF.coeff t (α / A.diagonal x.b))
  have hz : Tendsto (fun n => zRate t (C.diagonal x.a) (k n)) L (𝓝 0) := by
    simpa only [zRate, zero_mul] using (shr.c.mul_const (C.diagonal x.a)).mul_const
      ((h.curve T.E).jetRate t)
  have tend := ((hy.add hz).const_mul (volume p (A+C))).neg
  rw [add_zero, mul_zero, neg_zero] at tend
  apply Cheap.of_lower floor tend
  filter_upwards [shr.good, floor.neutral] with n g neutral
  obtain ⟨reg, le⟩ := fee S f g hr hx α hb hb' t
  rw [Coh.qdeg, neutral.eq, zero_sub, tape_rank S g f, mul_assoc] at le
  refine ⟨reg, ?_⟩
  rw [le_div_iff₀' (g.unit_pos p), mul_neg, neg_le]
  exact le

end OAI.NumberTheory.BSD.RADCOM.Paired.Stage
