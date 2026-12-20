module

public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Forecast
import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Bound
import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Hits
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Presentation
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.BoxAPI
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing
open Sheet Term

variable {s : Kit} [s.Law] {Y Z : s.N.Ob}

section Rectangle
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Pins I} {Q : Pins J}

/-- The rectangle product equality. -/
def Exact (X : HMat I) (U : Term s P Y) (V : Term s P Z) : Prop :=
  (U.zip V).rk X = U.rk X * V.rk X

theorem exact_place (U : Term s P Y) (C : Solo I K)
    {e : PinEmb P Q} (he : e.Free) {X} (hx : Q.Legal X)
    (h : Exact (X.select e.anc) U (C.room s P)) :
    Exact X (U.lift e) ((C.place e.anc).room s Q) := by
  rw [C.room_place s e, Exact, rk_cast]
  rw [show U.lift e = (U.lift e).cast rfl from rfl, zip_cast, rk_cast, rk_cast,
    ← lift_zip, rk_lift hx he, rk_lift hx he, rk_lift hx he]
  exact h

theorem exact_block (U : Term s P Y) (C : Solo J K)
    {X : HMat I} {A : HMat J} (hx : (P.enlarge J).Legal (X.block 0 A)) :
    Exact (X.block 0 A) (U.lift (P.mapEmb .inl))
      ((C.place .inr).room s (P.enlarge J)) := by
  let e := PinEmb.noPin (P.enlarge J) .inr
  let hsum := PinEmb.sum_inl P J
  have hb : hsum.anc.block X A = X.block 0 A := by
    change X.pull (QMat.select Sum.inl) + A.pull (QMat.select Sum.inr) = _
    hmat
  have hl : (X.block 0 A).select (P.mapEmb .inl).anc = X := by
    change (X.block 0 A).select Sum.inl = _
    hmat
  have hxl : P.Legal X := hl ▸ hx.select _
  have hxr : (Pins.empty J).Legal A := by
    rw [← show (X.block 0 A).select Sum.inr = A by hmat]
    exact hx.select e
  change Exact _ _ ((C.place e.anc).room _ _)
  rw [C.room_place s e, Exact, rk_cast,
    show U.lift _ = (U.lift _).cast rfl from rfl, zip_cast, rk_cast, rk_cast]
  let V := C.room s (.empty J)
  change (box _ e U V).rk _ = _
  have hr := rk_box (⊤ : Term s P 1) V hsum hxl hxr
  rw [hb, box_top_left, rk_lamp hx, rk_top hxl, s.rk_one, one_mul, one_mul] at hr
  rw [hr, rk_lift hx (P.free_mapEmb _), hl, ← hb]
  exact rk_box U V hsum hxl hxr

end Rectangle

namespace Rig

variable {D : Type} [Fintype D] {p : Params D} {a : Tune s p}
  {f : Frame D} (o : Rig f a)
  {X : HMat f.I}

abbrev tray := o.packet.room s o.P

theorem up_tray : o.gate.up o.tray = o.packet.room s o.Q := by
  ext c : 1
  have h := congrArg (fun t => Term.eval t c) (o.packet.room_place s o.gate.t.left)
  dsimp only at h
  rw [eval_cast] at h
  unfold packet at h
  rw [place_probes] at h
  exact h.symm

theorem exact_post (z : ℝ) (hx : o.Q.Legal (o.post z X)) (U : Term s f.P Y) :
    Exact (o.post z X) (o.gate.up (U.lift o.pe)) (o.gate.up o.tray) := by
  rw [up_tray]
  have h := hx.select (o.base.dockEmb D)
  have e : (o.post z X).select (o.base.dockEmb D).anc = _ := o.post_inl z X
  rw [e] at h
  have h' := exact_block U (probes s o.d (.refl o.K)) h
  rw [← e, place_probes] at h'
  have q := exact_place _ _ (o.base.free_dockEmb D) hx h'
  rw [place_probes] at q
  exact q

/-- Rank normalization is by the short window rank. -/
abbrev W := o.packet.area s (a.short o.n)
abbrev L := o.packet.area s (a.long o.n)
abbrev short := o.packet.send s (a.short o.n)
abbrev long := o.packet.send s (a.long o.n)

def turn (U : Term s f.P Y) : Term s o.Q (Y * o.W) :=
  o.gate.transfer (U.lift o.pe) o.tray o.L o.long o.W o.short

theorem pos (h : o.Ready) : 0 < o.W.rk :=
  (factor_pos s D a.θ_pos).trans_eq (h.tall.area_short h.pos).symm

theorem estimate (h : o.Ready) {r : ℝ} (hr : 1 ≤ r)
    (safe : o.Safe r) (first : a.Forecast o.n r) (last : a.Forecast o.n a.θ)
    (hx : o.P.Legal (o.pre r X)) (U : Term s f.P Y)
    {t : ℝ} (ht : t ∈ Set.Icc 0 Y.rk)
    (hm : |((U.lift o.pe).mark o.tray o.L o.long).rk (o.pre r X) - t * factor s D r|
      ≤ Y.rk * (a.η * factor s D r)) :
    |(o.turn U).rk (o.post (a.step / a.w r) X) / o.W.rk - t| ≤ 8 * a.η * Y.rk := by
  have rank : o.W.rk = factor s D a.θ := h.tall.area_short h.pos
  have res := o.pre_res_pos (X := X) hr
  have hx' := o.split.legal_after hx res
  rw [o.after hr hx] at hx'
  have pre := first o.packet hx (Tune.probes_res h.tall (o.pre_spot _ _))
  obtain ⟨post,short⟩ := last o.packet hx' (Tune.probes_res h.tall (o.post_spot _ _))
  rw [← o.after hr hx]
  have hs : o.short :ₒ _ ⟶ o.W := o.packet.on_send ..
  refine o.gate.estimate (U.lift o.pe) o.tray (o.packet.on_send ..) hs hx res
    (o.pos h) (factor_pos s D (zero_lt_one.trans_le hr)) a.η_pos.le a.η_le pre.1
    ?_ ?_ ?_ ?_ ?_ ht hm
  · rwa [o.after hr hx, up_tray, rank]
  · rw [o.after hr hx, up_tray, rank]
    exact short (fun k => (h.tall.short a k).trans_eq (h.tall.width k).symm)
  · rw [up_tray, rank]
    exact safe hx
  · rw [rank]
    exact o.rate hr X
  · rw [o.after hr hx]
    exact o.exact_post _ hx' U

theorem endpoint (h : o.Ready) (hx : o.P.Legal (o.pre 1 X)) (U : Term s f.P Y) :
    ((U.lift o.pe).mark o.tray o.L o.long).rk (o.pre 1 X) =
      U.rk X - a.cloud o.n o.d f.B X U := by
  have hr : loss (o.pre 1 X) (U.lift o.pe) (o.packet.view s o.P (a.long o.n))
      = a.cloud o.n o.d f.B X U := by
    have h := Tune.loss_place hx (o.base.free_mapEmb .inl)
      (U.lift (f.P.mapEmb .inl)) (probes s o.d .inr) (a.long o.n)
    have e : (o.pre 1 X).select (o.base.mapEmb .inl).anc = _ := o.pre_one X
    rw [place_probes,e] at h
    exact h
  have spill : (o.tray.lost o.L o.long).rk (o.pre 1 X) = 0 := by
    obtain ⟨hr,hv,_⟩ := o.packet.view_unit s hx
      (Tune.probes_unit_res h.tall (o.pre_spot 1 X)) (a.long_one o.n) h.tall.fits
    have q := o.packet.room_balance s hx (a.long o.n)
    rw [hr,hv] at q
    exact add_left_cancel (q.trans (add_zero 1).symm)
  have hl : o.long :ₒ _ ⟶ o.L := o.packet.on_send ..
  rw [rk_mark hx _ _ hl, spill, mul_zero, add_zero, ← hr, loss,
    rk_lift hx o.free_pe, pre_old, sub_sub_cancel]
  rfl

structure Prepared : Prop extends o.Ready where
  before : a.Forecast o.n a.r₀
  endpt : a.Forecast o.n 1
  final : a.Forecast o.n a.θ
  safe₀ : o.Safe a.r₀
  safe₁ : o.Safe 1

abbrev rotor (h : o.Prepared) : Rotor s f p.z where
  plane := plane h.toReady
  ext := ext h.toReady
  split := plane_split h.toReady
  W := o.W
  pos := o.pos h.toReady
  turn := o.turn

theorem cov (h : o.Prepared) (N : HMat f.I) (z : ℝ) :
    (o.rotor h).cov N z = o.post (p.z + z) (f.X + N) :=
  o.post_shift ..

theorem hits (h : o.Prepared) {N : HMat f.I} (hp : 0 ≤ N) :
    a.Hits o.n o.d (o.rotor h) N := by
  have e := le_add_of_nonneg_right (a := f.X) hp
  have hx0 := f.legal.mono e
  constructor
  · intro Y _ _ hu
    exact o.gate.transfer_mono _ _ _ _ _ (lift_mono hu _)
  · intro Y U
    exact o.gate.le_transfer (U.lift o.pe) o.tray o.L o.long o.W o.short
  · intro Y U
    rw [o.cov, (add_zero _).trans a.shift₀.symm]
    have hx := o.pre_legal_mono h.first e
    refine o.estimate h.toReady a.r₀_one h.safe₀ h.before h.final hx U
      ⟨rk_nonneg hx0 _, rk_le hx0 _⟩ ?_
    obtain ⟨len,spill⟩ := h.before o.packet hx (Tune.probes_res h.tall (o.pre_spot _ _))
    have bound := Gate.mark_estimate (U.lift o.pe) o.tray (o.packet.on_send ..) hx
      (h.tall.area_long h.pos) len (spill h.tall.fits)
    rwa [rk_lift hx o.free_pe, o.pre_old] at bound
  · intro Y U
    rw [o.cov,add_sub_cancel,← a.shift₁]
    have hx := o.pre_legal_mono h.last e
    have hs := hx.select (o.base.mapEmb .inl)
    rw [show (o.pre 1 _).select (o.base.mapEmb .inl).anc = _ from o.pre_one _] at hs
    refine o.estimate h.toReady le_rfl h.safe₁ h.endpt h.final hx U
      ⟨sub_nonneg.mpr (Tune.cloud_le hs U),
        (sub_le_self _ (Tune.cloud_nonneg h.tall hs U)).trans (rk_le hx0 _)⟩ ?_
    rw [o.endpoint h.toReady hx, factor,one_pow,mul_one,sub_self,abs_zero,mul_one]
    exact mul_nonneg Y.rk_nonneg a.η_pos.le

open Filter in
theorem prepare (f : Frame D) (a : Tune s p) :
    ∃ l, ∃ hl : l ∈ Set.Ioc (0 : ℝ) 1, ∃ n : ℕ, 0 < n ∧
      ∀ᶠ d in atTop, (⟨l,hl,n,d⟩ : Rig f a).Prepared := by
  obtain ⟨l,hl,h⟩ := exists_ready f a
  refine ⟨l,hl,Eventually.exists (f := atTop) ?_⟩
  filter_upwards [eventually_gt_atTop 0, a.eventually_forecast a.r₀_pos,
    a.eventually_forecast zero_lt_one, a.eventually_forecast a.θ_pos,
    eventually_safe f a a.r₀_one hl, eventually_safe f a le_rfl hl]
      with n hn b e q h₀ h₁
  exact ⟨hn, (h n hn).mono fun d r => ⟨r,b,e,q,h₀ d r.tall,h₁ d r.tall⟩⟩

end Rig

public theorem rotorService : RotorService where
  out s _ := ⟨by
    intro D _ f p
    obtain ⟨a⟩ := exists_tune s p
    obtain ⟨l,hl,n,hn,hd⟩ := Rig.prepare f a
    obtain ⟨T,hT⟩ := a.exists_high hn
    refine ⟨T,hT.gt,?_⟩
    intro g e
    obtain ⟨d,h,hf,hg⟩ := (hd.and
      ((Tune.eventually_sky (a := a) (n := n) (B := f.B) f.legal).and
       (Tune.eventually_sky (a := a) (n := n) (B := g.B) g.legal))).exists
    exact ⟨Rig.rotor _ h, fun {_} hp {_} => (Rig.hits _ h hp).good hn h.tall hT e hf hg hp⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C10.Wing
