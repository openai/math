module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Bill.Trigger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Paths

/-!
# Getting the meters

Use paid cap and pin arrows for the loom, then its paint meter for
the last Betti estimates.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory

open P2 P4 Log Capture _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Transfer

attribute [local irreducible] Γ Γmap

namespace Atelier
variable {C : Context} (t : Atelier C)
variable (v : t.V) {a c : t.A} {k l : t.D}

/-! ## Wards -/

abbrev wh (a) := t.bill.ward (t.F.d a)

abbrev tile (d) := t.bill.dress.slot [t.F.z v d]
abbrev tw (d a) := (t.tile v d).ward (t.F.d a)
abbrev bw (k l) := t.tw v (l-k) (v.single (-k))

lemma hot (h : t.Full a) : Concentrated t.bill.dress.Y (t.F.d a) :=
  t.bill.lamp.conc h.width

lemma wh_shows (h : t.Full a) : (t.wh a).Shows := t.bill.lamp.pmat.repr (t.hot h)

lemma tw_shows (d a) : (t.tw v d a).Shows := t.bill.lamp.pin_repr ..

lemma inc_psm (h : t.Full a) (le : a ≤ c) :
    (t.wh a).PSM (t.wh c) (t.F.inc le) :=
  (t.bill.dress.match_rise _).psm (t.bill.lamp.rise_split (t.hot h) _)

lemma rise_psm (d) (le : a ≤ c) (e : v.get a = v.get c) :
    (t.tw v d a).PSM (t.tw v d c) (t.F.rise v d le) := by
  refine ((t.tile v d).match_rise _).psm ?_
  -- width of the pin need not vary with the distance moved
  let q : SharedCat.Cut (Ctrl t.b.loose.u Pole) :=
    ⟨(c-a).uniform, by rw [← Ctrl.uniform_zero, Ctrl.uniform_le_uniform]; exact sub_nonneg.mpr le⟩
  have hi : v.get (c - a) = 0 := by simp [e]
  have ht : t.F.d a + (unaryCut () q).val = t.F.d c := by
    rw [t.F.d_eq,t.F.d_eq]
    change Twist.unary () _ + Twist.unary () ((c-a).uniform) = _
    simp [Plane.pole]
  have h : ∀ {A : Type 1} [Category.{1} A] {x y : A} {f : x ⟶ y}, IsIso f → IsSplitMono f := by
    intros
    infer_instance
  exact h (t.bill.lamp.rise_disjoint _ q (apart_comm.mp (v.apart_single hi _)) ht)

lemma paid_toBand (l) (e : v.get a = -k) :
    (t.tw v (l-k) a).PIso (t.bw v k l) (t.F.toBand v l e) := by
  let p := v.single (-k)
  have f : v.get p = -k := v.get_single ..
  have g : v.get (a ⊔ p) = -k := by rw [v.get_sup,e,f,sup_idem]
  exact (((t.rise_psm v (l-k) le_sup_left (e.trans g.symm)).congr
    (t.F.toBand_rise v l e).symm).of_comp'
      (t.rise_psm v (l-k) le_sup_right (f.trans g.symm))).pIso

lemma paid_read (l) (e : v.get a = -k) :
    (t.wh a).Paid (t.bw v k l) (t.F.read v l e) :=
  (t.bill.dress.match_pi _ _).paid.comp (t.paid_toBand v l e).hom

lemma pse_read (l) (e : v.get a = -k) (h : t.Full (t.rest v a k l)) :
    (t.wh a).PSE (t.bw v k l) (t.F.read v l e) := by
  refine ((t.bill.dress.match_pi _ _).pse (t.bill.lamp.wire_epi ?_)).comp (t.paid_toBand v l e).pse
  rw [t.lower v e]
  exact t.hot h

lemma psm_read (h : t.Full a) (l) (e : v.get a = -k)
    (low : t.w (t.rest v a k l) ≤ -t.bill.rent) :
    (t.wh a).PSM (t.bw v k l) (t.F.read v l e) := by
  refine ((t.bill.dress.match_pi _ _).psm (t.bill.lamp.wire_mono (t.hot h) ?_)).comp
    (t.paid_toBand v l e).psm
  rw [t.lower v e]
  exact low

/-! ## Betti ward on the ordinary-arch charts -/

abbrev mw (a l) := premium C.R t.b t.W.B ((reps _).obj (t.cup a l))

lemma paid_display (a l) : (t.wh a).Paid (t.mw a l) (t.display a l) := by
  exact (t.bill.paid_post ..).comp (t.bill.window_paid (t.aligned a l)).hom

lemma psm_display (h : t.Full a) (long : t.w a + t.w a ≤ l - t.front a) :
    ((t.wh a).opt false).PSM ((t.mw a l).opt false) (t.display a l) := by
  exact (t.bill.psm_post_double false t.room (by simp) h.width
    (long.trans (le_posPart _))).comp ((t.bill.window_paid (t.aligned a l)).psm.opt false)

/-! ## Equipping a loom -/

abbrev page (h : t.Full a) :=
  Tab.pick _ (t.F.repE h.high) (t.F.concreteE _) (t.wh_shows h)
abbrev bar (k l) :=
  Tab.pick _ (t.F.repB v k l) (t.F.concreteB ..) (t.tw_shows v ..)
abbrev mug (a l) := Tab.same true (t.cupConcrete a l)

lemma inc_eq (ha : t.Full a) (hc : t.Full c) (le : a ≤ c) :
    t.inc ha le = (t.page ha).silkSend C (t.page hc) (t.F.inc le) :=
  funext fun i => congrArg (silk C).map (t.F.send_inc le ha.high hc.high i).symm

lemma read_eq (ha : t.Full a) (l) (e : v.get a = -k) :
    t.read v ha e l = (t.page ha).silkSend C (t.bar v k l) (t.F.read v l e) :=
  funext fun i => congrArg (silk C).map (t.F.send_read v l ha.high e i).symm

def loom : t.Loom where
  page h := (t.page h).meter C t.shelfSpace
  band v k l := (t.bar v k l).meter C t.shelfSpace
  inc h h' le := by
    rw [t.inc_eq h h']
    exact Tab.farePaid C t.shelfSpace _ _ (t.inc_psm h le).paid
  incRet h h' le := by
    rw [t.inc_eq h h']
    exact Tab.retractPSM C t.shelfSpace _ _ (t.inc_psm h le)
  read h v _ l e := by
    rw [t.read_eq v h]
    exact Tab.farePaid C t.shelfSpace _ _ (t.paid_read v l e)
  readSeat h v _ l e h' := by
    rw [t.read_eq v h]
    exact Tab.seatPSE C t.shelfSpace _ _ (t.pse_read v l e h')
  readRet h v _ l e low := by
    rw [t.read_eq v h]
    exact Tab.retractPSM C t.shelfSpace _ _ (t.psm_read v h l e low)

theorem glows : t.loom.Bright := by
  refine t.bright t.loom fun a h l => ?_
  refine ⟨(t.mug a l).meter C t.shelfSpace, Tab.same_stamp_run .., Tab.same_stamp_put ..,
    (t.page h).farePaid C t.shelfSpace (t.mug a l) (t.paid_display a l),
    fun long => ?_⟩
  have ret := ((t.page h).opt false).retractPSM C t.shelfSpace
    ((t.mug a l).opt false) (t.psm_display h long)
  rw [Tab.meter_opt,Tab.meter_opt] at ret
  exact ret

end Atelier

theorem workshop (C : Context) (P : Primary) (hp : P.Low) :
    Workshop C P (fee C P) where
  pos := (by norm_num : (1 : ℝ) ≤ 2).trans ((two_le_gauge ..).trans (gauge_lt_fee ..).le)
  makes {I} _ {u X s} c f a :=
    (⟨P,hp,I,inferInstance,u,X,c,f,s,a⟩ : Atelier C).glows.cabinet

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge
