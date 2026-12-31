module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Coverage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CastSchedule
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Invoice
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Once
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.PressureInputsAndLowPassSignal
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Paying out quoted prices

`Deal`s have both wages (`Start`) and, with the appropriate
invitation, late prices (`Kiosk`).
Here is how we pay through the seam, incorporating pressure receipts.

Work in three pieces: rise (wages), fore (Euler prefix until pivot), aft.
First a gross uniform charge; on the shot past the seam we have both
the invitation price and the sharpened post-pivot captain price for
the same proxied gust. On these quotes:

* amplification cutback (including Echo: post-seam the weight
  is lower than the amplification budget),
* clean bills from the captain via receipt in the sparse tag tariff
  (plus, for the Actuator, a weight bill),
* Air's special cancellation, with the compact LP primitive
  error removed.

Obtaining the quotes requires a pitch and supplying the validity
and faces tests or, for captain prices, `PressureCalendar.Serves` (which includes
these tests).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.ProbeEstimates

open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField Activation PortObservation Tests
open FrameRegistration (stepFee Tm)
open scoped FastCol

open AssayBounds GaugeSpace ChamberPackets VX Theater

open Cargo (Invitation emit)
open PressureCalendar (Captain)
open RegularStages (Trigger)
open LocalProgram (lp here)

section
variable [Scale] [p : Params]

@[expose] public section

/-- De-amplification of a probe. -/
def cutback (q : ℚ) (Y : Tape) : Tape :=
  cpowN (-p.B q) • Y

variable [Sea] [Tests.Weight]

def Earn (Y : Tape) (a : Tm → PortJet := 0) : Prop :=
  Take posted Y a ∧ Glow G Y posted.outer

end

omit p in
lemma col_cavity {t : Tm} (ht : t ∈ Icc 1 Age.last) : t.col ∈ LocalProgram.cavity := by
  change t.col ∈ Icc 1 PressureLaw.finish
  have m := Hyper.slow_one.moderate.of_mem_uIcc Age.slow_last.moderate (Icc_subset_uIcc ht)
  exact ⟨Hyper.col_one.symm.trans_le (Hyper.slow_one.moderate.col_le m ht.1),
    (m.col_le Age.slow_last.moderate ht.2).trans_eq PressureCalendar.col_last⟩

lemma le_toll {t : Tm} {x cost tag} (h : x ≤ cost) : x ≤ AssayBounds.toll cost tag t := by
  unfold AssayBounds.toll
  split
  · exact h.trans (le_max_left _ _)
  · exact h

end

section
variable [Scale] [p : Params]

variable [Cuts] {t : Tm}

abbrev fore := Ico ti tv
abbrev aft := Ico tv Age.last

omit p in
lemma split_late (ht : t ∈ late) : t ∈ fore ∨ t ∈ aft :=
  (lt_or_ge t tv).imp (fun h => ⟨ht.1, h⟩) (fun h => ⟨h, ht.2⟩)

variable [Cuts.OK]

lemma fore_late : fore ⊆ late := Ico_subset_Ico_right tv_last.le

lemma aft_late : aft ⊆ late := Ico_subset_Ico_left ti_lt_tv.le

omit p [Cuts.OK] in
lemma parts (ht : t ∈ Age.life) (ha : t ∉ aft) : t ∈ rise ∨ t ∈ fore :=
  (phases ht).imp_right fun h => (split_late h).resolve_right ha

section
variable [Tests.Weight] [Weight.OK] [HarmonicTransfer.FarApart]

omit [Cuts.OK] in
lemma G_fore (ht : t ∈ fore) : G t ≤ stepFee 891 := by
  rw [Weight.OK.curb ht.1 ht.2]
  trop [Weight.OK.depth_late ht.1, Weight.OK.depth_lo t]

lemma G_aft (ht : t ∈ aft) : G t ≤ stepFee 886 := by
  have hv := Weight.OK.anti ht.1
  rw [Weight.OK.late le_rfl (tv_right.trans right_lt).le] at hv
  trop [hv, Weight.OK.depth_late ti_lt_tv.le, Weight.OK.depth_lo tv, Weight.OK.lo t]

end

wvariable PressureCalendar.Dates

lemma col_fore (ht : t ∈ fore) : t.col ∈ scene.prefixTime := by
  have m := (Age.slow_of_life (late_life (fore_late ht))).moderate
  rw [Cargo.Scene.prefixTime, PressureCalendar.Dates.enter, PressureCalendar.Dates.pivot]
  exact ⟨moderate_ti.col_le m ht.1, m.col_le moderate_tv ht.2.le⟩

wvariable PressureCalendar.Clears

lemma col_aft (ht : t ∈ aft) : t.col ∈ scene.aft := by
  have m := (Age.slow_of_life (late_life (aft_late ht))).moderate
  rw [Cargo.Scene.aft, PressureCalendar.Dates.pivot, final_day]
  exact ⟨moderate_tv.col_le m ht.1, m.col_le Age.slow_last.moderate ht.2.le⟩

lemma col_wash (ht : t ∈ aft) (hi : t ∈ I) : t.col ∈ Icc scene.pivot LocalProgram.tailI := by
  rw [← PressureCalendar.col_right]
  exact ⟨(col_aft ht).1,
    (Age.slow_of_life (Ball.I_life hi)).moderate.col_le moderate_right hi.2.le⟩

wvariable PressureCalendar.ClearsChart

lemma away (ht : t ∈ aft) {y} (hy : y ∈ Airspace.space t.col) :
    y ∉ LocalProgram.region scene.g.toDesk LocalProgram.here t.col := by
  rintro ⟨x, hx, rfl⟩
  have pos := PressureCalendar.ClearsChart.here _ (col_aft ht) x hx
  exact (ne_of_gt (lt_of_lt_of_le (by norm_num) pos))
    (hy.2 (PressureCalendar.ClearsChart.times (col_aft ht)))

end

/-! ## Price rules -/

section

variable [Scale] [p : Params] [HarmonicTransfer.Guard.Rooms]
variable {Y : Tape} {t : Tm} {a b : ℝ}

/-- Price at clear sites. -/
@[expose] public def Priced (Y : Tape) (t : Tm) (c : ℝ) : Prop :=
  ∀ x ∈ Airspace.space t.col, ‖SolX.evalLift (Y t) x‖ ≤ c

def Rough (Y : Tape) : Prop :=
  ∀ t ∈ Age.life, Priced Y t (stepFee 882)

lemma Priced.mono (h : Priced Y t a) (e : a ≤ b) : Priced Y t b :=
  fun x hx => (h x hx).trans e

public lemma sep {c} [Sea] [Airspace.SeaLaw]
    (h : ∀ t ∈ Age.life, Priced Y t c) : Sep Y c := by
  intro t ht
  rw [Airspace.SeaLaw.water]
  exact h _ (Ball.epoch_life ht)

wvariable Reads Viewport

lemma Priced.out (h : Priced Y t a) (ht : t ∈ Age.life) : ‖outside Y t‖ ≤ a :=
  Reads.out_le fun _ hx => h _ (Viewport.shell t ht hx)

wvariable Airspace.SeaLaw

lemma take {f : Fare} (le : f.outer ≤ f.sea)
    (ho : ∀ t ∈ Age.life, Priced Y t f.outer)
    (hi : ∀ t ∈ cavity, Priced Y t f.inner) : Take f Y where
  outer t ht := le_toll ((ho _ ht).out ht)
  inner t ht := by
    rw [Pi.zero_apply, sub_zero]
    exact le_toll (Reads.in_le ht fun _ hx => hi _ ht _ (Viewport.eye t ht hx))
  sep := sep fun _ ht => (ho _ ht).mono le

variable [HarmonicTransfer.FarApart]

/-- Earn without amplification. -/
public lemma earn {g : Tm → ℝ} (hg : ∀ t, 1 ≤ g t)
    (ho : ∀ t ∈ Age.life, Priced Y t (posted.outer / g t))
    (hi : ∀ t ∈ cavity, Priced Y t posted.inner) :
    Take posted Y ∧ Glow g Y posted.outer :=
  ⟨take (by trop []) (fun t ht => (ho _ ht).mono (by trop [hg t])) hi,
    fun t ht => by
      have h := Ball.I_life ht
      trop [hg t, (ho _ h).out h]⟩

variable [Tests.Weight]

abbrev highFare : Fare := ⟨stepFee 882, stepFee 882, stepFee 882, stepFee 882⟩

lemma cut {q} (le : stepFee 885 ≤ stepFee q) (h : Rough Y)
    (hg : Glow G Y (stepFee q * posted.outer)) :
    Earn (cutback q Y) := by
  have t : Take highFare Y := take le_rfl h fun _ ht => h _ (cavity_subset ht)
  have b : ‖cpowN (-p.B q)‖ = (stepFee q)⁻¹ := by rw [norm_cpowN, Real.exp_neg]
  have hc : ‖cpowN (-p.B q)‖ ≤ (stepFee 885)⁻¹ :=
    b.trans_le ((inv_le_inv₀ (Real.exp_pos _) (Real.exp_pos _)).mpr le)
  constructor
  · apply t.smul <;> trop [hc]
  · apply (hg.smul _).mono
    rw [b, inv_mul_cancel_left₀ (Real.exp_pos _).ne']

end

/-! ## Three-stage accounts -/

section

variable [Scale] [p : Params] [HarmonicTransfer.Guard.Rooms]
variable {Y : Tape} {t : Tm} {M : Wind}

lemma Seen.price (h : Seen Y t M) {c} (le : changeFee ≤ c)
    (hc : ∀ x ∈ Airspace.space t.col, ‖Cargo.emit M (t.col, x)‖ ≤ c) :
    Priced Y t c := by
  have : IsUltrametricDist AsymptoticVector3 := ModelVectorSpace.ultraDist
  exact fun x hx => um_pass ((h.accurate x hx).trans le) (hc x hx)

namespace Seen

wvariable PortObservation.Reads Viewport

lemma out (h : Seen Y t M) (ht : t ∈ Age.life) :
    ‖outside Y t - PressureCalendar.out M t.col‖ ≤ changeFee := by
  rw [Reads.outside_at]
  exact Reads.outward.sub_le (ni_packet (Y t))
    (h.reg.ni.mono (subset_univ _))
    (fun _ hx => h.accurate _ (Viewport.shell t ht hx))

lemma inlet (h : Seen Y t M) (ht : t ∈ cavity) :
    ‖inside Y t - PressureCalendar.inlet M t.col‖ ≤ changeFee := by
  rw [Reads.inside_at Y ht]
  exact (Reads.inward (pole t)).sub_le (ni_packet (Y t))
    (h.reg.ni.mono (subset_univ _))
    (fun _ hx => h.accurate _ (Viewport.eye t ht hx))

end Seen

variable [Tests.Weight] {bonus : Prop}

lemma Check.base (h : Check Y bonus t) : Priced Y t (tariff t) :=
  fun x _ => h.gross.sup x trivial

lemma Check.cheap (h : Check Y bonus t) (hb : bonus) : Priced Y t (bargain t) :=
  fun x _ => h.lit hb x

variable [Cuts]

/-- An account (for discounted clean and Wash probes).
Through rise and fore we already have the weighted price.
We'll have to use sharper Mast estimates aft of the pivot. -/
structure Account (Y : Tape) (M : Wind) : Prop where
  seen : ∀ t ∈ late, Seen Y t M
  rough : Rough Y
  fresh : ∀ t ∈ Age.life, t ∉ aft → G t * ‖outside Y t‖ ≤ (stepFee 588)⁻¹

section
wvariable Cuts.OK Reads Viewport

lemma Account.out (h : Account Y M) {t c} (ha : t ∈ aft) (le : changeFee ≤ c)
    (hc : ‖PressureCalendar.out M t.col‖ ≤ c) : ‖outside Y t‖ ≤ c :=
  um_pass (((h.seen _ (aft_late ha)).out (late_life (aft_late ha))).trans le) hc

end

wvariable Theater Relay.Helm

/-- Kiosk prices, with wages and the coarse late estimate. -/
structure Quote (Y : Tape) (bonus : Prop) (M : Wind) : Prop where
  wages : ∀ t ∈ rise, Check Y bonus t
  seen : ∀ t ∈ late, Seen Y t M
  coarse : PressureCalendar.Coarse scene LocalProgram.here M

wvariable Cuts.OK PressureCalendar.Dates

lemma Quote.fore_price (h : Quote Y bonus M) {C} (hp : Invitation.Cheap scene M C)
    (ht : t ∈ fore) {c} (le : changeFee ≤ c) (hc : C t.col ≤ c) : Priced Y t c :=
  (h.seen _ (fore_late ht)).price le fun x _ => (hp _ (col_fore ht) x).trans hc

wvariable PressureCalendar.Clears PressureCalendar.ClearsChart HarmonicTransfer.FarApart

lemma Quote.rough (h : Quote Y bonus M)
    (hf : ∀ t ∈ fore, Priced Y t (stepFee 882)) : Rough Y := by
  intro t ht
  rcases phases ht with he | hl
  · exact (h.wages _ he).base.mono ((min_le_left ..).trans (by trop []))
  rcases split_late hl with ht | ht
  · exact hf _ ht
  · exact (h.seen _ hl).price (by trop []) fun x hx => h.coarse _ (col_aft ht) x (away ht hx)

wvariable Reads Viewport Weight.OK

lemma Quote.account (h : Quote Y bonus M) (hb : bonus)
    {c} (hp : Invitation.Cheap scene M (fun _ => c)) (le : c ≤ changeFee) : Account Y M := by
  have hf := fun t ht => h.fore_price hp (t := t) ht le_rfl le
  refine ⟨h.seen, h.rough (fun t ht => (hf t ht).mono (by trop [])), fun t ht ha => ?_⟩
  have g := Weight.OK.lo t
  rcases parts ht ha with he | he
  · trop [g, ((h.wages _ he).cheap hb).out ht]
  · trop [g, G_fore he, (hf _ he).out ht]

end

/-! ## Amplification receipts -/

section

wvariable PressureCalendar.Dates PressureCalendar.Clears Cuts.OK
  Weight.OK HarmonicTransfer.FarApart Reads Viewport Airspace.SeaLaw
variable {Y : Tape} {bonus : Prop} {M : Wind}

section
wvariable PressureCalendar.ClearsChart

lemma Quote.echo (h : Quote Y bonus M) (hf : ∀ t ∈ fore, Priced Y t (stepFee 882)) :
    Earn (cutback 894 Y) := by
  have rough := h.rough hf
  refine cut (by trop []) rough fun t hi => ?_
  have ht := Ball.I_life hi
  have g := Weight.OK.lo t
  rcases phases ht with he | hl
  · trop [g, ((h.wages _ he).base.out ht).trans (min_le_right ..)]
  have cost := (rough _ ht).out ht
  rcases split_late hl with he | he
  · trop [g, cost, G_fore he]
  · trop [g, cost, G_aft he]

abbrev curbFee (t : Tm) := stepFee 553 / R13 t

lemma Quote.curb (h : Quote Y bonus M) (hb : bonus)
    (hf : ∀ t ∈ fore, Priced Y t (curbFee t)) :
    Earn (cutback 890 Y) := by
  have rough := h.rough (fun t ht => (hf _ ht).mono (by trop [Weight.OK.depth_lo t]))
  refine cut (by trop []) rough fun t hi => ?_
  have ht := Ball.I_life hi
  have g := Weight.OK.lo t
  rcases phases ht with he | hl
  · trop [g, ((h.wages _ he).cheap hb).out ht]
  rcases split_late hl with he | he
  · rw [Weight.OK.curb he.1 he.2]
    trop [Weight.OK.depth_lo t, (hf _ he).out ht]
  · trop [g, (rough _ ht).out ht, G_aft he]

end

lemma Account.wash (h : Account Y M) (hw : PressureCalendar.Washed scene M) :
    Earn (cutback 885 Y) := by
  refine cut le_rfl h.rough fun t ht => ?_
  by_cases ha : t ∈ aft
  · have ht' := aft_late ha
    have e := hw _ (col_wash ha ht)
    rw [PressureCalendar.Dates.depth _ ⟨ht'.1, ht.2.le⟩] at e
    have r := Weight.OK.depth_lo t
    have po : ‖outside Y t‖ ≤ curbFee t :=
      h.out ha (by trop [Weight.OK.depth_late ht'.1, r]) (by trop [r, e])
    rw [Weight.OK.late ha.1 (ht.2.trans right_lt).le]
    trop [r, po]
  · trop [Weight.OK.lo t, h.fresh _ (Ball.I_life ht) ha]

end

/-! ## Clean receipts

The enlargement on tags starts right here, in reading the Mast
estimate. The Actuator target, in particular, is received as an
award subject to that enlargement. Its separate weighted
exterior bill needs the stronger away price in the test window.
-/

section
variable [Scale] [p : Params] [HarmonicTransfer.FarApart]

lemma rent_toll {c : ℝ} (hc : (stepFee 588)⁻¹ ≤ c) (t : Tm) :
    PressureCalendar.rent t.col ≤ toll c posted.tag t := by
  unfold PressureCalendar.rent
  split
  next ha =>
    have : PressureLaw.Tag t.col (PressureLaw.peak (-0.97)) := by
      obtain ⟨i, hi, hp, h⟩ := ha.2
      exact ⟨i, hi, hp, h.trans (by trop [])⟩
    rw [toll, ite_eq_left this]
    exact le_trans (by trop []) (le_max_right _ _)
  · exact le_toll (le_trans (by trop []) hc)

abbrev outerFare (c : ℝ) := {posted with outer := c}

wvariable Airspace.SeaLaw Reads Viewport PressureCalendar.Dates
  PressureCalendar.Clears Cuts.OK Weight.OK
variable {Y : Tape} {M : Wind}

lemma Account.clean (h : Account Y M)
    {b m} (hc : PressureCalendar.Clear scene M b m) {c : ℝ}
    (hc0 : (stepFee 588)⁻¹ ≤ c) (hm : stepFee 553 * m ≤ c) {a : Tm → PortJet}
    (ha : ∀ t ∈ cavity, b t.col = a t) :
    Take (outerFare c) Y a where
  sep := sep fun _ ht => (h.rough _ ht).mono (by trop [])
  outer t ht := by
    by_cases ha : t ∈ aft
    · exact h.out ha (le_toll (le_trans (by trop []) hc0))
        ((hc.away _ (col_aft ha)).trans (max_le (le_toll hm) (rent_toll hc0 t)))
    · exact le_toll (((le_mul_of_one_le_left (norm_nonneg _) (Weight.OK.lo t)).trans
        (h.fresh t ht ha)).trans hc0)
  inner t ht := by
    rw [← ha t ht]
    have low : (stepFee 588)⁻¹ ≤ posted.inner := by trop []
    refine um_pass ?_ ((hc.toward _ (col_cavity (Ico_subset_Icc_self ht))).trans
      (rent_toll low t))
    rw [sub_sub_sub_cancel_right]
    exact ((h.seen _ (cavity_late ht)).inlet ht).trans (le_toll (by trop []))

lemma Account.standard (h : Account Y M) {b}
    (hc : PressureCalendar.Clear scene M b 1)
    {a : Tm → PortJet} (ha : ∀ t ∈ cavity, b t.col = a t) :
    Take posted Y a :=
  h.clean hc (c := posted.outer) (by trop []) (by trop []) ha

lemma Account.short (h : Account Y M)
    (hc : PressureCalendar.Clear scene M 0 cheapFire) :
    Take posted.short Y :=
  h.clean hc (c := cooled) (by trop []) (by trop []) (by intros; rfl)

omit [Sea] [Airspace.SeaLaw] in
lemma Account.lightning (h : Account Y M)
    (hg : ∀ t ∈ Icc scene.pivot LocalProgram.tailI, ‖PressureCalendar.out M t‖ ≤ (stepFee 898)⁻¹) :
    Glow G Y posted.outer := by
  intro t ht
  by_cases ha : t ∈ aft
  · have po := h.out ha (by trop []) (hg _ (col_wash ha ht))
    trop [po, Weight.OK.lo t, G_aft ha]
  · exact (h.fresh _ (Ball.I_life ht) ha).trans (by trop [])

end

/-! ## Air cancellation -/

section
variable [Scale] [p : Params] {b : Proxy}

abbrev lowPass (b : Proxy) (t : Tm) := -LocalProgram.lp b t.col

lemma air_take [HarmonicTransfer.FarApart] [Sea] {Y} (h : Take posted Y (lowPass b))
    (hq : LocalProgram.QuietLP b 1) : Take posted.air Y where
  sep := h.sep
  outer := h.outer
  inner t ht := by
    rw [Pi.zero_apply, sub_zero]
    refine um_pass ((h.inner _ ht).trans (toll_mono (by trop []) le_rfl)) ?_
    rw [lowPass, norm_neg]
    exact le_toll ((hq.sup _ (col_cavity (Ico_subset_Icc_self ht))).trans (by trop []))

lemma model_eq (hb : Regular b) {t} (ht : t ∈ cavity) : model b t = b t.col :=
  model_trace hb t (Icc_subset_uIcc (Ico_subset_Icc_self ht))

variable [HarmonicTransfer.FarApart]

lemma air_debt [Sea] [Reads] [HarmColShift] {Y} (h : Take posted Y (lowPass b)) (hb : Regular b)
    (hq : LocalProgram.QuietLP b 1) : Debt Y (model b) posted.inner := by
  -- Pull off a curve with small primitive, the LP minus instantaneous response.
  let g := fun t => LocalProgram.lp b t - HarmonicTransfer.Slot.down t (b t)
  have hg : Regular g := hq.reg.sub (LocalProgram.regular_down hb)
  have cheap : MCad.IILe 1 Age.last (model g) posted.inner := by
    intro t ht
    rw [model_ii hg ht]
    rw [uIcc_of_le Age.good.one_lt_last.le] at ht
    exact (hq.primitive _ (col_cavity ⟨le_rfl, Age.good.one_lt_last.le⟩) _
      (col_cavity ht)).trans (by trop [])
  unfold Debt
  rw [← add_sub_cancel_right (inside Y + _) (model g)]
  refine MCad.IILe.sub (toll_iiLe (tag := posted.tag) (by trop []) (by trop []) ?_) cheap
  -- What's left receives the "toward" tag estimate.
  intro t hc
  rw [MCad.add_apply, MCad.add_apply, Reads.down_at _ hc, model_eq hb hc, model_eq hg hc]
  change ‖_ + HarmonicTransfer.Slot.down t.col (b t.col) + (_ - _)‖ ≤ _
  rw [add_assoc, add_sub_cancel]
  have paid := h.inner _ hc
  rw [lowPass, sub_neg_eq_add] at paid
  exact paid

end

/-! ## Receipts on each deal -/

lemma vacant [Scale] [Width] [Trigger] : Discount 0 True := ⟨trivial, .inl rfl⟩

section
variable [Scale] [p : Params] {Y : Tape} {w : Wind}

wvariable Start Kiosk

lemma Deal.quote {v lit i P} (h : Deal Y v lit (PressureCalendar.wind i)) (pitch : Pitch v lit i)
    (s : PressureCalendar.Serves scene LocalProgram.here i P) :
    ∃ ζ ∈ Icc 0 changeFee, ∃ M, i.Price scene ζ M ∧ Quote Y (Discount v lit) M ∧ P M := by
  obtain ⟨ζ, b, M, price, seen⟩ := Kiosk.offer h pitch s.valid s.faces
  obtain ⟨c, a⟩ := s.receipt b price
  exact ⟨ζ, b, M, price, ⟨Start.wages h, seen, c⟩, a⟩

wvariable Cuts.OK Weight.OK Airspace.SeaLaw Viewport Reads HarmonicTransfer.FarApart

public lemma Deal.dark [NearlyInternal.ColKernelTheory] (h : Deal Y 0 True 0) : Earn Y := by
  obtain ⟨_, _, M, price, seen⟩ := Kiosk.offer (i := .dark) h ⟨trivial, rfl⟩ trivial
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have tail (t) (ht : t ∈ late) : Priced Y t changeFee := by
    refine (seen t ht).price le_rfl fun x _ => ?_
    rw [show M = 0 from price]
    change ‖NearlyInternal.cLeray (𝕜 := ℝ) 0 x‖ ≤ _
    rw [NearlyInternal.cLeray_op.zero, Pi.zero_apply, norm_zero]
    trop []
  refine earn Weight.OK.lo (fun t ht => ?_) fun _ ht => (tail _ (cavity_late ht)).mono (by trop [])
  have g := Weight.OK.lo t
  rcases phases ht with he | hl
  · exact ((Start.wages h _ he).cheap vacant).mono (by trop [g])
  · exact (tail _ hl).mono (by trop [g, G_late hl])

wvariable PressureCalendar.ClearsChart PressureCalendar.Dates PressureCalendar.Clears

section
wvariable Actuator.Ignites Captain Launch

public lemma Deal.lion {u} (hu : ‖u‖ ≤ 1) (h : Deal Y (Trigger.spark u) True 0) :
    Earn Y (award u) := by
  obtain ⟨_, K, k, kv, col, _⟩ := Actuator.Ignites.column hu
  obtain ⟨_, _, _, price, q, clear, hg⟩ := Deal.quote (i := .cast k kv _) h ⟨trivial, K, col⟩
    ⟨col.valid, ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      Captain.activate k kv (PressureCalendar.plays_speaker hu)⟩
  have bill := q.account ⟨trivial, .inr ⟨u, hu, rfl⟩⟩ price.1 (by trop [])
  exact ⟨bill.standard clear (fun _ ht =>
    PressureCalendar.speaker_trace _ (Age.slow_of_life (cavity_subset ht)).moderate),
      bill.lightning hg⟩

end

wvariable Captain

public lemma Deal.echo (h : Deal Y 0 False 0) : Earn (cutback 894 Y) := by
  obtain ⟨_, _, _, price, q, _⟩ := Deal.quote (i := .echo) h rfl Captain.echo
  exact q.echo fun _ ht => q.fore_price price.1 ht (by trop []) (by trop [])

public lemma Deal.curb {a b} (hs : Sewn (PressureCalendar.D scene) ti tv a b)
    (h : Deal Y 0 True (PressureCalendar.slimWind b)) : Earn (cutback 890 Y) := by
  obtain ⟨_, _, _, price, q, _⟩ := Deal.quote (i := .curb _) h ⟨trivial, rfl⟩ (Captain.curb hs)
  refine q.curb vacant fun t ht => q.fore_price price.1 ht ?_ ?_
  · trop [Weight.OK.depth_lo t, Weight.OK.depth_late ht.1]
  · rw [curbFee, ← PressureCalendar.Dates.depth t ⟨ht.1, (ht.2.trans tv_right).le⟩]

omit [Captain] [LocalProgram.Panelist] [FrameRegistration.Anchor] [Sea] [Airspace.SeaLaw] in
lemma Deal.billed {P} (h : Deal Y 0 True w)
    (serve : PressureCalendar.Serves scene LocalProgram.here (.air w) P) :
    ∃ M, Account Y M ∧ P M := by
  obtain ⟨_, b, _, price, q, r⟩ := Deal.quote (i := .air w) h ⟨trivial, rfl⟩ serve
  exact ⟨_, q.account vacant price.1 b.2, r⟩

variable {a : FrameRegistration.Fields} {b : Proxy}

public lemma Deal.sleeve (hs : Sewn (PressureCalendar.D scene) tv right a b)
    (h : Deal Y 0 True (PressureCalendar.slimWind b)) : Earn (cutback 885 Y) := by
  obtain ⟨_, bill, wash⟩ := h.billed (Captain.sleeve hs)
  exact bill.wash wash

public lemma Deal.wash (hs : Wash (PressureCalendar.D scene) tv a b)
    (h : Deal Y 0 True (PressureCalendar.wideWind b)) : Earn (cutback 885 Y) := by
  obtain ⟨_, bill, wash⟩ := h.billed (Captain.wash hs)
  exact bill.wash wash

public lemma Deal.air [HarmColShift] (hs : Air a b)
    (h : Deal Y 0 True (PressureCalendar.wideWind b)) :
    Take posted.air Y ∧ Debt Y (model b) posted.inner := by
  obtain ⟨_, bill, clear, quiet⟩ := h.billed (Captain.air hs)
  have paid : Take posted Y (lowPass b) := bill.standard clear (by intros; rfl)
  exact ⟨air_take paid quiet, air_debt paid hs.ticket.fine.reg quiet⟩

public lemma Deal.spray (hs : Spray tb a b) (h : Deal Y 0 True (PressureCalendar.wideWind b)) :
    Take posted Y := by
  obtain ⟨_, bill, clear⟩ := h.billed (Captain.spray hs)
  exact bill.standard clear (by intros; rfl)

public lemma Deal.fire (hs : Fire a b 1) (h : Deal Y 0 True (PressureCalendar.singWind b)) :
    Take posted Y := by
  obtain ⟨_, bill, clear⟩ := h.billed (Captain.fire ⟨zero_le_one, le_rfl⟩ hs)
  exact bill.standard clear (by intros; rfl)

public lemma Deal.short (hs : Fire a b cheapFire) (h : Deal Y 0 True (PressureCalendar.singWind b)) :
    Take posted.short Y := by
  have hc : cheapFire ∈ Icc 0 1 := by constructor <;> trop []
  obtain ⟨_, bill, clear⟩ := h.billed (Captain.fire hc hs)
  exact bill.short clear

end

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes
