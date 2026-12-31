module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Deployment
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Entry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Licensing all the trips

Invoke the compatible booking service at the stored diagnosis.
Compare air (in the trial, at zero visibility/display) to booked
velocity, throughout excursions about this diagnosis.

At booked space-time points, their difference splits as (`Charged`)

* fixed bias (associated to Direct or to command cutoff);
* a `Tag` sampling the diagnosis discrepancy. The discrepancy
  is account drift plus the static offset of the ledger at baseline.

In particular:

* This gets us through the gates for the transports in the trial.
* In the renewal estimate, change of readout controls air variation
  there with **no** reference to other aspects of the ticket change.
  Packet data needn't vary smoothly.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Repinning PacketTravel

/-! ## Booking -/

section
open Airspace

theorem sail :
    WStep (CanSail Repinning.Courses Sunset)
      (Reservation Voyage Secure ThroughBooking : SetSail) := by
  filter_upwards
  intros
  obtain ⟨_, hx, -⟩ := Sunset.launch
  obtain ⟨c, h⟩ := Courses.issue hx.fit
  obtain ⟨t, g, r, s, f, a, b⟩ := CanSail.booking h.breeze h.diagnoses
  let : Reservation := ⟨t⟩
  let : Voyage := ⟨c, f⟩
  exact ⟨inferInstance, inferInstance, ⟨g⟩, ⟨r⟩, h, s, a, b⟩

theorem voyage_released :
    WStep (SetSail Dispatch) (: Permit) := by
  filter_upwards
  intros
  exact ⟨Dispatch.release SetSail.velocity SetSail.course.near⟩

end

open Analysis.AsymptoticField StableCascade Ports TwoRegionControl Transfer CascadeTransport Set
open scoped FastCol

/-! ## What we want on all legs -/

section
variable [Scale] [p : Params]

variable [Width] [Express] [Fleet]
  [Coupon] [Coins] [Sun] [Repinning.Base] [Return.Baseline] [MainWind] [Evening]

abbrev tax := renewalFee * tier 500

/-- License: admission and zero-visibility renewal. -/
class Crossings : Prop where
  gate (l : Leg) {x} : Bookable x → Gate l (tour l x)
  renew (l : Leg) {x x' δ} : Bookable x → Bookable x' →
    0 < δ → Repinning.Small (readout x' - readout x) δ →
    ∀ k,
    ∀ cargo cargo', ‖cargo'‖ ≤ cap →
      ‖Pkt.viewAll 0 ((ride l k).out (tour l x', cargo') - (ride l k).out (tour l x, cargo))‖ ≤
        max (tax * δ) ‖Pkt.viewAll 0 (cargo' - cargo)‖

end

/-! ## Price proof -/

namespace Itinerary

open DirectPassage

section

variable [Scale] [p : Params]

omit [Scale] in
private lemma to_price [FarApart] {δ : ℝ} (h : 0 < δ) : δ ≤ tier 500 * δ :=
  le_mul_of_one_le_left h.le (by trop)

wvariable MainWind Repinning.Base Return.Baseline Width

/-- Diagnostic clip using the Main wind. -/
def clip (x : Address) := Repinning.diagnose x.1.H (MainWind.get x)

private theorem history [HarmCol] (x : Address) :
    clip x = readout x + Repinning.diagnose Base.regular Base.source := by
  rw [readout, due, clip, Repinning.diagnose_eq, Repinning.diagnose_eq,
    Pack.H, Repinning.regClip_add, Clip.trim_add]
  simp only [Prod.snd_sub, Repinning.request_clip]
  abel

/-- A sampling charge: difference-preserving, of controlled price. -/
structure Tag (f : Repinning.Clip → AsymptoticVector3) : Prop where
  sub (a b) : f (a - b) = f a - f b
  bound {a δ} : 0 < δ → Repinning.Small a δ → ‖f a‖ ≤ tier 500 * δ

wvariable Sun Coupon Coins Evening

private theorem tour_size [FarApart] [Slate] [Sunfare] (l : Leg) {x} (hx : Bookable x) :
    ‖(tour l x).1‖ ≤ breezeCap := by
  have base : ‖post x.1‖ ≤ breezeCap := (Slate.norm hx.ready.pack).trans (by trop)
  obtain ⟨-, b⟩ := max_le_iff.mp base
  obtain ⟨u, v⟩ := max_le_iff.mp b
  cases l
  · exact (max_le_iff.mp u).2
  · exact (max_le_iff.mp v).1
  · exact (max_le_iff.mp v).1
  · exact max_le (max_le_iff.mp v).2 (Sunfare.breeze hx.ready)

wvariable Event Capacity Slot.Stress

/-- The invariant at a booked position and velocity. -/
def Charged (l : Leg) (t : Tick) (y v : AsymptoticVector3) : Prop :=
  ∃ b, ‖b‖ ≤ Repinning.bias ∧ ∃ f, Tag f ∧
    ∀ x, Bookable x → stream l x t y - v = b + f (clip x - harbor)

section
variable {l : Leg} {t : Tick} {y v : AsymptoticVector3}

/-- On a cove, the sample itself is the velocity (at booked diagnosis)
and similarly the full trial air (at current diagnosis). -/
private theorem from_sample (f : Repinning.Clip → AsymptoticVector3) (hf : Tag f)
    (h : ∀ x, Bookable x → stream l x t y = f (clip x)) :
    Charged l t y (f harbor) := by
  refine ⟨0, norm_zero.trans_le (inv_nonneg.mpr (Real.exp_pos _).le), f, hf, fun x hx => ?_⟩
  rw [h x hx, zero_add, hf.sub]

private theorem from_bias {b : AsymptoticVector3} (hb : ‖b‖ ≤ Repinning.bias)
    (h : ∀ x, Bookable x → stream l x t y - v = b) :
    Charged l t y v := by
  refine ⟨b, hb, fun _ => 0, ⟨fun _ _ => (sub_self _).symm, ?_⟩, fun x hx =>
    (h x hx).trans (add_zero _).symm⟩
  intro a δ pos _
  exact norm_zero.trans_le (mul_nonneg (Real.exp_pos _).le pos.le)

variable [HarmCol]

private theorem Charged.move (h : Charged l t y v) {x x' δ}
    (hx : Bookable x) (hx' : Bookable x') (pos : 0 < δ)
    (g : Repinning.Small (readout x' - readout x) δ) :
    ‖stream l x' t y - stream l x t y‖ ≤ tier 500 * δ := by
  obtain ⟨_, _, f, hf, hc⟩ := h
  rw [← sub_sub_sub_cancel_right _ _ v, hc x hx, hc x' hx', add_sub_add_left_eq_sub, ← hf.sub,
    sub_sub_sub_cancel_right, history, history, add_sub_add_right_eq_sub]
  exact hf.bound pos g

wvariable Repinning.Courses FarApart

private theorem Charged.pay (h : Charged l t y v) {x} (hx : Bookable x) :
    ‖stream l x t y - v‖ ≤ alignedFee := by
  obtain ⟨_, hb, f, hf, hc⟩ := h
  have g : Repinning.Small (clip x - harbor) slack := by
    have e : clip x - harbor = readout x - Evening.stored +
        (Repinning.diagnose Base.regular Base.source - Repinning.book 0) := by
      rw [history, harbor, Repinning.book, Repinning.book]; abel
    rw [e]
    exact (hx.drift.add Courses.offset).mono (max_le le_rfl (by trop))
  rw [hc x hx]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hb.trans (by trop))
    ((hf.bound (Real.exp_pos _) g).trans (by trop)))

end

wvariable Slate

/-! ### Coves: direct evaluation -/

private theorem parent [FarApart] [MainProjection] {t : Tick} (ht : t ∈ Age.life)
    (hp : t.col ∈ Return.parentTimes) {y} (hy : y ∈ Repinning.parentPad t.col) :
    Charged .issue t y (harbor.2.1 t.col y) := by
  apply from_sample (fun c => c.2.1 t.col y)
  · exact ⟨fun _ _ => rfl, fun pos h => (h.parent.jet _ hp _ hy).norm.trans (to_price pos)⟩
  intro x hx
  have hw : y ∈ Repinning.watch t.col := .inr (.inr (.inr ⟨hp, hy⟩))
  have light : mark .issue (Sun.program x) t y = MainWind.get x t.col y :=
    MainProjection.light hx.ready _ ht hw
  rw [stream, wind, (Slate.h hx.ready.pack).value ht, light]
  symm
  exact Repinning.trimWind_eq hp hy

private theorem child [FarApart] {t : Tick} (ht : t ∈ Age.life)
    (hp : t.col ∈ Return.childTimes) {y} (hy : y ∈ Repinning.childPad t.col) :
    Charged .arrive t y (harbor.2.2 t.col y) := by
  apply from_sample (fun c => c.2.2 t.col y)
  · exact ⟨fun _ _ => rfl, fun pos h => (h.child.jet _ hp _ hy).norm.trans (to_price pos)⟩
  intro x hx
  rw [stream, wind, (Slate.h hx.ready.pack).value ht]
  symm
  exact Repinning.trimWind_eq hp hy

/-! ### On pin: fixed bias plus evaluation on side in the shear -/

wvariable SetSail DirectPassage.Echo Pillar

-- The regular-port part is locked by the pin; the Main mark
-- (zero before Main) is treated separately.
private theorem transit {t : Tick} (ht : t ∈ Age.life)
    (hp : t.col ∈ Icc tEnter tBack)
    {y} (hy : ‖y‖ ≤ ‖spanW (-7)‖) (l : Leg) :
    ∃ b, ‖b‖ ≤ Repinning.bias ∧ ∀ x, Bookable x →
      stream l x t y = (command orders t.col y + b) + mark l (Sun.program x) t y := by
  refine ⟨_, Echo.tiny _ (Icc_subset_hours (during_slot ht)) _ hy, ?_⟩
  intro x hx
  have pin := (Pillar.issued hx.ready.pack).pin (Pillar.pin hp)
  rw [stream, wind, (Slate.h hx.ready.pack).value ht,
    regular, Pack.H, Pi.add_apply, pin, hx.anchor]
  exact congrArg (· + _) (Echo.command SetSail.course _ hp y)

private theorem plain {l : Leg} (hl : l = .arrive ∨ l = .sail)
    {t : Tick} (ht : t ∈ Age.life)
    (hp : t.col ∈ Icc tEnter tBack)
    {y} (hy : ‖y‖ ≤ ‖spanW (-7)‖) :
    Charged l t y (command orders t.col y) := by
  obtain ⟨b, hb, e⟩ := transit ht hp hy l
  refine from_bias hb fun x hx => ?_
  rw [e x hx]
  rcases hl with rfl | rfl <;> simp [mark]

wvariable FarApart Sunfare MainProjection

private theorem shear_leg {l : Leg} (hl : l = .sail ∨ l = .issue)
    {t : Tick} (ht : t ∈ Age.life) (hs : l = .sail → t < 0.13)
    (hp : t.col ∈ swTime)
    {y} (hy : ‖y‖ ≤ ‖spanW (-7)‖) (hw : toSide y ∈ swBall) :
    Charged l t y (blown orders harbor.1 t.col y) := by
  have hp' : t.col ∈ Icc tEnter tBack := ⟨watch.enter_turn.le.trans hp.1, hp.2⟩
  obtain ⟨b, hb, e⟩ := transit ht hp' hy l
  refine ⟨b, hb, fun c => rSide • c.1 t.col (toSide y), ⟨?_, ?_⟩, ?_⟩
  · exact fun _ _ => smul_sub ..
  · intro a δ hδ h
    exact (norm_smul_le ..).trans
      (mul_le_mul (by trop) (h.side.jet _ hp _ hw).norm (norm_nonneg _) (Real.exp_pos _).le)
  · intro x hx
    have hi := Assembly.of_to y
    have hy' : y ∈ Repinning.watch t.col := .inr (.inr (.inl ⟨hp, _, hw, hi⟩))
    -- In particular, even on the earlier leg (.sail), the
    -- trial Main wind is accounted for by the mark: both zero.
    have hv : mark l (Sun.program x) t y = MainWind.get x t.col y := by
      rw [← MainProjection.light hx.ready _ ht hy']
      rcases hl with rfl | rfl
      · rw [Sunfare.before hx.ready ⟨ht.1, hs rfl⟩]
        rfl
      · rfl
    have r : (clip x).1 t.col (toSide y) = rSide⁻¹ • MainWind.get x t.col y := by
      simp only [clip, Repinning.diagnose, Clip.trim,
        Repinning.trimWind_eq (D := fun _ => swBall) hp hw,
        Repinning.regClip, Prod.fst_add, zero_add, Repinning.side, hi]
    change _ = b + rSide • ((clip x).1 t.col (toSide y) - harbor.1 t.col (toSide y))
    rw [e x hx, blown, hv, r, smul_sub, smul_inv_smul₀ Assembly.rSide_ne]
    abel

/-! ### Whole itinerary

Use exact switches of the booked itinerary in slot time (passing
only inequalities to sharp time). -/

open Booking

wvariable Secure

private theorem boxes {l : Leg} (hl : l ≠ .toMain)
    (i : Fin 3) {t : Tick} (ht : t ∈ l.active) {s} (hs : s ∈ abroad (some i)) :
    Charged l t
      ((Reservation.tickets.side l i).pos t s)
      ((Reservation.tickets.side l i).vel t s) := by
  have f : t ∈ l.full := ⟨ht.1, ht.2.le⟩
  have hy := (Secure.ok.ok _ _ hl).extent t f s hs
  have life := voyage_life f
  have v := SetSail.velocity
  obtain ⟨z, hz, zp, zc⟩ := v.cove i s hs
  have shear (h : l = .sail ∨ l = .issue)
      (stop : l = .sail → t < 0.13) (d : t ∈ Ico 0.1 back) :
      Charged l t
        ((Reservation.tickets.side l i).pos t s)
        ((Reservation.tickets.side l i).vel t s) := by
    have hp := dates_shear.active d
    rw [v.shear _ h _ _ hs _ ht d]
    apply shear_leg h life stop hp hy
    exact mem_ball_zero_iff.mpr
      ((v.shear_loc _ h _ _ hs _ f hp).trans_lt (by trop))
  -- For each leg, split at the exact itinerary edge. By
  -- `course.near`, when the booked space point uses a cove chart,
  -- we are also on the corresponding diagnostic pad.
  cases l with
  | toMain => exact (hl rfl).elim
  | arrive =>
    rcases lt_or_ge t 0.009 with he | h
    · have hp := dates_child.active ⟨ht.1, he⟩
      rw [v.child _ _ hs _ ht he]
      apply child life hp
      refine ⟨z, hz, ?_⟩
      rw [Metric.mem_closedBall, zc t f hp.2, dist_comm, dist_eq_norm]
      exact SetSail.course.near.child _ hp _ hz
    · have u := Guard.sStart_lt_sEnd.trans (Guard.sEnd_lt_dStart.trans Guard.dStart_lt_back)
      have hp := (Icc_subset_Icc_right u.le) ((dates_gap.trans dates_dock).active ⟨h, ht.2⟩)
      rw [v.command_in _ _ hs _ ht h]
      exact plain (.inl rfl) life hp hy
  | issue =>
    rcases lt_or_ge t back with d | late
    · exact shear (.inr rfl) (by simp) ⟨dates_land.slot.le.trans ht.1, d⟩
    · have hp := dates_parent.active ⟨late, ht.2⟩
      rw [v.parent _ _ hs _ ht late]
      apply parent life hp
      refine ⟨z, hz, ?_⟩
      rw [Metric.mem_closedBall, zp t f hp.1, dist_comm, dist_eq_norm]
      exact SetSail.course.near.parent _ hp _ hz
  | sail =>
    have stop : t ∈ Ico 0.055 0.13 := Leg.toMain_active ▸ (show t ∈ Leg.toMain.active from ht)
    rcases lt_or_ge t 0.1 with e | h
    · rw [v.command_out _ _ hs _ ht e]
      exact plain (.inr rfl) life (middle_pin ht) hy
    · exact shear (.inl rfl) (fun _ => stop.2) ⟨h, ht.2.trans dates_back.slot⟩

wvariable Static

private theorem all_charged (l) : (Atlas.late l).every (Charged l) := by
  intro i hi t ht s hs
  rcases i with _ | i
  · have hl : l = .toMain := hi.mpr rfl
    subst l
    obtain ⟨b, hb, e⟩ := Static.bound none hi t ht s hs
    refine from_bias hb fun x hx => ?_
    simp only [stream, wind, mark, Pi.zero_apply, add_zero]
    exact e _ hx.ready.pack
  · rw [Atlas.late_eq hi]
    exact boxes (fun h => by cases hi.mp h) i ht hs

wvariable Repinning.Courses ExpressTariff FleetTariff

private theorem licensed [HarmCol] : Crossings := by
  have g (l : Leg) {x} (hx : Bookable x) : Gate l (tour l x) :=
    (tariff l).activate (tour_size l hx) (fun _ => Sunfare.clear hx.ready)
      (fun i hi t ht s hs => (all_charged l i hi t ht s hs).pay hx)
  refine ⟨g, ?_⟩
  intro l x x' δ hx hx' pos small k cargo cargo' hp
  rw [tax, mul_assoc]
  exact (tariff l).renew (g l hx') (g l hx) (fun _ => Sunfare.clear hx'.ready)
    (fun _ => Sunfare.clear hx.ready) (mul_nonneg (Real.exp_pos _).le pos.le)
    (fun i hi t ht s hs => (all_charged l i hi t ht s hs).move hx hx' pos small) hp

end

theorem licensedStep [HarmCol] :
    WStep (FarApart Slate MainProjection SetSail DirectPassage.Echo Pillar Sunfare
      Secure Repinning.Courses Static ExpressTariff FleetTariff) (: Crossings) := by
  filter_upwards
  intros
  exact licensed

end Itinerary

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
