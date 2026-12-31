module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Suppress
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.WeatherProof
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.JoinedLayer.Record
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Perturb
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Delivery
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Main.Phrasing
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale

import OAI.Analysis.NormEstimates.Triangle
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active

/-! # Baseline installation and program seams

* Baseline/profile estimate; registration
* Continuation, program overlaps and ambient exact identities
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField PressureFeedback Ports Set
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Furnishing the baseline pack

Choose a return chart solver, then evaluate the commission's
rule against *changes* from the booking fields. Furnish a course and establish
pricing through an arbitrary history clock (`Profile`); including
smallness of baseline velocity and clip discrepancies.
-/

section

open VJet MovingDomain TwoRegionControl Slot Transfer Return
open NominalLaunch
open scoped Fast

namespace Register

variable {c k : Clip} {δ : ℝ}

abbrev Basins := TwoRegionControl.Wind → TwoRegionControl.Wind → Return.Chart

/-- Breeze fields are precisely instances of `Sound`. -/
theorem breeze {b} :
    Breeze b ↔ Return.Sound swTime (fun _ => swBall) 1 mist b :=
  ⟨fun h => ⟨h.ni, h.reg, h.div, h.jet⟩, fun h => ⟨h.ni, h.reg, h.jet, h.div⟩⟩

variable [Return.Baseline]

theorem gap_nonneg (h : CloseClip c k δ) : 0 ≤ δ :=
  (norm_nonneg _).trans (h.side _ ⟨le_rfl, turn_lt_back.le⟩ 0 (Metric.mem_ball_self one_pos))

wvariable Transfer.Event Stress

theorem admits (hc : Small c shave) :
    Return.Admits Baseline.chart (Transfer.combo + Transfer.regular) Transfer.regular
      (book c).2.1 (book c).2.2 where
  parent := by
    change Return.Sound _ _ _ _ (((Transfer.combo + Transfer.regular) + c.2.1) - _)
    rw [add_sub_cancel_left]
    exact hc.parent
  child := by
    change Return.Sound _ _ _ _ ((Transfer.regular + c.2.2) - _)
    rw [add_sub_cancel_left]
    exact hc.child

theorem close (h : CloseClip c k δ) :
    Return.Close Baseline.chart (book c).2.1 (book c).2.2 (book k).2.1 (book k).2.2 δ where
  parent t ht x hx := by
    simp only [book, Prod.snd_add, Prod.fst_add, Pi.add_apply, add_sub_add_left_eq_sub]
    exact h.parent t ht _ (Return.mem_tube (inv_nonneg_of_nonneg (Real.exp_pos _).le) hx)
  child t ht x hx := by
    simp only [book, Prod.snd_add, Pi.add_apply, add_sub_add_left_eq_sub]
    exact h.child t ht _ (Return.mem_tube (inv_nonneg_of_nonneg (Real.exp_pos _).le) hx)

theorem breeze_dist (h : CloseClip c k δ) : BreezeDist (book c).1 (book k).1 δ := by
  intro t ht x hx
  simp only [book, Prod.fst_add, Pi.add_apply, add_sub_add_left_eq_sub]
  exact h.side t ht x hx

theorem breeze_book [FarApart] (h : Breeze Event.wind) (hc : Small c shave) :
    Breeze (book c).1 := by
  apply breeze.mpr
  have a := (breeze.mp h).add hc.side
  rw [max_eq_left (by tfast)] at a
  exact a

/-! ### Registering a perturbed booking -/

variable [Transfer.Nominal] {f : Basins}

abbrev Accept (f : Basins) :=
  Return.Perturbed Baseline.chart Nominal.shore
    (Transfer.combo + Transfer.regular) Transfer.regular f

def chart (f : Basins) (c : Clip) := f (book c).2.1 (book c).2.2

theorem diagnoses (hf : Accept f) (hc : Small c shave) :
    Return.Diagnoses (Return.fee 269) Nominal.shore (book c).2.1 (book c).2.2 (chart f c) :=
  hf.diagnoses (admits hc)

theorem near (hf : Accept f) (hc : Small c δ) (hs : δ ≤ shave) :
    Return.ChartDist Baseline.chart (chart f c) (Return.fee 270 * δ) := by
  apply hf.near (admits (hc.mono hs))
  have gap : CloseClip 0 c δ := Small.close (by rw [zero_sub]; exact hc.neg)
  have g := close gap
  rw [book, add_zero] at g
  exact g

wvariable Playback FarApart

def anchor (f : Basins) (c : Clip) := Commission.rule.recode (chart f c).inverse

theorem anchor_zero [Return.BaselineLaw] (hf : Accept f) :
    anchor f 0 = Event.anchor := by
  have z := Small.zero (A := shave) (by tfast)
  have a := Playback.plays.adm.recodes.lip BaselineLaw.diagnoses.cove
    (diagnoses hf z).cove (near hf (Small.zero le_rfl) (by tfast)).inverse
  rw [BaselineLaw.recode, mul_zero, mul_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at a
  exact a.symm

def wave (f : Basins) (c : Clip) :=
  Commission.rule.respond (book c).1 (anchor f c)

def pin (f : Basins) (c : Clip) (t) :=
  ccut highPort (wave f c t - order t)

theorem pin_zero [Return.BaselineLaw] (hf : Accept f) : pin f 0 = 0 := by
  funext t
  rw [pin, wave, anchor_zero hf, book, add_zero, order, sub_self, map_zero, Pi.zero_apply]

abbrev rate := Return.fee 310.001

theorem anchor_lip (hf : Accept f) (hc : Small c shave) (hk : Small k shave)
    (h : CloseClip c k δ) :
    ‖anchor f c - anchor f k‖ ≤ rate * δ := by
  have g : Return.ChartDist (chart f c) (chart f k) (Return.fee 270 * δ) :=
    hf.lip (admits hc) (admits hk) (close h)
  refine (Playback.plays.adm.recodes.lip
    (diagnoses hf hc).cove (diagnoses hf hk).cove g.inverse).trans ?_
  rw [← mul_assoc _ _ δ, ← mul_assoc _ _ δ]
  exact mul_le_mul_of_nonneg_right (by tfast) (gap_nonneg h)

theorem anchor_mem (hf : Accept f) (hc : Small c shave) :
    anchor f c ∈ anchorBox :=
  Playback.plays.adm.recodes.mem (diagnoses hf hc).cove

variable [Transfer.Foundation]
variable (hf : Accept f) (hc : Small c shave) (hk : Small k shave)
include hf hc

theorem active : Active tEnter tBack (wave f c) (e 140) :=
  Playback.plays.adm.active (breeze_book Foundation.breeze hc) (anchor_mem hf hc)

include hk

theorem equal {t} (ht : t ∉ Ioo tEnter tUnpack ∪ Ioo tReset tBack) :
    wave f c t = wave f k t := by
  by_cases hi : t ∈ Ioo tEnter tBack
  · have hu : t ∈ Icc tUnpack tReset :=
      ⟨le_of_not_gt fun h => ht (.inl ⟨hi.1, h⟩),
       le_of_not_gt fun h => ht (.inr ⟨h, hi.2⟩)⟩
    exact Playback.plays.adm.fixed (breeze_book Foundation.breeze hc)
      (breeze_book Foundation.breeze hk) (anchor_mem hf hc) (anchor_mem hf hk) hu
  rw [(active hf hc).eq_zero hi, (active hf hk).eq_zero hi]

theorem lip (h : CloseClip c k δ) (t) :
    ‖wave f c t - wave f k t‖ ≤ e 140 * (rate * δ) := by
  apply Playback.plays.adm.lip (breeze_book Foundation.breeze hc)
    (breeze_book Foundation.breeze hk) (anchor_mem hf hc) (anchor_mem hf hk)
    _ (anchor_lip hf hc hk h)
  exact fun s hs x hx => (breeze_dist h s hs x hx).trans
    (le_mul_of_one_le_left (gap_nonneg h) (by tfast))

/-- History-price stability, from ordinary value stability since
the rule always gives waves of a fixed temporal width (see `Broad`).
In particular the second-derivative price comes cheaply too. -/
theorem pin_fee [HarmColShift] {d : Dial} (hd : d.OK)
    (h : CloseClip c k δ) :
    PinFee d (pin f c - pin f k) (hitch * δ) := by
  have eq : pin f c - pin f k =
      fun t => ccut highPort (wave f c t - wave f k t) := by
    funext t
    rw [Pi.sub_apply, pin, pin, ← map_sub, sub_sub_sub_cancel_right]
  rw [eq]
  constructor
  · intro t ht
    by_contra hn
    exact ht (by beta_reduce; rw [equal hf hc hk hn, sub_self, map_zero])
  have b := (Broad.active (active hf hc) (by tfast)).sub
    (Broad.active (active hf hk) (by tfast))
  refine ((b.clm (ccut highPort)).hist2 hd (A := e 140 * (rate * δ)) ?_).mono ?_
  · exact fun t => (shrinks_norm (norm_ccut_le ..) _).trans (lip hf hc hk h t)
  · simp only [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by tfast) (gap_nonneg h)

end Register

open Suppress

namespace Honor

/-! ### Velocity comparison -/

open Metric (closedBall)

variable {t : 𝓡} {y : AsymptoticVector3}

section
variable [HarmColShift]

theorem size {r} (hr : r ≠ 0) (j : Jet) :
    spreadField r (resize r j) = regField j :=
  funext (ceval_rescale j Rc hr)

theorem on_unit [HarmCol] {j : Jet} {r} (hr : 1 ≤ ‖r‖) {A}
    (h : ‖resize r j‖ ≤ A) (hy : ‖y‖ ≤ 1) :
    JetBound (closedBall 0 1) (regField j) y A := by
  have pos := norm_pos_iff.mp (lt_of_lt_of_le one_pos hr)
  rw [← size pos]
  exact (jet_spread_ball _ (hy.trans hr) hr).mono h

wvariable FarApart Capacity.PortLaw Transfer.Event

theorem from_low (t) :
    regField (ccut highPort (Event.H t)) = Transfer.regular t := by
  funext x
  rw [regField, ceval_ccut _ Slot.degree_le]
  rfl

wvariable Receipt
variable [HarmCol]

theorem regular_diff (t) :
    regField (Base.regular t) - Transfer.regular t = regField (Transfer.gap t) := by
  rw [Receipt.regular, Transfer.payload, regField_add, from_low, add_sub_cancel_left]

theorem effective_diff (t) :
    regField (Base.effective t) - Transfer.regular t = -regField (miss order t) := by
  rw [effective_eq, regField_sub, from_low, sub_sub_cancel_left]

theorem regular_unit [Transfer.Delivered] (ht : t ∈ hours) (hy : ‖y‖ ≤ 1) :
    JetBound (closedBall 0 1) (regField (Base.regular t) - Transfer.regular t) y bias := by
  rw [regular_diff]
  exact on_unit (by tfast) (gap_le ht le_rfl) hy

wvariable Playback Transfer.Foundation

theorem effective_unit (ht : tTurn ≤ t) (hy : ‖y‖ ≤ 1) :
    JetBound (closedBall 0 1)
      (regField (Base.effective t) - Transfer.regular t) y Transfer.liftError := by
  rw [effective_diff]
  exact (on_unit
    (by tfast) (miss_le Foundation.breeze Foundation.actuated ht) hy).neg

end

/-! ### Baseline measurement offset -/

wvariable Receipt Transfer.Foundation

theorem raw (t) (ht : t ∈ swTime) :
    EqOn (Event.wind t) (side Base.source t) swBall := by
  rw [Receipt.source]
  exact fun _ hx => Foundation.observation _ ht _ (swBall_sub hx)

wvariable FarApart Capacity.PortLaw Transfer.Delivered Transfer.Proper Return.BaselineLaw
variable [HarmColShift] [HarmCol]

/-- Compare the station's absolute diagnostic at baseline to
the unperturbed booking fields. On the pads this only costs the
resized lift gap: the side view is exact and source fade has ended
by the parent measurement period. -/
theorem offset :
    Small (diagnose Base.regular Base.source - book 0) bias := by
  have n : NearlyInternalOn (fun t => resize alcove (Transfer.gap t)) hours :=
    ((Transfer.gap_high.reg.mono hours_subset_band).clm _).ni
  have s := spread_small (r := alcove) (by tfast) n (fun _ ht => gap_le ht le_rfl)
  have a : alcove ≠ 0 := norm_pos_iff.mp (by tfast)
  simp only [size a, ← regular_diff] at s
  rw [book, add_zero, diagnose, regClip, Clip.trim]
  constructor
  · simp only [Prod.fst_sub, Prod.fst_add, zero_add]
    refine s.side.congr ?_ (fun _ _ => Metric.isOpen_ball)
    intro t ht x hx
    rw [Pi.sub_apply, Pi.sub_apply, trimWind_eq ht hx, raw t ht hx, sub_self]
    rfl
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.fst_add, Prod.fst_sub]
    refine s.parent.congr ?_ (fun _ _ => parentPad_open)
    intro t ht x hx
    rw [Pi.sub_apply, Pi.sub_apply, trimWind_eq ht hx]
    simp only [Pi.add_apply, Receipt.source, Transfer.source,
      Proper.fade_late ht.1, one_smul, Pi.sub_apply]
    abel
  · simp only [Prod.snd_sub, Prod.snd_add, add_zero]
    refine s.child.congr ?_ (fun _ _ => childPad_open)
    intro t ht x hx
    rw [Pi.sub_apply, Pi.sub_apply, trimWind_eq ht hx]
    rfl

theorem recorded [Transfer.Lift] : ∃ A, Small (emit Base.source).2.2 A := by
  have b : Small (book 0) (Return.fee 266) := by
    have e : pad ≤ (Return.fee 266)⁻¹ := by tfast
    rw [book, add_zero]
    exact
      { side := sound_mono (Register.breeze.mp Foundation.breeze) (by tfast)
        parent := BaselineLaw.diagnoses.parent.sound.mono subset_rfl
          (fun _ _ => Return.tube_mono e) e le_rfl
        child := BaselineLaw.diagnoses.child.sound.mono subset_rfl
          (fun _ _ => Return.tube_mono e) e le_rfl }
  have h : Small (regClip Base.regular) Transfer.price := by
    rw [Receipt.regular]
    exact regClip_small (Lift.payload_high.reg.ni.mono hours_subset_band)
      (fun _ ht => (Lift.payload_high.jet _ (hours_subset_band ht)).norm)
  have r := (offset.add b).sub h.trim
  rw [sub_add_cancel, diagnose_eq, add_sub_cancel_left] at r
  exact ⟨_, r⟩

end Honor

open Register

omit [Scale] p in
theorem honoring
    [HarmCol] [HarmColShift] :
    WStep (FarApart Capacity.PortLaw Transfer.Proper Playback
      Transfer.Foundation Return.BaselineLaw JoinedLayer.Verbatim Transfer.Lift
        Transfer.Echo Transfer.Delivered)
      (Base Profile Receipt : Courses) := by
  filter_upwards
  intros
  obtain ⟨f, hf⟩ := BaselineLaw.diagnoses.perturb
  let b : Base :=
    ⟨Transfer.payload, Transfer.effective plans.main, Transfer.outgoing, Transfer.source, pin f⟩
  have mute : Mute Base.outgoing startup :=
    fun t _ h => Lift.early t
      ((h.trans (by norm_num [startup, tTurn])).trans Proper.launch.1.le)
  have z : Base.repin 0 = 0 := pin_zero hf
  have r : Receipt := ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨b, ?_, r, {
    issue := ?_
    tiny := gap_le
    offset := Honor.offset
    raw := Honor.raw
  }⟩
  · refine {
      report := ?_
      mute := mute
      resident := ?_
      diagnostic := Honor.recorded
      small_reg := fun h => regClip_small h.ni (fun _ ht => h.bound ht)
      zero := z
      pin := fun hd _ _ _ hc hk h => pin_fee hf hc hk hd h
    }
    · intro d hd
      have cost : Transfer.price ≤ Return.fee 299 := by tfast
      exact report hd mute
        ((High.hist Lift.payload_high hd).mono cost)
        ((High.hist (Lift.effective_high Playback.good.main) hd).mono cost)
        ((High.hist Lift.outgoing_high hd).mono cost)
    · intro d _
      refine ⟨Cheap.zero, z.symm, Visible.of_regular ?_, ?_⟩
      · exact fun t ht => JoinedLayer.Verbatim.reg.comp ((RegularOn.const t).prod .id)
          (fun _ _ => ⟨hours_subset_collar ht, trivial⟩)
      · rw [Balanced, sub_self]
        exact Redeems.zero
  · intro c h
    have u : (Return.fee 302)⁻¹ ≤ shave := by tfast
    have hc := h.mono u
    refine ⟨chart f c, breeze_book Foundation.breeze hc,
      diagnoses hf hc, ?_, anchor_mem hf hc, fun _ => rfl, ?_⟩
    · have d := near hf h u
      have e : Return.fee 270 * (Return.fee 302)⁻¹ ≤ pad := by tfast
      exact ⟨fun _ h _ k => (d.parent _ h _ k).trans e,
        fun _ h _ k => (d.child _ h _ k).trans e⟩
    · intro t ht
      change Transfer.payload t + pin f c t = ccut highPort (wave f c t) + Transfer.gap t
      rw [Transfer.payload, regularPort_eq_response Echo.agree ht.2, pin, order, map_sub]
      abel

end

/-! ## Occupancy agreement with Paper II

Baselines for the extended program and higher ports. Through
the layer interval used in solving, the page's ambient has this
exact port formula.
-/

section

open Transfer Slot JoinedLayer

variable [Base] [Capacity] [Transfer.Nominal] [Stress] [Transfer.Event] [Page]

class Continuation : Prop where
  source : Base.source = Transfer.source
  page : ∀ t ∈ Page.day ∩ hours, ∀ y, (t, y) ∈ region →
    Page.v t y = Pack.ambient 0 t y
  regular : ∀ t ∈ hours, ∀ y : AsymptoticVector3, ‖y‖ ≤ 1 →
    JetBound (Metric.closedBall 0 1) (regField (Base.regular t) - Transfer.regular t) y
      (Return.fee 301)⁻¹
  effective : ∀ t ∈ hours, TwoRegionControl.tTurn ≤ t → ∀ y : AsymptoticVector3, ‖y‖ ≤ 1 →
    JetBound (Metric.closedBall 0 1) (regField (Base.effective t) - Transfer.regular t) y
      (Return.fee 301)⁻¹

end

/-! ## Seams in the prescribed playback

The winds in three formalisms:

* II joined layer: Page.v (through its entire time domain, ∩ hours);
* pieces of the IV ideal schedule: main pulses, RT Tail signal;
* Cadence track play, or interlude reel.

Each coincides exactly with the Cleat baseline ambient on the
relevant portion of the slot (with cavity clearance if using
the joined layer). In particular the Cadence playthrough applies
up to and through the parking collar, not just to tBack or to
the last command. Post-tBack the ambient includes the low
degree regular delivery as-is, which then gives the RT signal
through tEnd by MainDelivery.
-/

section

open VJet Slot Transfer TwoRegionControl BufferedCylinder
open NominalLaunch Cadence
open scoped Fast

namespace Seam

variable {t : 𝓡}

/-! ### Launch collars

Previous command ends and new one starts on an overlap.
-/

open Main (Phrasing EncorePart)

section
wvariable FarApart AppointmentOK SignalOK

theorem through_launch
    (h : Fringe WindingPlacement.neckT t Day.launch) :
    t ≤ tBack ∧ Signal.before t = 0 := by
  have g : t ≤ tReset := by
    have f := h.trans_le (AppointmentOK.launch.ge.trans SignalOK.launch_hi)
    exact (f.upper (sub_lt_self _ (inv_pos.mpr (cpowN_pos _))) (by
      rw [sub_sub_cancel]
      tfast)).le
  have s := g.trans watch.reset_back.le
  refine ⟨s, ?_⟩
  rw [← SignalOK.total_eq_before s, AppointmentOK.cmd]
  exact (AppointmentOK.start (h.weaken (by tfast))).cmd

end

section
wvariable Fits MainReady Main.Phrasing Transfer.Nominal

theorem with_launch (h : Fringe Cadence.collar Day.launch t) :
    plans.main t = Nominal.main t := by
  change Early.base.main t + Nominal.main t = _
  rw [Fits.main]
  rcases Fringe.rev.mp h with l | l
  · rw [MainReady.active.after l, zero_add]
  · rw [Main.Phrasing.finale l, zero_add]

end

/-! ### Prescription of the baseline ambient -/

wvariable Base

theorem ambient (t) :
    Pack.ambient 0 t = regField (Base.effective t) + Ports.exterior Base.outgoing t := by
  rw [Pack.ambient, Pack.model, Pack.J, Pack.effective_zero, Pack.j_zero, add_zero, add_zero]
  rfl

variable [HarmCol]

theorem ambient_pre (ht : t < 1) :
    Pack.ambient 0 t = regField (Base.effective t) := by
  rw [ambient, Ports.exterior, child_before ht, singFieldR_zero, add_zero]

variable [HarmColShift]
wvariable FarApart Capacity.PortLaw Receipt Transfer.Lift

theorem pre (ht : t ≤ tBack) :
    Pack.ambient 0 t = ceval (plans.main t) := by
  rw [ambient_pre (ht.trans_lt watch.back_one), Receipt.effective, Lift.main _ _ ht]
  funext x
  rw [regField, ceval_ccut _ (two_le_degree.trans Slot.degree_le), ceval_cscale,
    smul_inv_smul₀ Rc_pos.ne']

section
wvariable Playback

omit [HarmCol] in
theorem after (ht : tBack ≤ t) :
    regField (Base.effective t) = Transfer.regular t := by
  rw [Receipt.effective, Lift.after Playback.good.main t ht, Honor.from_low]

end

/-! ### Exact main wave -/

wvariable Fits Program.Reference SignalOK

section
wvariable AppointmentOK

/-- Through the width of the neck collar, not just the play collar. -/
theorem before_play (ht : Fringe WindingPlacement.neckT t Day.launch) :
    Pack.ambient 0 t = ceval (Main.pulse t) := by
  obtain ⟨b, e⟩ := through_launch ht
  rw [pre b, ← Fits.main]
  congr 1
  change _ + Nominal.main t = _
  rw [Program.Reference.main, e, add_zero]

end

wvariable MainReady Playback Main.Phrasing

theorem signal [MainDelivery] (h : Fringe Cadence.collar Day.launch t)
    (ht : t ≤ tEnd) :
    Pack.ambient 0 t = ceval (Signal.total t) := by
  rcases le_total t tBack with b | b
  · rw [pre b, with_launch h, Program.Reference.main, SignalOK.total_eq_before b]
  · rw [ambient_pre (ht.trans_lt (by norm_num [tEnd])), after b, MainDelivery.late ⟨b, ht⟩]

wvariable AppointmentOK

/-! ### Page -/

open JoinedLayer

section
wvariable Verbatim Recorded Transfer.Proper

omit [SignalOK] in
theorem page (ht : t ∈ Page.day) {x} (hx : (t, x) ∈ region) :
    Page.v t x = Pack.ambient 0 t x := by
  rcases le_total t tBack with b | b
  · have g := ht.2
    rw [Recorded.launch, Program.Reference.launch, AppointmentOK.launch] at g
    rw [Verbatim.main _ ht b, pre b, with_launch ((Fringe.rev.mpr g).weaken (by tfast))]
  · have z : Incident.zone t x := by
      refine ⟨hx.2.1.trans_lt (by tfast), ?_⟩
      exact (le_total t 1).imp_right fun u => lt_of_lt_of_le (by tfast) (hx.2.2 u)
    rw [Verbatim.afterBack _ ht b x z, ambient, after b, Ports.exterior, child_base,
      Lift.singular _ ht.1, Pi.add_apply]

end

/-! ### Pattern for both windings -/

wvariable MainDelivery GridOK Calendar Main.EncorePart

theorem pattern : Pattern where
  one := by
    intro t ht
    have l : Fringe Cadence.collar Day.launch t :=
      (fringe_Ici ht.1).of_le GridOK.timed₁.laws.start_zero.ge
    have f : Fringe schedWidth t Day.park := (fringe_Iic ht.2).weaken (by tfast)
    rw [signal l (le_trans (Calendar.one.before ht.2).le (by norm_num [tEnd]))]
    rw [AppointmentOK.cmd, (AppointmentOK.early f).cmd]
    rfl
  two := by
    intro t ht
    have h : t2.gate t2.m ≤ Day.launch :=
      GridOK.finish₂.trans_le (sub_le_self _ (by norm_num : (0 : 𝓡) ≤ 0.01))
    rw [before_play (((fringe_Iic ht.2).trans_le h).weaken (by tfast)), Main.Phrasing.duet_collars ht]
    rfl
  dock := by
    intro t ht
    have f := fringe_Iic (thicken_set_mono Icc_subset_Iic_self ht)
    rw [before_play f, Main.EncorePart.neck_collars ht]

end Seam

omit [Scale] p in
theorem seam [HarmCol] [HarmColShift] :
    WStep (FarApart Transfer.Proper Transfer.Foundation
      Transfer.Delivered Receipt Fits MainReady Playback
        Transfer.Lift Capacity.PortLaw JoinedLayer.Recorded JoinedLayer.Verbatim
        MainDelivery Program.Reference AppointmentOK SignalOK GridOK Calendar
        Main.Phrasing Main.EncorePart)
      (Continuation : Pattern) := by
  filter_upwards
  intros
  exact ⟨⟨Receipt.source,
    fun _ ht _ hx => Seam.page ht.1 hx,
    fun _ ht _ hy => (Honor.regular_unit ht hy).mono (by tfast),
    fun _ _ ht _ hy => (Honor.effective_unit ht hy).mono (by tfast)⟩,
    Seam.pattern⟩

end

end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
