module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Wayfare.WayfareItinerary
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Comparisons
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Scores
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Armor
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Proof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.PlaneBooks


open OAI.Analysis.AsymptoticField SeparatedParameters
open StandardScale
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve.Wayfare

open PressureFeedback PolarPhase Journey Pulse Analysis.AsymptoticField MovingDomain Set Cadence
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open Material (Farm)
open BufferedCylinder (Day Hall Appointment Signal)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

open Ports
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Days gesture)
open HarmonicTransfer (FarApart)
open BufferedCylinder (Dates PaidOK)

section
variable [Scale] [p : Params] {x : AsymptoticVector3} {t : 𝓡}

/-! ## Tapers -/

abbrev threshold := cpowN (p.B 314)

section
variable [Material.Farm]

/-- Taper to be used in the slow pulse weights. -/
def shade (x) := cstep (threshold * gardenA x - 1)

/-- Smoothly cancel the garden weight above threshold. -/
def throttle (x) := cinv threshold⁻¹ (gardenA x)

/-- Taper to be used in the rates. Clears vorticity where needed and
doesn't change the pulse at all where `shade` doesn't vanish. -/
def clearing (x) := gardenA x * throttle x

private lemma shade_live (h : shade x ≠ 0) : threshold⁻¹ < gardenA x := by
  rw [← one_div, div_lt_iff₀' (cpowN_pos _)]
  exact not_le.mp fun hn => h (cstep_zero_of_nonpos (sub_nonpos.mpr hn))

private lemma lit (h : shade x ≠ 0) : gardenA x ≠ 0 :=
  ((inv_pos.mpr (cpowN_pos _)).trans (shade_live h)).ne'

private lemma clearing_shade (h : shade x ≠ 0) : clearing x = 1 := by
  rw [clearing, throttle, cinv_eq (inv_pos.mpr (cpowN_pos _))
    ((shade_live h).le.trans (le_abs_self _)), mul_inv_cancel₀ (lit h)]

private lemma shade_reg (hg : RegularOn gardenA W) : RegularOn shade W :=
  (((RegularOn.const _).mul hg).sub (.const _)).cstep

variable [YardLaws]

private lemma garden_range (x) : gardenA x ∈ Icc 0 1 := YardLaws.bands.range x
lemma norm_garden (x) : ‖gardenA x‖ ≤ 1 :=
  (norm_mono (garden_range x).1 (garden_range x).2).trans (norm_one.le)

lemma garden_support (h : gardenA x ≠ 0) : x ∈ yard 6.01 :=
  yard_mono (by norm_num) (ReferenceMotion.band_six (YardLaws.bands.weight_support h))

lemma garden_core {r} (hr : r < (4 : ℝ)) (hx : x ∈ yard r) : gardenA x = 1 := by
  apply YardLaws.bands.core
  simpa only [fixed_ofNat (𝕜 := ℝ) 4] using yard_lt hr hx

private lemma garden_spin (h : spin x ≠ 0) : gardenA x = 1 :=
  YardLaws.bands.core x ((show Farm.garden.mark x < 1 from
    YardLaws.bands.profile_support h).trans (by norm_num))

private lemma garden_reg : RegularOn gardenA W :=
  YardLaws.bands.weight.reg.mono (subset_univ _)

lemma shade_lost (h : shade x ≠ 1) : ‖gardenA x‖ ≤ (pr 314)⁻¹ := by
  have h₁ : threshold * gardenA x < 1 + 1 :=
    not_le.mp fun hn => h (cstep_one_of_one_le (le_sub_iff_add_le.mpr hn))
  have h₂ := norm_mono (mul_nonneg (cpowN_pos _).le (garden_range x).1) h₁.le
  rw [one_add_one_eq_two] at h₂
  trop [h₂]

variable [FarApart]

lemma shade_one (h : gardenA x = 1) : shade x = 1 := by
  by_contra hn
  have hl := shade_lost hn
  rw [h, norm_one] at hl
  exact hl.not_gt (by tfast)

end

/-! ### Spatial prices

Label cutoffs have much larger spatial margins than the pulse spatial
costing needs.
-/

section
variable [FarApart]

omit [FarApart] in
open Metric in
private lemma broader {r} (hr : (cost 404.5)⁻¹ ≤ r) : broad ⊆ closedBall 0 r := fun _ hv =>
  mem_closedBall_zero_iff.mpr (le_trans (le_of_lt hv) hr)

wvariable YardLaws

private lemma garden_offset (x) : CJetOffset broad gardenA x (pr 314)⁻¹ := by
  apply CJetOffset.mono_set _ (broader le_rfl)
  exact (YardLaws.bands.weight.jet x).toOffset.narrow_ball (by tfast) (by tfast) (by tfast)

private lemma spin_price : MovingDomain.LineExtensionBound (land broad) spin (cost 307) :=
  invoice (Real.exp_pos _).le (YardLaws.bands.profile.reg.mono (subset_univ _))
    (fun x _ => ((YardLaws.bands.profile.jet x).mono_set (broader (by tfast))).mono (by tfast))

private lemma garden_price : MovingDomain.LineExtensionBound (land broad) gardenA 1 :=
  invoice zero_le_one garden_reg fun x _ =>
    ((garden_offset x).mono (by tfast)).cjet (norm_garden x)

lemma shade_price : MovingDomain.LineExtensionBound (land broad) shade 1 :=
  invoice zero_le_one (shade_reg garden_reg) fun x _ =>
    (cjet_cstep _).comp_offset
      ((((garden_offset x).const_mul _).sub_const _).mono (by trop []))

private lemma throttle_price : MovingDomain.LineExtensionBound (land broad) throttle (pr 314) := by
  have pos : 0 < threshold⁻¹ := inv_pos.mpr (cpowN_pos _)
  refine invoice (Real.exp_pos _).le ((regular_cinv pos).comp garden_reg (mapsTo_univ ..)) ?_
  intro x _
  have j := cjet_cinv_uniform pos (gardenA x)
  rw [norm_inv, norm_cpowN, inv_inv] at j
  exact j.comp_offset (garden_offset x)

end

/-! ## Ordinary pulse planning: timing of the slow charge

Pay from gesture. The cutoff is supported where clearing the rates has no effect.
-/

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment (Before)

section
wvariable BufferedCylinder.Day BufferedCylinder.Hall

abbrev pier := t1.gate nodeE

wvariable GridOK ClockAgreement.ShortGates

private lemma entry_E : entry < nodeE :=
  ClockAgreement.ShortGates.e_j.trans (GridOK.jp.trans
   (GridOK.p_act.trans (GridOK.act_d.trans GridOK.de)))

variable [FarApart]

lemma sync_pier : PortEnvironment.Before sync pier :=
  PortEnvironment.gate_before GridOK.timed₁ entry_E GridOK.e.lt.le

wvariable Depth₁

/-- In the zeroth sharp window (still before time 1), high depth
buys the clock price without any need to observe there. -/
private lemma deep_window {i} (hi : i ≤ entry) (h : t ∈ tight.window) :
    pr 304 ≤ d₁ i t := by
  have h₁ := (Dial.mem_sharpRight.mp h.2).weaken
    (show sharpMargin ≤ collar by tfast)
  exact GridOK.e.lo.trans (Depth₁.line.toGate (hi.trans entry_E.le) GridOK.e.lt.le
    (PortEnvironment.toGate.mpr (h₁.trans (.ball (by
      change ‖pier + 2 * spacer - pier‖ < _
      rw [add_sub_cancel_left]
      trop [])))))

end

section
wvariable BufferedCylinder.Day BufferedCylinder.Hall
  BufferedCylinder.Signal BufferedCylinder.Appointment Material.Farm

abbrev activate := PortEnvironment.Launch.Ghost.activate

def fundCharge : Charge := ⟨ReferenceMotion.gesture, shade, spin, activate⟩

end

section
wvariable BufferedCylinder.Hall BufferedCylinder.PaidOK

private lemma paid_act : BufferedCylinder.paid < activate := PortEnvironment.Launch.mid_paid.1.1

wvariable FarApart GridOK

private lemma axial_act : stop 306 + gap ≤ activate :=
  (axial_park.trans (PaidOK.after.trans paid_act)).le

wvariable BufferedCylinder.Dates

lemma pier_act : PortEnvironment.Before pier activate :=
  PortEnvironment.Launch.Ghost.activation.1

wvariable ClockAgreement.ShortGates

lemma sync_act : PortEnvironment.Before sync activate := sync_pier.trans pier_act

wvariable ReferenceMotion.Days

lemma act_suffix : activate ∈ suffix :=
  reaches_suffix (hours_ord.out sync_mem.1 one_mem_hours
    ⟨sync_act.1.le, PortEnvironment.Launch.Ghost.activation.2.1.le.trans (by norm_num)⟩) sync_act.1.le

end

section
wvariable Plate.Work

lemma norm_gesture (t) : ‖ReferenceMotion.gesture t‖ ≤ 1 := (Plate.Work.width _).norm

variable [FarApart]

private lemma slope (t) : ‖dirDerivWithin univ 1 ReferenceMotion.gesture t‖ ≤ cost 307 := by
  have h := ((Plate.Work.width t).cd (mem_closedBall_zero_iff.mpr
    (show ‖(unitAt 296)⁻¹ • (1 : 𝓡)‖ ≤ _ by trop []))).norm
  rw [dirDerivWithin_smul_dir] at h
  trop [h]

lemma gesture_fare (t : 𝓡) {w : 𝓡} (h : ‖w‖ ≤ (pr 307)⁻¹) :
    Fare (fun z => ReferenceMotion.gesture (t + z * w)) 1 :=
  MovingDomain.fare_of_cjet Plate.Work.reg isOpen_univ (fun _ _ => trivial)
    (fun _ _ => Plate.Work.width _)
    (show 1 < ‖unitAt 296‖ by trop []) (mem_closedBall_zero_iff.mpr (by trop [h]))

private lemma thin : scene.run.Thin broad (fun z => ReferenceMotion.gesture z.1) := by
  have hp := inv_pos.mpr (Real.exp_pos (p.B 307))
  refine ⟨(pr 307)⁻¹, hp, 1, LineExtensionBound.mk' zero_le_one
    (Plate.Work.reg.ni.comp NearlyInternalOn.id.fst (fun _ _ => trivial))
      (fun _ v r => gesture_fare _ ?_)⟩
  rcases split_ray (w := v.1) (v := v.2) r hp with h | h
  · exact h.1.le
  · rw [h.1, norm_zero]; exact hp.le

end

section
wvariable Plate.Work Plate.OnScreen
  YardLaws Days ClockAgreement.ShortGates

private lemma work (hx : x ∈ Journey.W) (ht : t ∈ brief.U) :
    Plate.workUp entry (t, x) = -fundCharge.work scene x t := by
  have a : NearlyInternalOn (fun s => (Plate.play entry).D (s, x))
    (uIcc brief.start t) :=
    (Plate.band_reg entry_le).1.ni.comp
      (NearlyInternalOn.id.prod (.const x)) (fun _ h =>
      ⟨(LaunchDepth.Track.ord_screen t1 entry).uIcc_subset (start_mem entry_le) ht h, yard8_band hx⟩)
  have b : NearlyInternalOn (dirDerivWithin univ 1 gesture) (uIcc brief.start t) :=
    (Plate.Work.reg.cds_univ isOpen_univ [1]).ni.mono (subset_univ _)
  simp_rw [Plate.workUp, mul_comm (dirDerivWithin _ _ _ _)]
  exact intervalIntegral_neg (a.mul b)

wvariable FarApart GridOK YardLaws BufferedCylinder.PaidOK

private lemma charge_good : fundCharge.Good scene where
  spin := thin
  start t _ h := Plate.Work.zero t (Or.inl (h.trans axial_park.le))
  slope t _ := Wayfare.slope t
  a := shade_price.mono (by tfast)
  nonneg _ _ := cstep_nonneg _
  vort := spin_price
  activate := axial_act
  work x hx h t ht := by
    have b := (Plate.Work.paid entry_le t ht x (lit h)).1
    rwa [work hx ht, neg_nonneg] at b
  full x hx h t ht ha := by
    have b := (Plate.Work.paid entry_le t ht x
      (lit (h.trans_ne one_ne_zero))).2 (paid_act.le.trans ha)
    rw [work hx ht, norm_neg] at b
    exact le_trans (by tfast) b

end

/-! ## Beacon pulse planning: fast clock price -/

abbrev Patch := AsymptoticVector3 → 𝓡
/-- Fast clock taper (one even on the mask's taper, but still supported on patch). -/
def wider (χ : Patch) (x) := cstep (2 * χ x)

open Material.Beacon
variable {χ : Patch}

omit p in
private lemma wider_range (χ x) : wider χ x ∈ Icc 0 1 :=
  ⟨cstep_nonneg _, cstep_le_one _⟩

omit p in
private lemma wider_support (h : wider χ x ≠ 0) : χ x ≠ 0 :=
  fun e => h (by simp [wider, e])

section
wvariable YardLaws

private lemma wider_garden (hχ : Station 2.5 χ) (h : wider χ x ≠ 0) : gardenA x = 1 := by
  apply YardLaws.bands.core
  change Farm.garden.mark x < 4
  exact sub_lt_sub_iff_right (2.5 : 𝓡) |>.mp <|
    col_lt (by norm_num) ((hχ.collar (wider_support h)).2.trans_lt (by norm_num))

wvariable FarApart

private lemma wider_price (hχ : Station 2.5 χ) :
    MovingDomain.LineExtensionBound (land broad) (wider χ) 1 := by
  refine invoice zero_le_one (((RegularOn.const _).mul (hχ.reg.mono (subset_univ _))).cstep)
    fun x _ => ?_
  have off : CJetOffset broad χ x 1 := by
    apply CJetOffset.mono_set _ (broader le_rfl)
    exact (hχ.jets x).toOffset.narrow_ball (by tfast) (by tfast) (by tfast)
  exact (cjet_cstep _).comp_offset ((off.const_mul 2).mono (by trop []))

end

open Slot (rStar rStar_pos)
open PortEnvironment.Watch
variable {i : ℕ}

section
wvariable BufferedCylinder.Day BufferedCylinder.Hall

abbrev tempo := tight.beacon / Slot.rStar

/-- Beacon window. Slow the clock by an infinitesimal. -/
def window (χ : Patch) : Window where
  dom := scan
  a := openTime
  b := shutTime
  l := tempo
  κ := clogN⁻¹
  sharp := tight.beacon⁻¹
  larger := wider χ

private lemma norm_beacon : ‖tight.beacon‖ = pr 328 := norm_cpowN _

variable [FarApart]

private lemma norm_tempo : ‖tempo‖ ≤ pr 328.1 := by unfold tempo; trop [norm_beacon]

private lemma base_fee (ht : t ∈ hours) : tight.base t ≤ ((pr 328)⁻¹) ^ 2 := by
  change reach t / Real.exp (2 * p.B 328) ≤ _
  trop [reach_le_one ht]

wvariable GridOK Cadence.Calendar BufferedCylinder.Dates

private lemma tempo_pos : 0 < tempo := div_pos tight_ok.pos Slot.rStar_pos

private lemma tune (y : 𝓡) : y * tempo * tight.beacon⁻¹ = y / Slot.rStar := by
  rw [tempo, mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ tight_ok.pos.ne',
    ← mul_div_assoc, mul_one]

end

section
wvariable FarApart

section
wvariable BufferedCylinder.Dates BufferedCylinder.Hall
wvariable ClockAgreement.ShortGates

lemma scan_suffix : scan ⊆ suffix :=
  fun _ ht => ReferenceMotion.exposure_subset_common entry_le (scan_exposed ht)

wvariable ReferenceMotion.Days

private lemma scan_brief [ReferenceMotion.Plate] : scan ⊆ brief.U :=
  scan_suffix.trans (suffix_screen le_rfl)

end

wvariable Plate.Signals

omit [FarApart] in
private lemma ratio (hχ : Station 2.5 χ) (hi : i ≤ t1.m)
    (ht : t ∈ exposure) (on_patch : wider χ x ≠ 0) :
    |(Plate.play i).D (t, x) / Slot.rStar - 1| ≤ clogN⁻¹ := by
  have low := (Plate.Signals.ratio hχ hi t ht x (wider_support on_patch)).1
  exact (col_abs_lt (inv_pos.mpr clogN_pos).le (low.trans_lt (by
    rw [norm_inv, norm_clogN, inv_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)))).le

wvariable Plate.Charges GridOK BufferedCylinder.Dates
  Cadence.Calendar Depth₁ ClockAgreement.ShortGates

/-- `rate`: the (already tapered) beacon clock rate in a fast pulse.
Must stop away from the beacon patch. -/
private lemma clock_price (hχ : Station 2.5 χ) (hi : i ≤ entry)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W)
    {w rate : 𝓡} (hw : w ∈ tight.width t)
    (hr : |rate| ≤ tempo) (support : rate ≠ 0 → wider χ x ≠ 0) :
    ‖w * rate‖ ≤ pr 308 ∧ ∀ c : ℝ, 1 < c →
      (Plate.play i).D (t, x) * |w * rate| ≤ fixed c := by
  have norm_rate := norm_mono (abs_nonneg _) hr
  rw [norm_abs_eq_norm] at norm_rate
  have norm_inc : ‖w * rate‖ ≤ pr 298 := by
    trop [norm_rate, (tight_ok.clock.norm_le ht.1 hw).trans (tight_ok.span_le t),
      norm_beacon, reach_le_one ht.1, reach_pos t]
  refine ⟨norm_inc.trans (by tfast), fun c hc => ?_⟩
  have hc' : 1 < fixed c := by rw [← fixed_one]; exact fixed_lt.mpr hc
  by_cases h : rate = 0
  · simpa [h] using (zero_lt_one.trans hc').le
  have hi' := hi.trans entry_le
  have len := length hi' ht hx
  by_cases ho : 1 ≤ t
  · -- sharp, in exposure
    rw [mul_comm w, abs_mul, ← mul_assoc]
    have b := tight_ok.slim ht.1 ho hw
    have up := (abs_le.mp (ratio hχ hi' ⟨ht.1, .inl ho⟩ (support h))).2
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hr len.positive.le) b
      (abs_nonneg _) (mul_nonneg len.positive.le tempo_pos.le)).trans ?_
    rw [tune]
    refine (sub_le_iff_le_add'.mp up).trans ?_
    simpa only [mul_one] using (Orr.slowing.2.1 c hc).le
  suffices (Plate.play i).D (t, x) * |w * rate| ≤ 1 from this.trans hc'.le
  refine (col_lt zero_le_one ?_).le
  rw [norm_one, norm_mul, norm_abs_eq_norm]
  rcases hw with hw | ⟨k, level, radius⟩
  · -- base width
    trop [len.length.1.norm, Depth₁.line.one_le hi' t,
      hw.trans_le (base_fee ht.1), norm_rate, norm_beacon]
  · -- sharp but still deep
    have deep := deep_window hi ((tight_ok.sharp_cases level radius).resolve_right
      (fun h => ho h.1))
    trop [len.length.1.norm, deep, norm_inc]

wvariable ReferenceMotion.Days YardLaws Plate.OnScreen

private lemma window_good (hχ : Station 2.5 χ) : (window χ).Good scene where
  start := scan_a
  stop := scan_b
  duration := scan_ab
  times := scan_brief
  ord := scan_ord
  room _ ht _ hh := scan_near ht (by rw [add_sub_cancel_left]; exact hh.trans_le (by tfast))
  late _ ht := (gate_low GridOK.d.lt.le).trans (scan_slot ht).1
  sharp_pos := inv_pos.mpr tight_ok.pos
  sharp := (norm_inv _).trans (congrArg Inv.inv norm_beacon)
  rate_pos := tempo_pos
  rate := by
    change ‖tempo‖ * ‖tight.beacon⁻¹‖ ∈ _
    constructor <;> trop [norm_beacon]
  slower := Orr.slowing
  larger := (wider_price hχ).mono (by tfast)
  cutoff x _ := wider_range χ x
  tuned x _ hp t ht := by
    change 1 - clogN⁻¹ ≤ (Plate.play entry).D (t, x) * tempo * tight.beacon⁻¹
    rw [tune]
    have h := (abs_le.mp (ratio hχ entry_le (scan_exposed (watch_scan ht)) hp)).1
    rw [sub_eq_add_neg]
    exact le_sub_iff_add_le'.mp h
  tall := tower scan_brief (fun _ h => h.1.trans (by tfast)) (inv_pos.mpr (Real.exp_pos _))
    fun _ ht => by unfold ReferenceMotion.rate; trop [(scan_slot ht).2.2]

end

/-! ## Making the two books

`Recipe` remembers our choices, including what the planning theorems
say about them. From it we make the `Plan` and prove `Planned`
for use in the rest of the E engine.

We'll also use the recipe later (`Designed`) to verify that the
engine's sales can indeed buy what we need.
-/

/-- Multiply all rates by a taper; unrelated to tapering the weights. -/
def toned (b : Book) (f : Patch) : Book :=
  { b with get := fun i => { b.get i with rate := fun h x => f x * (b.get i).rate h x } }

omit p in
private lemma toned_paid {b : Book} {w : Weights} {S} {A B : ℝ}
    (h : Paid S b w A) (p : Patch) (hle : A ≤ B) : Paid S (toned b p) w B :=
  ⟨h.ni, fun _ hi => (h.loan _ hi).mono hle⟩

section
variable [FarApart]

private lemma narrower : ball 405 ⊆ broad := fun _ hv =>
  lt_trans hv (show (pr 405)⁻¹ < (pr 404.5)⁻¹ by tfast)

private lemma paid_zero (S) (b) : Paid S b 0 (pr 365.5) :=
  ⟨NearlyInternalOn.const _, fun _ _ => (LineExtensionBound.zero _).mono (by tfast)⟩

end

section
variable [Material.Farm]

omit p in
private lemma landSub {S T} (h : S ⊆ T) : (land S).Sub (land T) := ⟨Subset.rfl, fun _ => h⟩

private lemma toned_valid {b : Book} {p : Patch} (h : b.Valid grid W) (hf : NearlyInternalOn p W) :
    (toned b p).Valid grid W where
  pos := h.pos
  integer := h.integer
  size := h.size
  atoms _ hi := ⟨(h.atoms _ hi).keys, (h.atoms _ hi).probe, (h.atoms _ hi).tilt⟩
  key := h.key
  rate j := (hf.comp NearlyInternalOn.id.snd (fun _ hp => hp.2)).mul (h.rate j)
  probe := h.probe
  tilt := h.tilt

variable [FarApart]

private lemma toned_rpm {b : Book} (h : b.Valid grid W) (j) (rate : Patch)
    {f : Patch} {A B C : ℝ} (hf : MovingDomain.LineExtensionBound (land broad) f A)
    (hb : ∀ i ∈ b.tags, MovingDomain.LineExtensionBound (land broad)
      ((b.get i).rate j) B) (hc : A * B ≤ C) :
    Paid (land (ball 405)) (toned b rate) (fun i x => f x * (b.get i).rate j x) C :=
  ⟨((show NearlyInternalOn f W from hf.ni).comp NearlyInternalOn.id.snd
    (fun _ hp => hp.2)).mul (h.rate j), fun _ hi =>
    ((hf.mul (hb _ hi)).restrict (landSub narrower)).mono hc⟩

end

wvariable BufferedCylinder.Day BufferedCylinder.Hall ReferenceMotion.Plate Material.Farm

variable {w : Weights}

/-- Toning leaves the raw delivery intact where it's one. -/
private lemma toned_deliver (p : Patch) (b : Book) (hp : p x = 1) (t) :
    scene.deliver grid (toned b p) w x t = scene.deliver grid b w x t := by
  unfold Scene.deliver Book.response
  refine isum_congr fun i _ => ?_
  simp only [Atom.response, toned, hp, one_mul]

private lemma silent (b : Book) (hw : ∀ i ∈ b.tags, w i x = 0) (t) :
    scene.deliver grid b w x t = 0 := by
  rw [← isum_zero 0 (b.size - 1)]
  exact isum_congr fun i hi => by rw [hw i hi, zero_smul]

wvariable BufferedCylinder.Signal BufferedCylinder.Appointment

class Recipe where
  patch : Patch
  slowRaw : Book
  fastRaw : Book
  key : Weights
  beacon : Station 2.5 patch
  slowPlan : SlowPlan scene grid fundCharge slowRaw key
  fastBook : FastBook scene grid (window patch) fastRaw
  fast_issue : ∀ z : Packet, z.Valid scene (window patch) →
    ∃ v, FastIssue scene grid fastRaw (window patch) z v

open Recipe

abbrev cue [Recipe] := window patch

/-- The Plan we leave on the table. -/
abbrev Recipe.plan [Recipe] : Plan where
  long := full
  short := brief
  gate := sync
  common := suffix
  book := fun k => if k then toned fastRaw (wider patch) else toned slowRaw clearing
  taper := fun k => if k then 1 else shade
  rpm := fun k h =>
    if k then fun i x => wider patch x * (fastRaw.get i).rate h x
    else fun i x => throttle x * (slowRaw.get i).rate h x
  fixedBill := fun k => if k then 0 else key

/-- Keep recipe available for delivery after sales have been constructed. -/
class Designed [u : Plan] : Prop where
  eq : ∃ _ : Recipe, u = Recipe.plan

attribute [local instance] Recipe.plan
variable [Recipe]

/-! ### Transferring pulse orders -/

lemma slow_response (w : Weights) (x t) :
    response false w x t = (shade x * gardenA x) ^ 2 • scene.deliver grid slowRaw w x t := by
  change (shade x * gardenA x) ^ 2 • scene.deliver grid (toned slowRaw clearing) w x t = _
  by_cases h : shade x = 0
  · simp [h]
  · rw [toned_deliver _ _ (clearing_shade h)]

private lemma fast_tilt (i) :
    i ∈ (book true).tags → ((book true).get i).tilt = 0 :=
  fastBook.tilt i

section
variable [FarApart]

lemma slow_allows {Z A} (ha : A ≤ cost 311) (issue : SlowIssue scene grid slowRaw key Z A w) :
    Allows false w :=
  ⟨toned_paid issue.paid _ le_rfl, fun i hi tilt x hx =>
    (issue.relative i hi tilt x hx).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans (by tfast)) (norm_nonneg _))⟩

lemma fast_allows {z} (issue : FastIssue scene grid fastRaw cue z w) :
    Allows true w :=
  ⟨toned_paid issue.paid _ (by tfast), fun _ hi tilt => (tilt (fast_tilt _ hi)).elim⟩

end

section
variable [YardLaws]

lemma fast_response {z : Packet} (hz : z.Valid scene cue)
    (issue : FastIssue scene grid fastRaw cue z w) (hx : x ∈ Journey.W) (t) :
    response true w x t = scene.deliver grid fastRaw w x t := by
  change (1 * gardenA x) ^ 2 • scene.deliver grid (toned fastRaw (wider patch)) w x t = _
  by_cases e : wider patch x = 1
  · rw [toned_deliver _ _ e, wider_garden beacon (e.trans_ne one_ne_zero)]
    simp
  · have quiet := issue.quiet x hx (fun t ht =>
      not_not.mp (fun hn => e (hz.supported x hx t ht hn)))
    rw [silent (toned fastRaw (wider patch)) quiet, smul_zero, silent _ quiet]

end

/-! ### Contract -/

private lemma rpm_factor [YardLaws] (k j i x) :
    ((book k).get i).rate j x = gardenA x * rpm k j i x := by
  cases k
  · exact mul_assoc ..
  · change wider _ _ * _ = _ * (wider _ _ * _)
    by_cases hw : wider patch x = 0
    · simp [hw]
    · rw [wider_garden beacon hw, one_mul]

variable [FarApart]

private lemma price_fast (i) (hi : i ∈ fastRaw.tags) (j) :
    MovingDomain.LineExtensionBound (land broad) ((fastRaw.get i).rate j) (pr 328.1) := by
  by_cases hj : j = 3
  · obtain ⟨a, ha, e⟩ := fastBook.clocks i hi
    rw [hj, funext e]
    refine (LineExtensionBound.const _ _).mono ?_
    rw [← norm_abs_eq_norm]
    exact (norm_mono (abs_nonneg _) ha).trans norm_tempo
  · rw [fastBook.blanks i hi j hj]
    exact (LineExtensionBound.zero _).mono (by tfast)

variable [YardLaws]

private lemma clears (k) :
    ∀ i ∈ (book k).tags, ((book k).get i).tilt ≠ 0 →
      ∀ x ∈ Journey.W, spin x + ∑ j, ((book k).get i).rate j x = 0 := by
  cases k
  · intro i hi tilt x hx
    have he : ∑ j, (slowRaw.get i).rate j x = -spin x :=
      eq_neg_of_add_eq_zero_right (slowPlan.slow.cleared i hi tilt x hx)
    change _ + ∑ j, clearing x * (slowRaw.get i).rate j x = 0
    rw [← Finset.mul_sum, he]
    by_cases e : spin x = 0
    · simp [e]
    · rw [clearing_shade ((shade_one (garden_spin e)).trans_ne one_ne_zero),
        one_mul, add_neg_cancel]
  · exact fun i hi tilt => (tilt (fast_tilt i hi)).elim

private lemma rpm_price (k j) :
    Paid (land (ball 405)) (book k) (rpm k j) (pr (if k then 328.1 else 325.1)) := by
  cases k
  · exact toned_rpm slowPlan.slow.valid j clearing throttle_price
      (fun _ hi => slowPlan.slow.rates _ hi j) (show _ ≤ pr 325.1 by tfast)
  · exact toned_rpm fastBook.valid j (wider patch) (wider_price beacon)
      (fun _ hi => price_fast _ hi j) (one_mul _).le

wvariable ReferenceMotion.Days GridOK Cadence.Calendar
  BufferedCylinder.Dates Depth₁ ClockAgreement.ShortGates
wvariable Plate.Charges Plate.Signals

omit [YardLaws] in
private lemma crosses (hi : i ≤ entry) (cap) : Crosses (itinerary i cap) where
  start := start_sync hi
  common := suffix_screen hi
  stable ht := suffix_stable ht
  deep _ _ := sync_deep hi
  clock j hj x hx t ht w hw := by
    have bound : |wider patch x * (fastRaw.get j).rate 3 x| ≤ tempo := by
      obtain ⟨a, ha, e⟩ := fastBook.clocks j hj
      rw [abs_mul, e, abs_of_nonneg (wider_range _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (wider_range _ _).2).trans ha
    exact clock_price beacon hi ht hx hw bound fun hh => (mul_ne_zero_iff.mp hh).1

wvariable Plate.OnScreen ClockAgreement.ThruAgreement Plate.SpinLaw

private theorem planned : Planned where
  zone := zone
  garden := garden_price.restrict (landSub narrower)
  yard := garden_support
  long_ok := full_ok
  short_ok := brief_ok
  lanes_eq := rfl
  ball_eq := rfl
  long_cross := crosses n_le _
  short_cross := crosses le_rfl _
  common_ord := suffix_ord
  gate_mem := sync_mem
  suffix := fun _ ht => reaches_suffix ht.1
  depth := depth_eq
  width := fun _ _ _ => rfl
  sync := fun x hx => by
    have e := ClockAgreement.ThruAgreement.law x hx
    rw [Plate.SpinLaw.impulse] at e
    exact e
  wedge := fun _ => wedge
  valid := by
    rintro (_ | _)
    · exact toned_valid slowPlan.slow.valid (garden_price.ni.mul throttle_price.ni)
    · exact toned_valid fastBook.valid (wider_price beacon).ni
  taper_price := by
    rintro (_ | _)
    · exact shade_price.restrict (landSub narrower)
    · exact (LineExtensionBound.const _ 1).mono norm_one.le
  rate_price := rpm_price
  rates := fun _ _ _ _ _ _ => rpm_factor ..
  clears := clears
  fast := fun i hi j hj => by
    funext x
    change wider _ _ * (fastRaw.get i).rate j x = 0
    rw [fastBook.blanks i hi j hj]; exact mul_zero _
  paid := by
    rintro (_ | _)
    · exact toned_paid slowPlan.paid _ le_rfl
    · exact paid_zero _ _
  positive := by
    rintro (_ | _)
    · exact slowPlan.positive
    · exact fun _ hi tilt => (tilt (fast_tilt _ hi)).elim
  blank := rfl

end

attribute [local instance] Recipe.plan

theorem design [Kit] :
    WStep (ReferenceMotion.Days FarApart GridOK PrimeDay Routes Cadence.Calendar Depth₁
      BufferedCylinder.Dates BufferedCylinder.PaidOK YardLaws Plate.OnScreen
      Plate.Charges Plate.SpinLaw Plate.Work Plate.Signals
      ClockAgreement.ShortGates ClockAgreement.ThruAgreement Material.Beacon.API)
      (Plan Designed : Planned) := by
  filter_upwards with p
  intros
  obtain ⟨χ, hχ⟩ := Material.Beacon.API.reserve 2.5 ⟨by norm_num, by norm_num⟩
  obtain ⟨s, k, hs⟩ := plan_slow scene_good grid_good charge_good
  obtain ⟨f, hf, hi⟩ := plan_fast scene_good grid_good (window_good hχ)
  let r : Recipe := ⟨χ, s, f, k, hχ, hs, hf, hi⟩
  exact ⟨Recipe.plan, ⟨r, rfl⟩, planned⟩

end PressureFeedback.CoupledStages.Reserve.Wayfare

end

end OAI.MathematicalPhysics.NavierStokes
