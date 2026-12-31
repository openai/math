module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Exterior
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Hull
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Course
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Report
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.Bands
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Suppress
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playback
import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Window

/-!
# The reference slot data and its bills

Part of the exterior argument, Paper III §RW.

* Read the exterior prices of II back on the patch, and with
  clearance for the guarding estimates.
* Compare the ambience to the reference in three regions:
  on the hearth, near the canopy and through the winding.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

namespace PressureFeedback.Cage

open Analysis.AsymptoticField PressureFeedback Guard Set
open scoped FastCol

/-! ## Seal geometry -/

section
open BufferedCylinder Day Slot

section

variable [Scale] [p : Params]

wvariable Guard.Shoal

lemma sees {t x} (ht : t ∈ Guard.dSpan) (hd : 0 < Rooms.d t x) (ht' : 1 ≤ t) :
    Guard.SeePole t x := by
  have lo := Guard.switchTime_lt_one.le.trans ht'
  have he : t ∈ Guard.eSpan :=
    ⟨Shoal.parking.1.trans (Shoal.parking.2.trans lo), ht.2⟩
  exact Shoal.pocket_clear ⟨lo, ht.2⟩
    (col_lt zero_le_one ((Shoal.separation he hd).trans_eq norm_one.symm))

end

public theorem clear : WStep (Guard.Shoal DayOK Dates FarApart) (: Cabinet) := by
  filter_upwards with p
  intros
  constructor
  · intro t x ht hd
    exact (Shoal.main_small ht hd).trans (by tfast)
  · intro t x ht hd he
    have hp : t ≤ park :=
      he.trans ((add_le_add le_rfl (mul_le_of_le_one_left BufferedCylinder.gap_pos.le
        (by norm_num : (0.2 : 𝓡) ≤ 1))).trans gap_lt_park.le)
    rw [Shoal.parked ⟨ht.1, hp⟩] at hd
    exact (Guard.round_outer Guard.dRad_pos hd).trans (by tfast)
  · intro t x ht hd he
    rw [norm_smul]
    exact lt_of_le_of_lt (by tfast)
      (mul_lt_mul_of_pos_left (sees ht hd he) (by tfast))

end

/-! ## Reading the reference -/

section
open Transfer JoinedLayer BufferedCylinder Day Material ReferenceMotion Cadence

section
variable [Scale] [p : Params]

variable [Day] [Hall]

lemma moat_size [Depth₁] (t) : 0 < moat t ∧ moat t ≤ 1 :=
  have d : 1 ≤ depth 0 t := Depth₁.line.one_le (Nat.zero_le _) _
  have m : Real.exp (-p.B 282) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.B_pos _).le)
  have pos := zero_lt_one.trans_le d
  ⟨div_pos (Real.exp_pos _) pos, (div_le_one pos).mpr (m.trans d)⟩

wvariable GridOK Days Hours

lemma played : legacy ⊆ (LaunchDepth.Track.screen t1) 0 ∩ Page.day := by
  exact fun t ht => Days.actual ⟨AmbientField.span_hours (Hours.legacy_d ht),
    Week.launch_page.le.trans ht.1⟩

wvariable Recorded

lemma smooth [Slot.Stress] [Transfer.Foundation] {t} (ht : t ∈ legacy) :
    Regular (oldVort t) ∧ Regular (Guard.baseBody t) := by
  have mem : t ∈ Event.domain := by rw [Recorded.domain]; exact (played ht).2
  have law := Foundation.equations
  exact ⟨law.reg.fst.holdLeft mem, law.regB.holdLeft mem⟩

wvariable Plate.OnScreen

omit [Recorded] [Capacity] [Transfer.Nominal] [Transfer.Event] in
lemma agree {t} (ht : t ∈ legacy) :
    LocalAgreement (Plate.play 0).layer Page.layer t :=
  scope_agrees Plate.OnScreen.actual.2 (played ht)

lemma actual {t} (ht : t ∈ legacy) :
    (Plate.play 0).layer.base t = Event.body t := by
  rw [Recorded.body]; exact (agree ht).base

lemma speed {t x} (ht : t ∈ legacy) (hx : x ∈ yard 8) :
    MovingDomain.dot (Plate.y 0) (t, x) = old t (Plate.y 0 (t, x)) := by
  have h := played ht
  refine ((Plate.OnScreen.steps (Nat.zero_le _)).speed _ h.1 _ (yard8_band hx)).trans ?_
  rw [Vortex.current, actual ht, Plate.OnScreen.actual.1 h, ← Recorded.ambient,
    Raw.vel, one_smul, add_comm]
  rfl

lemma ride [YardLaws] {x} (hx : x ∈ yard 8) :
    (⟨Plate.parcel x, fun t => MovingDomain.dot (Plate.y 0)
      (t, x)⟩ : CCurve AsymptoticVector3).Tracks legacy 0 old := by
  have reg : RegularOn (Plate.y 0) (LaunchDepth.Track.screen t1 0 ×ˢ yard 8) :=
    (Plate.OnScreen.steps (Nat.zero_le _)).reg.mono (prod_mono Subset.rfl yard8_band)
  have ho := (LaunchDepth.Track.open_screen t1 0).isOpen.prod (YardLaws.isClopen 8).isOpen
  have s : legacy ⊆ (LaunchDepth.Track.screen t1) 0 := fun _ ht => (played ht).1
  exact {
    ni := ((reg.holdRight hx).mono s).ni
    ni_d := (((reg.cds_univ ho [(1, 0)]).holdRight hx).mono s).ni
    deriv := fun t ht =>
      (reg.regAt (x := (t, x)) (ho.mem_nhds ⟨s ht, hx⟩)).hasDerivAt_dot.hasDerivWithinAt
    err := fun _ ht => norm_le_zero_iff.mpr (sub_eq_zero.mpr (speed ht hx)) }

lemma support {t} (ht : t ∈ legacy) :
    Function.support (oldVort t) ⊆ hearth t := by
  rw [oldVort, ← actual ht]
  have snap := (Plate.OnScreen.steps (Nat.zero_le _)).snap _ (played ht).1
  exact snap.vort_support.trans (image_mono (band_one.trans (yard_mono (by norm_num))))

end

public theorem inheritLayer :
    WStep (FarApart GridOK Days Hours Recorded Transfer.Foundation Depth₁
      Plate.OnScreen Plate.Room Plate.Clear Plate.Charges YardLaws) (: Legacy) := by
  filter_upwards
  intros
  refine {
    support := support
    smooth := smooth
    safe := ?_
    ride := ride
    buffer := ?_
    lip := ?_
    moat_pos := fun t => (moat_size t).1
    moat_small := fun t => (moat_size t).2
  }
  · rintro t _ ht ⟨x, hx, rfl⟩
    have safe := Plate.Clear.label (Nat.zero_le _) _ (played ht).1 _ (yard8_band hx)
    refine ⟨safe.here, ?_⟩
    rcases le_total t 1 with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_lt_of_le (by tfast) (safe.cavity (Or.inr h)))
  · intro t x y ht hx hy
    refine Plate.Room.buffer (Nat.zero_le _) (played ht).1
      (by norm_num : (8 : ℝ) < 9) x hx ?_
    exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hy)
  · rintro t _ _ ht ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [← speed ht hx, ← speed ht hy]
    exact (Plate.Charges.slice (Nat.zero_le _) (by norm_num : (8 : ℝ) < 9) _ (played ht).1).1.lip
      _ hx _ hy

end

/-!
## Safety of the hearth

After parking, compare the old velocity with the guarding velocity.
For a parcel we have this comparison all along it thanks to independent
pole clearance. Thus the holds law applies; we need not argue by a first exit.
-/

section
open BufferedCylinder Day
open PressureFeedback.ReferenceMotion (Plate)

section
wvariable Guard.Shoal FarApart

lemma early_secure {t x} (ht : t ∈ Guard.dSpan) (he : t ≤ park) (hx : ‖x‖ ≤ 1) :
    ‖Rooms.d t x - 1‖ < 1 := by
  have small : clen x < Guard.dRad :=
    col_lt Guard.dRad_pos.le ((norm_clen x).trans_lt (hx.trans_lt (by tfast)))
  rw [Shoal.parked ⟨ht.1, he⟩, Guard.round_full Guard.dRad_pos small.le, sub_self, norm_zero]
  exact zero_lt_one

wvariable Hours Legacy Guard.Shell

lemma watch {t} (ht : t ∈ Guard.dSpan) {x} (hx : Secure t x) :
    ‖x‖ ≤ 1 ∧ ‖Rooms.d t x - 1‖ < 1 := by
  rcases hx with ⟨he, hx⟩ | ⟨spent, hx⟩
  · exact ⟨hx, early_secure ht he hx⟩
  have low := (Legacy.safe ⟨spent, ht.2⟩ hx).1
  refine ⟨low, ?_⟩
  rcases le_total t park with he | hp
  · exact early_secure ht he low
  obtain ⟨y, hy, rfl⟩ := hx
  have sub : Icc park t ⊆ legacy := Icc_subset_Icc Hours.launch_park.le ht.2
  have zone := sub.trans Hours.legacy_d
  have start : park ∈ Icc park t := left_mem_Icc.mpr hp
  have seen (s) : Plate.parcel y s ∈ hearth s := ⟨_, hy, rfl⟩
  have full := early_secure (zone start) le_rfl (Legacy.safe (sub start) (seen _)).1
  have gap {s} (hs : s ∈ Icc park t) :
    VGap old Keel.v Guard.toll s (Plate.parcel y s) := by
    have e := Legacy.safe (sub hs) (seen s)
    exact (Shell.riding ⟨hs.1, (sub hs).2⟩ (e.1.trans (by tfast)) e.2).symm.weaken (by tfast)
  have z := ((Legacy.ride hy).mono sub).weaken (show 0 ≤ Guard.toll from (Real.exp_pos _).le)
  exact um_trans_lt (Shoal.main.holds hp zone (z.vgap (fun _ hs => gap hs))) full

end

public theorem safety :
    WStep (FarApart Hours Guard.Shoal Legacy Guard.Shell) (: Security) := by
  filter_upwards
  intros
  constructor
  intro t x y ht hy hxy
  have here := watch ht hy
  refine ⟨um_transfer here.1 hxy (by tfast), ?_⟩
  refine le_of_lt (lt_trans (b := (1 : 𝓡) - 0.000004) (by norm_num)
    (near_lower (um_trans_lt ?_ here.2)))
  have gap := Shoal.main.lip ht ht x y
  rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)] at gap
  exact (gap.trans (mul_le_mul_of_nonneg_left hxy (Real.exp_pos _).le)).trans_lt (by tfast)

end

/-!
## Slot exterior self estimates from II

* Plate.Source gives dark and removes the fade in late.
* Plate.Exterior uses crisp-film bounds through parking.
  Depth through onset ≥ exp(B 700) by grid depth law.
  Thus faint follows, through the stress term as well.
* For compare, use also the small stress coefficient.
* From parking use the backing estimates of II.
-/

section
open Transfer JoinedLayer BufferedCylinder Cadence ReferenceMotion Day
open scoped Matrix Matrix.Norms.Elementwise

section
variable [Scale] [p : Params]

open Metric

variable {t : 𝓡} {x : AsymptoticVector3}
wvariable Day Hall Depth₁

lemma depth_one (t) : 1 ≤ ReferenceMotion.depth 0 t := Depth₁.line.one_le (Nat.zero_le _) _

wvariable FarApart GridOK

lemma deep_discount (ht : t ≤ onset) :
    Guard.micro 240 / ReferenceMotion.depth 0 t ≤ Guard.micro 296 := by
  have d := Depth₁.line.toGate (Nat.zero_le _) GridOK.b.lt.le
    (show t ∈ (LaunchDepth.Track.toGate t1) _ from
      ⟨t, ht, by rw [sub_self, norm_zero]; exact Real.exp_pos _⟩)
  exact (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
    (GridOK.b.lo.trans d)).trans (by tfast)

wvariable Days Recorded Hours Plate.OnScreen Plate.Exterior

omit [Depth₁] [FarApart] in
lemma leading (ht : t ∈ legacy) (h : t ≤ park) (x) :
    VGap Guard.baseBody 0 (Guard.micro 240 / ReferenceMotion.depth 0 t) t x := by
  rw [VGap.iff_zero, Guard.baseBody, Recorded.body, ← (agree ht).base]
  exact Plate.Exterior.leading _ ⟨Week.launch_page.le.trans ht.1, h⟩ x

wvariable Guard.Gentle Legacy Guard.Backing

lemma combined (ht : t ∈ legacy) (region : park ≤ t ∨ 1 < ‖x‖) :
    VGap Transfer.combo Guard.baseBody (Guard.micro 296) t x := by
  have j : JetBound (closedBall 0 (Guard.micro 272))
    (Transfer.combo t - Guard.baseBody t) x (Guard.micro 297) := by
    by_cases h : park ≤ t
    · rw [Backing.late _ h]
      exact Backing.error _ ⟨h, ht.2⟩ x
    have big := region.resolve_left h
    have v := Plate.Exterior.first_variation t
      ⟨Week.launch_page.le.trans ht.1, le_of_not_ge h⟩ x big
    have e : Transfer.combo t = Guard.baseBody t + Slot.tau • Event.b1 t := rfl
    rw [e, add_sub_cancel_left, Recorded.b1, ← (agree ht).b1]
    refine (((JetBound.const Slot.tau).mono Gentle.bound).smul
      ((v.right ?_).mono (div_le_self (Real.exp_pos _).le (depth_one _)))).mono (by tfast)
    exact fun _ hx => ⟨mem_closedBall_self (by tfast),
      closedBall_subset_closedBall (le_trans (by tfast) big.le) hx⟩
  have r : RegularAt (Guard.baseBody t) x := (Legacy.smooth ht).2.regAt Filter.univ_mem
  exact VGap.of_jetNorm_sub j r.diff (by tfast) (by tfast) (by tfast)

end

public theorem ledger :
    WStep (FarApart Hours GridOK Depth₁ Days Recorded Legacy
      Plate.OnScreen Plate.Source Plate.Exterior Guard.Backing Guard.Gentle) (: Ledger) := by
  filter_upwards
  intros
  have small t (ht : t ∈ legacy) (h : t ≤ park) (x) : VGap Guard.baseBody 0 (Guard.micro 240) t x :=
    (leading ht h x).weaken (div_le_self (Real.exp_pos _).le (depth_one _))
  constructor
  · intro t ht
    funext x
    rw [Transfer.source, Plate.Source.zero
      (.inl (ht.trans Week.launch_page.ge)), zero_smul, Pi.zero_apply]
  · intro t x ht big
    have l : t ∈ legacy := ⟨ht.1, ht.2.trans Hours.onset_last.le⟩
    have cmp := combined l (.inr big)
    have z := (leading l (ht.2.trans Hours.parking.le) x).weaken (deep_discount ht.2)
    exact (cmp.trans z).of_smul_zero (Plate.Source.width t).norm rfl
  · intro t x ht region
    have l := Hours.late_legacy ht
    have g := GridOK.timed₁.laws.gate_lt GridOK.b.pos GridOK.b.lt.le
    have play := (played l).1
    have common : t ∈ common 0 :=
      ⟨play.1, t, g.le.trans ht.1, by rw [sub_self, norm_zero]; exact Real.exp_pos _⟩
    have e : Transfer.source t =
      Transfer.combo t := by funext x; rw [Transfer.source, Plate.Source.present _ common, one_smul]
    rw [VGap, e]
    exact (combined l region).symm
  · intro t ht x
    rcases le_total t park with h | h
    · exact (small t (Hours.late_legacy ht) h x).weaken (by tfast)
    obtain ⟨_, l, j⟩ := Backing.interior
    have gap := combined (Hours.late_legacy ht) (x := x) (.inl h)
    rw [VGap, Backing.late _ h] at gap
    exact (VGap.weaken (VGap.symm gap) (by tfast)).trans
      (VGap.jetNorm_zero (j _ ⟨l.le.trans h, ht.2⟩ x) (by tfast) (by tfast) (by tfast))
  · intro t ht
    exact small t ⟨Hours.startB.le.trans ht.1, ht.2.trans Hours.park_last.le⟩ ht.2

end

/-!
## Increment bounds from aperture accounting

When measuring the increment in `weather` rather than `baseline`,
the pin corrections mustn't be simply canceled between versions.

For fixed time there are two linear maps, from regular and exterior
increments to incident. Use the same vent extensions as in
manufacturing the atmosphere, since we have the same clearance.
For each component we have a full-space smooth field:
* value and derivative are bounded by [250] times the input
* in enclosure it actually agrees with the formula

Thus if inputs are tiny (≤[-301]) we pay tiny (≤[-300]), also
for the Lipschitz constant.
-/

section
open IV ReturnCalibration Coupon

section
variable [Scale] [Params] [Repinning.Base] [Coupon]

noncomputable abbrev baseline := Ports.incident Repinning.Base.regular Repinning.Base.outgoing

noncomputable abbrev bias := weather - Repinning.Pack.ambient 0

end

open AmbientField Ports Metric Filter
open scoped Topology

section
variable [Scale] [Params]

variable [Vent] {t : 𝓡} {x : AsymptoticVector3}

noncomputable abbrev extend (t : 𝓡) (h j : Line) :=
  Vent.flatReg .wide (h t) + Vent.flatPole (1, Slot.center t) (child j t)

lemma reg [Vent.Law] (t) (h j : Line) : Regular (extend t h j) :=
  RegularOn.add
    ((Vent.Law.flat_reg .wide).joint.reg.comp (.prod (.const _) .id) (mapsTo_univ ..))
    (Vent.Law.flat_pole.joint.reg.comp (.prod (.const _) (.prod (.const _) .id)) (mapsTo_univ ..))

wvariable FarApart Cabinet Vent.Law

variable [HarmCol]

section
wvariable Guard.Shoal

omit [FarApart] in
lemma germ (ht : t ∈ Guard.dSpan) (hx : 0 < Rooms.d t x) (h j : Line) :
    extend t h j =ᶠ[𝓝 x] Ports.incident h j t := by
  filter_upwards [(continuous_seal ht).continuousAt (lt_mem_nhds hx)] with y hy
  have b := Cabinet.wide ht hy
  unfold extend Ports.incident Ports.exterior
  rw [Pi.add_apply, Pi.add_apply, (Vent.Law.flat_reg .wide).core (h t) b]
  refine congrArg₂ (· + ·) rfl (sing_flat _ b ?_)
  rcases lt_or_ge t 1 with k | k
  · exact .inr (child_before k)
  left
  rw [Vent.clear, one_smul]
  exact Cabinet.clear ht hy k

end

omit [Guard.Rooms] [Cabinet] [HarmCol] in
lemma jet {h j : Line} (a : ‖h t‖ ≤ legit) (b : ‖child j t‖ ≤ legit) (y) :
    JetBound (closedBall 0 (Guard.micro 250)) (extend t h j) y (Guard.micro 301) := by
  let l : Position := (1, Slot.center t)
  refine ((((Vent.Law.flat_reg .wide).jet (h t) y).mono_set (fun _ hv =>
    (mem_closedBall_zero_iff.mp hv).trans (by tfast))).add
      ((Vent.Law.flat_pole.jet (child j t) l y).right ?_)).mono
    (max_le ((mul_le_mul_of_nonneg_left a (by tfast)).trans (by tfast))
      ((mul_le_mul_of_nonneg_left b (by tfast)).trans (by tfast)))
  intro v hv
  exact (max_le (norm_zero.trans_le (norm_nonneg v)) le_rfl).trans
    ((mem_closedBall_zero_iff.mp hv).trans (by tfast))

wvariable Forecast Guard.Shoal Voucher

lemma here (ht : t ∈ Guard.dSpan) (hx : 0 < Rooms.d t x) :
    (RegularAt (baseline t) x ∧ VGap Cloud.H baseline (Guard.micro 299.5) t x) ∧
    ‖bias t x‖ ≤ Guard.micro 299 ∧
    ∀ y, 0 < Rooms.d t y → ‖bias t x - bias t y‖ ≤ Guard.micro 299 * ‖x - y‖ := by
  have tm := span_hours ht
  have c := Voucher.resident.cheap
  have a : ‖ideal.h t‖ ≤ legit := c.bill.h.val.bound tm
  have b : ‖child ideal.j t‖ ≤ legit := by
    unfold child
    split
    · rename_i h; exact c.bill.j.val.bound (warp_psi_hours h)
    rw [norm_zero]; tfast
  have r : RegularAt (baseline t) x :=
    ((reg t _ _).regAt univ_mem).congr (germ ht hx _ _).symm
  have p : 0 < Guard.micro 250 := by tfast
  constructor
  · have j : JetBound (closedBall 0 (Guard.micro 250)) ((Ports.incident ideal.H ideal.J - baseline) t)
        x (Guard.micro 301) := by
      rw [Repinning.Pack.H, Repinning.Pack.J, Ports.incident_add, baseline, add_sub_cancel_left]
      exact (jet a b x).congr (germ ht hx _ _).symm
    exact ⟨r, ((Forecast.gap ht hx).weaken (by tfast)).trans
      (VGap.of_jetNorm_sub j r.diff p (by tfast) (by tfast))⟩
  have e : ‖ideal.effective t‖ ≤ legit := by
    rw [Repinning.Pack.effective, Pi.sub_apply, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le a ((norm_neg _).le.trans (c.r.hist.val.bound tm)))
  rw [bias, weather, Repinning.Pack.ambient_eq ideal, add_sub_cancel_left, Repinning.Pack.incident,
    ← (germ ht hx _ _).self_of_nhds]
  refine ⟨(jet e b x).norm.trans (by tfast), fun y hy => ?_⟩
  rw [← (germ ht hy _ _).self_of_nhds, mul_comm _ ‖_‖]
  exact ((reg t _ _).lip_of_cjet isOpen_univ (fun _ _ => trivial) p (fun z _ => jet e b z)).trans
    (mul_le_mul_of_nonneg_left (by tfast) (norm_nonneg _))

end

end

/-!
## Ripple

Through hearth (secure), can evaluate both ambient fields
exactly in terms of the aperture. Difference equals bias.
-/

section
open Transfer JoinedLayer Cadence ReferenceMotion
open ReturnCalibration (Voucher)
open AmbientField (Vent)

public theorem ripple [HarmCol] :
    WStep (FarApart Guard.Shoal Forecast Cabinet ReturnCalibration.Voucher Vent.Law
      Security GridOK Hours Days Recorded
      Plate.OnScreen Plate.Clear Plate.Incident) (: Ripple) := by
  filter_upwards
  intros
  have reduction {t x} (ht : t ∈ legacy) (hx : x ∈ hearth t) :
      0 < Rooms.d t x ∧ (Cloud.H - Event.ambient) t x = bias t x := by
    have d := Hours.legacy_d ht
    obtain ⟨n, p⟩ := Secure.inside (.inr ⟨ht.1, hx⟩) d
    have high : 0 < Rooms.d t x := lt_of_lt_of_le (by norm_num) p
    refine ⟨high, ?_⟩
    have h := played ht
    have safe : Repinning.Safe t x := by
      obtain ⟨z, hz, rfl⟩ := hx
      exact Plate.Clear.label (Nat.zero_le _) _ h.1 _ (yard8_band hz)
    rw [Pi.sub_apply, Pi.sub_apply, Forecast.core d high n, Recorded.ambient,
      ← Plate.OnScreen.actual.1 h, Plate.Incident.actual t h.1 x safe]
    rfl
  constructor
  · intro t x ht hx
    rw [(reduction ht hx).2]
    exact (here (Hours.legacy_d ht) (reduction ht hx).1).2.1
  · intro t x y ht hx hy
    rw [(reduction ht hx).2, (reduction ht hy).2]
    exact (here (Hours.legacy_d ht) (reduction ht hx).1).2.2 _ (reduction ht hy).1

end

/-!
## Comparing with the guards

Roof: aperture increment through enclosure, Lift regular estimate on the
plate, Echo + Lift singular equality. Shell formula wherever lit;
enclosure provides cabin and unoccluded (from Cabinet). Also have
source regularity from Shell.

Low: same increment and Lift through parked enclosure. Singular part
zero as before issue (Echo negative). Panoramic applies in a large
radius. Thus H close to regular, then to ideal by MainDelivery.
-/

open Filter Transfer BufferedCylinder Day NominalLaunch Metric
open ReturnCalibration (Voucher)
open AmbientField (Vent)
open scoped Topology

section
variable [Scale]

variable {t : 𝓡} {x : AsymptoticVector3}

lemma hour : Guard.dSpan ⊆ Icc 0 Slot.last :=
  Icc_subset_Icc_left Guard.dStart_pos.le

variable [HarmCol]

wvariable Transfer.Lift Repinning.Receipt Transfer.Proper

omit [HarmCol] in
lemma split (ht : t ∈ Guard.dSpan) :
    baseline t = Slot.regField (Transfer.payload t) + Guard.singular t := by
  rw [baseline, Ports.incident, Repinning.Receipt.regular, Ports.exterior,
    Repinning.child_base, Lift.singular t (.inl ht.2)]
  rfl

wvariable Guard.Shoal FarApart Forecast Cabinet ReturnCalibration.Voucher Vent.Law

lemma compare (ht : t ∈ Guard.dSpan) (d : 0 < Rooms.d t x)
    {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (jet : JetBound (closedBall 0 1)
      (v t - (Transfer.plate t + Guard.singular t)) x Transfer.liftError) :
    RegularAt (v t) x ∧ VGap Cloud.H v (Guard.micro 299) t x := by
  obtain ⟨r, g⟩ := (here ht d).1
  suffices j : JetBound (closedBall 0 1) (v t - baseline t) x Transfer.liftError by
    have tiny : Transfer.liftError ≤ Guard.micro 299 := by tfast
    refine ⟨?_, (g.weaken (by tfast)).trans
      (VGap.of_jetNorm_sub j r.diff one_pos tiny (by rwa [div_one])).symm⟩
    simpa only [Pi.sub_apply, sub_add_cancel] using j.reg.add r
  have z := Lift.approx _ (hour ht) x ((Shoal.main_small ht d).trans (by tfast))
  rw [split ht, ← sub_add_sub_cancel (v t) (Transfer.plate t + Guard.singular t),
    add_sub_add_right_eq_sub]
  exact (jet.add (z.mono_set (closedBall_subset_closedBall (by tfast)))).mono (max_le le_rfl le_rfl)

end

public theorem arch [HarmCol] :
    WStep (FarApart Forecast Cabinet ReturnCalibration.Voucher Vent.Law
      Guard.Shoal Guard.Shell Hours Dates Repinning.Receipt Transfer.Proper
      Transfer.Echo Transfer.Lift Transfer.Panoramic MainDelivery) (: Arch) := by
  filter_upwards
  intros
  constructor
  · intro t x ht d region
    have h : t ∈ Guard.life := Icc_subset_Icc_left Guard.neg_one_lt_dStart.le ht
    have lit : Guard.Lit t x := by
      right
      by_cases e : park ≤ t
      · exact .inl e
      have r := region.resolve_right e
      rw [Shoal.parked ⟨ht.1, le_of_not_ge e⟩] at r
      exact .inr (lt_of_lt_of_le (by tfast) (Guard.round_inner Guard.dRad_pos r))
    have un : Guard.Unoccluded t x := by
      rcases le_total t 1 with l | l
      · exact .inl l
      have clear := Cabinet.clear ht d l
      rw [norm_smul, mul_comm] at clear
      exact .inr ((inv_lt_iff_one_lt_mul₀ (by tfast)).mpr (lt_trans (by tfast) clear))
    have a := Shoal.inscribed h ((Shoal.main_small ht d).trans (by tfast))
    have e := Shell.formula h (Shoal.contained h (a.symm ▸ zero_lt_one)) lit un
    refine ⟨(Shell.source_regular h).regAt univ_mem, compare ht d ?_⟩
    refine ((JetBound.const (0 : AsymptoticVector3)).mono
      (by rw [norm_zero]; exact (Real.exp_pos _).le)).congr ?_
    filter_upwards [e] with y hy
    simp only [Pi.sub_apply, hy, Pi.add_apply]
    abel
  intro t x ht d
  have l := ht.2.trans Hours.before.le
  have h : t ∈ Guard.dSpan := ⟨ht.1, l.trans Slot.one_lt_last.le⟩
  have hx := Guard.round_outer Guard.dRad_pos
    (by rwa [← Shoal.parked ht] : 0 < roundMask dRad x)
  refine ⟨hx, compare h d ?_⟩
  have pan := Panoramic.plate_jet _ (hour h) x (hx.trans (by tfast))
  have del := MainDelivery.early (t := t)
    ⟨Guard.turn_lt_dStart.le.trans ht.1, ht.2.trans Dates.park_lt.le⟩
    (hx.trans (by tfast))
  rw [Guard.singular_early Echo.negative l, add_zero, ← neg_sub, ← sub_add_sub_cancel
    (Transfer.plate t) (Transfer.regular t)]
  exact (((pan.mono_set (closedBall_subset_closedBall (by tfast))).add
    (del.mono_set (fun _ hx => (mem_closedBall_zero_iff.mp hx).trans (by tfast)))).mono
      (max_le le_rfl le_rfl)).neg

end PressureFeedback.Cage

end OAI.MathematicalPhysics.NavierStokes
