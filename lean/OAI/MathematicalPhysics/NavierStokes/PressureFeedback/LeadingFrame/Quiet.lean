module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Calibration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Dock
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Toll
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Light.ShieldLightingCriterion
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Basics
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Pane

/-!
# Entering the two Q performances

Paper III §RQ. Begin sessions and present all geometrical offers,
whether conducting the bright performance or the dark one.
This time the leading geometry is over the cleared net,
with a rate correction.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Cadence Stamp PortEnvironment ApertureScript NonlinearStack MovingDomain FinalInsertion

namespace Quiet
open Room InsertionBounds

variable [Scale] [p : Params]

/-!
## Opening the Q slots

Through both plays (dark or not), the entering configuration
comes from the cleared, quiet sectors. Here the vertical
label width may jump: precision pairs for all low-depth
times, and tracking at the actual width.
-/

section
wvariable FinalInsertion.Room BufferedCylinder.Day
  BufferedCylinder.Hall Encore Act WindingPlacement.Interlude

abbrev stream : PaidRoute :=
  ⟨.Q, world.start, ⟨world.U, Launch.K.clock.width⟩, d₂ false nodeV⟩

wvariable Material.Farm InsertionBounds LaunchLabels.Address Badge Collars Harp Stage Gates

def session (d : Bool) : Session world 16 6 where
  ch := relay
  b := flag d
  pantry := pantry d
  correction := some rootStrain
  fee := p.B 812.2
  tax := cupFee
  m := .Q
  widths := Launch.K.clock.width
  depth := d₂ false nodeV
  vertical := 1
  rig := rigQ highQ
  slot := pitchQ
  ear := HearQ.q
  spin := 0
  root z := line base.Y z.1

end

section

wvariable Location

lemma region {x} (hx : x ∈ world.W) : x ∈ Atlas.red := Location.W.subset hx

lemma screen : world.U = (LaunchDepth.Track.screen t2) nodeV := Location.U

wvariable WindingPlacement.Interlude Atlas.Publish Atlas.Premium

omit [FinalInsertion.Room] [Location] in
lemma flag_red : Atlas.Flag nodeV base.Y := by
  rw [Atlas.Publish.y]
  exact (Atlas.Premium.raw 0).flag

lemma issuing {x} (hx : x ∈ world.W) :
    Atlas.Signal nodeV (line base.Y x) :=
  flag_red.lane x (region hx)

wvariable FarApart Badge GridOK Settled Tuned Harp Collars

lemma petite (d) {z t} (hz : z ∈ (flag d).S) (ht : t ∈ world.U)
    (v) (hv : v ∈ (Ledger.pet (pantry d).ledger) t) :
    (session d).Match z (z+v) ∧ (session d).Now z (z+v) t := by
  obtain ⟨next, cap, pay⟩ := forward (Tuned.heading d) hz ht hv
  change ‖_‖ < 1 at pay
  have pay := (norm_fst_le _).trans_lt pay
  change ‖(desk d).L.cap t ((z+v).1 - z.1)‖ < 1 at pay
  rw [desk_cap, StressInverse.cap_lt (H := width)
    (Z := Era.cap t) (Real.exp_pos _) (Launch.K.H_le _)] at pay
  have wide : Atlas.Wide base.Y := Atlas.Publish.y.symm ▸ Atlas.Premium.wide 0
  obtain ⟨tracks, low⟩ := wide t (screen.subset ht) _ (region hz.1) ((z+v).1)
    ((norm_hor_le _).trans (pay.1.le.trans (by tfast))) pay.2
  have fee := (norm_le_pi_norm ((z+v).1 - z.1) 2).trans_lt
    (pay.1.trans (show width⁻¹ < 1 by tfast))
  refine ⟨⟨hz, next, cap, fee, fun u hu => low _ (screen.subset hu)⟩, ?_⟩
  rcases lt_or_ge (stream.m.b ^ 100) (stream.R t) with hi | hi
  · exact .inr ⟨hi, tracks⟩
  · exact .inl (low t (screen.subset ht) hi)

wvariable Playbill.Theatre Opened CastTicket Lamp TimeStamps StationLaw MeasureQ RungQ

lemma stage (d) : (session d).Playing := by
  have tour : stream = tourK := by rw [stream, Location.start, Location.U]; rfl
  have season : stream.Season (Budget.Q.h^2) := tour.symm ▸ Seasons.k
  exact {
    order := ⟨CastTicket.start, (fun n => Bool.noConfusion n), (fun n => Bool.noConfusion n), rfl⟩
    ticket := CastTicket.ticket d
    heading := Tuned.heading d
    nonneg := by change 0 ≤ p.B _; tfast
    small := by change Real.exp _ ≤ Budget.Q.e; tfast
    widths := by
      change _ = (desk d).clock.width
      rw [station_eq]; rfl
    route := season.ok
    narrow := season.narrow
    welcome hz := by
      -- Receipt also covers these widths
      apply PaidRoute.welcome season.narrow
      have r := (issuing hz.1).receipt
      change Receipt .clear stream.S stream.R (line base.Y _)
      rw [tour]
      refine ⟨r.toRuns, r.shape, fun t ht w hw => r.day t ht w ?_⟩
      exact (TimeStamps.k (c := cargoP 0)).has_width ht hw
    base {z} hz := by
      -- Rate correction recovers the absolute base path
      rw [show (session d).ch.base = root from CastTicket.base]
      intro t ht
      obtain ⟨a, b⟩ := root_correct (q := (t, z)) ⟨ht, hz.1, trivial⟩
        ((issuing hz.1).receipt.det _ (screen.subset ht))
      exact Prod.ext a b
    charged hz := ⟨0, screen.symm ▸ (issuing hz.1).quiet, rfl,
      (fun n => Bool.noConfusion n), (fun _ _ => rfl)⟩
    petite := petite d
    source := rfl
    costumes := costumesQ highQ (show _ ≤ Budget.Q.h by tfast)
    grip := RungQ.q _
    sound hz := PaidRoute.beaconQ season.ok season.narrow season.exposing (region hz.1).1
      (fun i => MeasureQ.q i _) }

end

/-!
## Lighting through Q

Both stars (sun; also moon for dark). Checks on mask:

* Moon (dwell): for the probe's physical covector, the formula
  after the clock flash gives its cost in terms of the root gauge
  and elapsed shear. Clock covector has the simpler formula.
* Sun: the clock reacts so little that for the proxy test along
  vertical discs in the workspace we can still use the untouched
  root.
-/

open Light Orr

section
omit p

variable {F : AsymptoticMatrix3} {f : GramTriple}

/-- Clock price. -/
lemma norm_clock (hd : F.det = 1) (vf : f.Valid) (s : Seat) (t)
    (e : s.frame t = f.push F) (c : 𝓡) :
    ‖dual F (c • f.ky)‖ = ‖c‖ * Stamp.wedge s t := by
  rw [dual, Matrix.mulVec_smul, ← vf.push_ky hd, norm_smul,
    wedge, e, ← (vf.push hd).clen_ky, norm_clen]

open ShearAmplifier.Sharp

/-- Probe price after the clock flash. -/
lemma norm_probe (hd : F.det = 1) {c : Stroke} {D} (h : c.Good D)
    (s : Seat) {a t} (launch : a = s.launch) (ha : a ∈ D) (ht : t ∈ D)
    (e : EqOn s.frame (fun u => f.push (c.F u)) D)
    (child : F = c.child a t) (L v)
    (flash : ∃ g, Stroke.Axis f c.k g ∧ c.Flash D g ∧ Stroke.amp f c.k g = L) :
    ‖dual F (RegistrationParameters.probeK v f)‖ = wedge s t * distance s L v t := by
  obtain ⟨g, axis, hn, rfl⟩ := flash
  have ok := axis.valid.push hd
  have fee : ‖(f.push F).ky‖ = wedge s t := by
    rw [ok.norm_ky, wedge, norm_mul, GramTriple.norm_D, GramTriple.norm_q, e ht, child, axis.child_X,
      GramTriple.push_d, GramTriple.push_d, axis.child_d]
  subst a
  have shape : (f.push F).shape = PlaneKinematics.Shape.hor
    (Stroke.amp f c.k g) s.launch s.shape t := by
    rw [child, axis.child_shape h hn ha ht]
    exact PlaneKinematics.Shape.hor_agrees h.ord ha
      (fun _ hu => congrArg GramTriple.shape (e.symm hu)) _ ht
  change ‖_ *ᵥ side f v‖ = _
  rw [← Ellipse.push_side axis.valid hd, Ellipse.norm_side ok, fee, shape, max_comm]
  rfl

end

section

wvariable FinalInsertion.Room BufferedCylinder.Day
  BufferedCylinder.Hall Act Encore WindingPlacement.Interlude
wvariable Harp LaunchLabels.Address Material.Farm Badge Collars InsertionBounds Stage Gates

variable (d : Bool) (q : Cue)

/-- Evidence at a gate before issuing the offer. -/
structure Gate : Prop extends (session d).Present 0 q where
  played : q = .probe → (session d).Action 0 .clock

abbrev mask (z : Light.Z) := ((session d).bo q).mask z ≠ 0

variable {d q}

lemma cases_used (u : (session d).Uses q) : q = .clock ∨ q = .probe := by
  cases q
  · exact Bool.noConfusion u
  · exact Bool.noConfusion u
  · left; rfl
  · right; rfl

namespace Gate

variable {z : Light.Z}

lemma nz (h : Quiet.Gate d q) (hz : z ∈ Light.here) (m : mask d q z)
    {t} (ht : t ∈ world.U) : (session d).K 0 q (t, z) ≠ 0 := by
  have v := h.valid h.used
  rw [h.physical hz ht]
  rw [dual]
  exact fun e => v.onBuffer hz (v.onMask hz m) (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (by simp [(h.garb hz).det t ht]))
    (e.trans (Matrix.mulVec_zero _).symm))

lemma clock (h : Quiet.Gate d .clock) (hz : z ∈ Light.here)
    {i} (ear : (session d).ear z (.clock i)) {t} (ht : t ∈ world.U) :
    ‖(session d).K 0 .clock (t, z)‖ = ‖(session d).rig.factor‖ * wedge (seatQ i z.1) t := by
  rw [h.physical hz ht, show ((session d).bo .clock).k z = _ from h.k_strong hz ear (by simp)]
  exact norm_clock ((h.garb hz).det t ht) (h.guise hz ear).valid _ _
    (congrArg (GramTriple.push _ ∘ Prod.fst) (h.clock_entry rfl 0 hz ht).symm) _

lemma peek (h : Quiet.Gate d .probe) (hz : z ∈ Light.here)
    (launch : world.start = base.launch)
    {i b j} (ear : (session d).ear z (.probe i b j)) {t} (ht : t ∈ world.U) :
    ‖(session d).K 0 .probe (t, z)‖ =
      wedge (seatQ i z.1) t *
      distance (seatQ i z.1) (rateQ i b z.1) (meshQ.slope j) t := by
  have a := h.played rfl
  rw [h.physical hz ht, h.probe hz ear]
  exact norm_probe ((h.garb hz).det _ ht) (a.record hz).good _ launch h.route.start ht
    (a.frame hz (a.clock_entry rfl 0 hz)) (a.child hz ht) _ _ (a.struck hz ear)

section
wvariable Location Settled Lamp Damped

lemma low (h : Quiet.Gate d q) (hz : z ∈ Light.here) (m : mask d q z)
    {t u} (ht : t ∈ world.U) (hu : u ∈ world.U)
    (early : t ≤ Era.rise) (early' : u ≤ Era.rise) (step : ‖u - t‖ ≤ Era.low) :
    ‖(session d).K 0 q (u, z)‖ = ‖(session d).K 0 q (t, z)‖ := by
  have damp (i) (land : z.1 ∈ landQ i) := Damped.same i z.1 land t
    ((room_time d).subset ht) early u ((room_time d).subset hu) early' step
  obtain ⟨tag, rfl, ear⟩ := h.tag_of_mask h.used hz m
  cases tag with
  | one | two => exact Bool.noConfusion h.used
  | clock i =>
    change ‖(session d).K 0 .clock _‖ = ‖(session d).K 0 .clock _‖
    rw [Gate.clock h hz ear hu, Gate.clock h hz ear ht,
      (damp i ((h.here hz).clock ear).1).1]
  | probe i b j =>
    have play := (h.here hz).probe ear
    have dw := damp i ((h.here hz).clock play.same).1
    change ‖(session d).K 0 .probe _‖ = ‖(session d).K 0 .probe _‖
    rw [Gate.peek h hz (room_start d) ear hu, Gate.peek h hz (room_start d) ear ht, dw.1]
    refine congrArg _ (dw.2 b play.beat _ (norm_le_norm_of_abs_le_abs ?_))
    have fee := ((Lamp.menuQ i).fees _ play.beat _ (region hz.1).1).1.1
    have nz : widthQ (rateQ i b z.1) ≠ 0 :=
      mul_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le fee)) (cpowN_pos _).ne'
    rw [← div_le_one (abs_pos.mpr nz), ← abs_div]
    exact play.slope.le

end

/-! ### Sun -/

wvariable FarApart

lemma pass [StepAPI] (h : Quiet.Gate d q) (hz : z ∈ Light.here)
    {t} (ht : t ∈ world.U) (high : stream.High t) :
    ‖(session d).K 0 q (t, z) - basis z t (((session d).bo q).k z)‖ ≤
      Budget.Q.b⁻¹ * ‖basis z t (((session d).bo q).k z)‖ := by
  have p (k) : basis z t k = dual ((session d).entry 0 .clock z t).1 k := by
    obtain ⟨_, _, seed, _⟩ := h.welcome hz
    rw [h.clock_entry rfl 0 hz ht, dual, inv_of_det_one (seed.det _ ht)]
    rfl
  rw [h.physical hz ht, p]
  rcases cases_used h.used with rfl|rfl
  · rw [sub_self, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr Budget.Q.b_pos.le) (norm_nonneg _)
  · have a := (h.played rfl).paid hz
    exact ((a.high ht high).dual_move (a.next.det _ ht) _).trans
      (mul_le_mul_of_nonneg_right (a.kick.deep t ht high) (norm_nonneg _))

end Gate
end

/-! ### Weather and banner caps -/

wvariable GridOK FarApart Location

section
wvariable Stage Gates

lemma cap {z z' : Light.Z}
    (hx : ‖z'.1 - z.1‖ < width⁻¹)
    (hv : ‖(z'.1-z.1) 2‖ < Era.wind⁻¹)
    (ha : ‖world.da * (z'.2 - z.2)‖ < 1) (d) :
    ‖(flag d).cap (z' - z)‖ < 1 := by
  refine max_lt ?_ ha
  change ‖dxStatic * _‖ < 1
  rw [Location.dxStatic]
  exact (StressInverse.cap_lt (Real.exp_pos _) width_wind).mpr ⟨hx, hv⟩

lemma wind_cap (z : Light.Z) (a) (ha : ‖a‖ < Era.wind⁻¹) (d) :
    ‖(flag d).cap (Light.wind z a - z)‖ < 1 := by
  have n : ‖(Light.wind z a).1 - z.1‖ < Era.wind⁻¹ := by
    simpa [Light.wind, norm_smul, asymptoticUnitVec, Pi.norm_single]
  exact cap (n.trans_le (inv_anti₀ (Real.exp_pos _) width_wind))
    ((norm_le_pi_norm _ _).trans_lt n) (by simp [Light.wind]) _

end

wvariable Calendar BufferedCylinder.Dates Routes

lemma moon : Light.moon ⊆ world.U := by
  rw [Location.U]
  exact fun _ h => (Launch.era_lot h.1 h.2).1

lemma sun : Light.sun ⊆ world.U :=
  fun _ h => moon ⟨h.1, h.2.trans Era.map.rise.1.le⟩

wvariable Depth₂ Settled Lamp Damped Collars
wvariable WindingPlacement.Interlude Harp Stage Gates Opened
variable [AwakeAPI]

variable {d : Bool} {q : Cue}

lemma Gate.lit [StepAPI] (h : Quiet.Gate d q) : (session d).Lighting q := by
  intro χ K hc hk ec ek
  have eq {z} (hz : z ∈ Light.here) {t} (ht : t ∈ world.U) :=
    ek (t, z) ⟨ht, hz⟩
  refine Light.shield d (mask := mask d q) hc hk
    (fun p hp h => (ec p hp).symm.trans_ne h) {
      low := ?_
      nz := ?_
      proxy := ?_ }
  · intro z hz m t ht u hu step
    rw [eq hz (moon ht), eq hz (moon hu)]
    exact h.low hz m (moon ht) (moon hu) ht.2 hu.2 step
  · intro z hz m t ht
    rw [eq hz (moon ht)]
    exact h.nz hz m (moon ht)
  · intro z hz m
    refine ⟨((session d).bo q).k z, _, inv_lt_one_of_one_lt₀ Budget.Q.tilt, ?_⟩
    intro a ha x hx _ t ht
    have high : stream.High t :=
      lt_of_lt_of_le (by tfast) (Atlas.at_V (subset_thicken (Real.exp_pos _) ht.2))
    rw [eq hx (sun ht)]
    have next := h.pass hx (sun ht) high
    have same : ((session d).bo q).k z = ((session d).bo q).k x := by
      obtain ⟨tag, rfl, ear⟩ := h.tag_of_mask h.used hz m
      have their := h.grip.expand hz hx (wind_cap z a ha d) ear m
      rw [(h.here hz).k ear, (h.here hx).k their]
      cases tag with
      | one | two => exact Bool.noConfusion h.used
      | _ => rfl
    rw [same]; exact next

lemma lit [StepAPI] (h : (session d).Playing) : (session d).LitGates := by
  intro q use walk
  exact Gate.lit {
    toPresent := h.present walk use le_rfl
    played := by rintro rfl; exact h.act walk trivial le_rfl }

end Quiet

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
