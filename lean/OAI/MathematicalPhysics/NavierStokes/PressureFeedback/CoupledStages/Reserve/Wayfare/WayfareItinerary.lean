module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.LongAndShortItineraries
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Stages
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CadenceSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit
public import OAI.Analysis.AsymptoticField.DifferentiatedBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
public import OAI.Analysis.AsymptoticField.Length
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.Vector
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.MatrixJet


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve.Wayfare

open PressureFeedback PolarPhase Journey Pulse Analysis.AsymptoticField MovingDomain Set Cadence
open PressureFeedback.ReferenceMotion (Plate)
open Material (Farm)
open BufferedCylinder (Day Hall Appointment Signal)
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

open Ports
open PressureFeedback.ReferenceMotion (Days)
open HarmonicTransfer (FarApart)
open BufferedCylinder (Dates)
open Slot (last one_lt_last)

variable [Scale] [p : Params]

/-! ## Journeys -/

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [ReferenceMotion.Plate]

/-- Even at Ghost and Proto, our tight widths suffice. -/
abbrev tight := PortEnvironment.Launch.Ghost.dial

/-- For pricing slow responses before interpolating. -/
def span (t) := Ports.reach t / pr 326.5

def roomy : MovingDomain.Clock := ⟨Ports.hours, span, fun t => {w | ‖w‖ < span t}⟩

abbrev finish := last

def itinerary (i : ℕ) (cap : Set AsymptoticVector3) : Journey where
  U := LaunchDepth.Track.screen t1 i
  start := t1.start i
  finish := finish
  depth := d₁ i
  F := fun x t => (Plate.play i).F (t, x)
  dial := fun fast => if fast then tight.clock else roomy
  cap := cap

abbrev entry := ClockAgreement.shortE
abbrev sync := t1.gate entry
abbrev suffix := ReferenceMotion.common entry
abbrev full := itinerary nodeN lanes
abbrev brief := itinerary entry (ball 406.2)

/-- Stop at (roughly) the specified depth marker. -/
def stop (q : ℚ) := t1.gate (node Day.loom (p.B q))
abbrev gap := (cpowN (p.B 307))⁻¹

variable [Material.Farm]

/-- For pulse planning on the short journey. -/
def route : Route where
  Ω := W
  U := LaunchDepth.Track.screen t1 entry
  depth := d₁ entry
  launch := t1.start entry
  finish := finish
  axial := Wayfare.stop 306
  mixed := Wayfare.stop 318
  plane := Wayfare.stop 321
  gap := gap

def scene : Scene := ⟨route, E.frame, (Plate.play entry).F⟩

end

/-! ## Two clocks

Tight widths fit strictly inside the roomy ones. Even the roomy widths turn
out to be tiny relative to the through-motion time scale at that time.
-/

variable {s t : 𝓡} {i : ℕ}

-- Also need a tiny uniform width, not for pricing but
-- to witness thin-filing in pulse planning.
abbrev minimum := horizon / pr 326.5
lemma minimum_pos : 0 < minimum := div_pos horizon_pos (Real.exp_pos _)

lemma minimum_span (t) : minimum ≤ span t :=
  div_le_div_of_nonneg_right (horizon_le_reach t) (Real.exp_pos _).le

lemma room_step {w z : 𝓡} (hw : ‖w‖ ≤ span t) (hz : z ∈ MovingDomain.slit) :
    ‖t + z * w - t‖ ≤ span t := by
  rw [add_sub_cancel_left, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (MovingDomain.norm_le_of_slit hz)).trans hw

private lemma norm_gap : ‖gap‖ = (pr 307)⁻¹ := by rw [gap, norm_inv, norm_cpowN]

section
variable [FarApart]

private lemma gap_collar : ‖gap‖ < collar := norm_gap.trans_lt (by tfast)

private lemma extra (ht : t ∈ hours) (h : Slot.last ≤ t) :
    ‖t - Slot.last‖ ≤ (pr 327)⁻¹ := by
  refine (hours_right ht h).trans (horizon_lt_beat_depth.le.trans ?_)
  rw [Slot.norm_beat,
    norm_cpowN, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul]
  tfast

lemma span_small (ht : t ∈ hours) :
    span t ≤ (pr 326.5)⁻¹ := by
  unfold span; trop [reach_le_one ht]

private lemma span_reach (t) : span t < reach t := by
  unfold span; trop [reach_pos t]

lemma span_collar (ht : t ∈ hours) : span t < collar :=
  (span_small ht).trans_lt (by tfast)

private lemma span_eq (hs : ‖s - t‖ ≤ span t) : span s = span t := by
  unfold span; rw [reach_eq (hs.trans_lt (span_reach t))]

private lemma span_rate (t) : span t ≤ ReferenceMotion.rate t := by
  unfold span ReferenceMotion.rate
  trop [reach_pos t]

end

section
variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

lemma suffix_ord : suffix.OrdConnected :=
  hours_ord.inter (LaunchDepth.Track.ord_suffixBand t1 _)

wvariable ReferenceMotion.Days

lemma start_mem (hi : i ≤ t1.m) : t1.start i ∈ (LaunchDepth.Track.screen t1) i :=
  (Days.card hi).stage_subset (Days.card hi).launch_stage

variable [FarApart]

lemma screen_move (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hs : ‖s - t‖ ≤ span t) :
    s ∈ (LaunchDepth.Track.screen t1) i :=
  (Days.card hi).stable ht (hs.trans (span_rate t))

end

section
wvariable GridOK Cadence.Calendar BufferedCylinder.Dates FarApart

lemma tight_ok : tight.OK := PortEnvironment.Launch.Ghost.dial_ok

private lemma tight_span (t) : tight.span t ≤ span t / pr 327 := by
  refine (tight_ok.span_le t).trans ?_
  simp only [tight, PortEnvironment.Launch.dial, PortEnvironment.Launch.light, span]
  trop [reach_pos t]

lemma tight_small (t) : tight.span t < span t :=
  (tight_span t).trans_lt (by unfold span; trop [reach_pos t])

wvariable ReferenceMotion.Days

private lemma itinerary_band [ReferenceMotion.Plate] (hi : i ≤ t1.m) (cap k) :
    ((itinerary i cap).band k).OK := by
  cases k
  · exact {
      openRep := LaunchDepth.Track.open_screen t1 i
      bounded := ⟨1, fun _ ht => norm_hours ht.1⟩
      lower := ⟨minimum, minimum_pos, fun t _ => minimum_span t⟩
      upper := ⟨_, fun _ ht => span_small ht.1⟩
      small := fun _ h => h
      norm_le := fun _ h => le_of_lt h
      down := fun _ hw hv => (norm_le_norm_of_abs_le_abs hv).trans_lt hw
      mem := screen_move hi
      span_eq := fun _ => span_eq
      width_eq := fun _ h => congrArg (fun r => {w | ‖w‖ < r}) (span_eq h) }
  · exact tight_ok.screen t1 i

end

/-! ## Gate and depth facts -/

section
wvariable BufferedCylinder.Day BufferedCylinder.Hall BufferedCylinder.Dates

lemma gate_low (hi : i ≤ t1.m) : t1.gate i < 1 :=
  (Dates.gate_le hi).trans_lt (Dates.park_lt.trans (by norm_num))

private lemma gate_finish (hi : i ≤ t1.m) : t1.gate i < finish :=
  (gate_low hi).trans Slot.one_lt_last

wvariable ReferenceMotion.Days

private lemma finish_mem (hi : i ≤ t1.m) : finish ∈ (LaunchDepth.Track.screen t1) i :=
  (Days.card hi).common_subset
    ((Days.card hi).common_after last_mem_hours (gate_finish hi).le)

end

section
wvariable GridOK

private lemma start_gate (hi : i ≤ t1.m) : t1.start i ≤ t1.gate i :=
  (GridOK.timed₁.laws.start_lt hi).le

wvariable Depth₁

private lemma deepest (hi : i ≤ t1.m) (ht : t ≤ t1.start i) : R₁ i ≤ d₁ i t :=
  Depth₁.line.toGate le_rfl hi (PortEnvironment.toGate.mpr (.le (ht.trans (start_gate hi))))

private lemma early (hi : i ≤ t1.m) (hs : s ∈ uIcc (t1.start i) t) : d₁ i t ≤ d₁ i s := by
  rcases mem_uIcc.mp hs with h | h
  · exact Depth₁.anti i h.2
  · exact (Depth₁.line.ceiling hi t).trans (deepest hi h.2)

variable [FarApart]

lemma full_depth (t) : d₁ nodeN t ∈ Icc 1 (pr 420.5) :=
  ⟨Depth₁.line.one_le GridOK.n.lt.le t,
    (Depth₁.line.ceiling GridOK.n.lt.le t).trans (GridOK.n.hi.trans (by tfast))⟩

end

section
wvariable Depth₁

private lemma later [BufferedCylinder.Dates] (hi : i ≤ t1.m)
    (hs : s ∈ uIcc finish t) : d₁ i s ≤ d₁ i t := by
  rcases mem_uIcc.mp hs with h | h
  · refine (Depth₁.line.suffixBand hi le_rfl (PortEnvironment.suffixBand.mpr
      (.le ((gate_finish le_rfl).le.trans h.1)))).trans ?_
    rw [Depth₁.endR]
    exact Depth₁.line.one_le hi _
  · exact Depth₁.anti i h.1

end

/-! ### Synchronization gate -/

section
wvariable ClockAgreement.ShortGates

lemma n_le : nodeN ≤ entry := ClockAgreement.ShortGates.n_e.le

wvariable BufferedCylinder.Hall

lemma entry_le : entry ≤ t1.m := ClockAgreement.ShortGates.nearE.lt.le

section
wvariable ReferenceMotion.Days

lemma suffix_screen (hi : i ≤ entry) : suffix ⊆ (LaunchDepth.Track.screen t1) i := fun _ ht =>
  (Days.card (hi.trans entry_le)).common_subset
    (Days.nest hi entry_le ht)

lemma reaches_suffix (ht : t ∈ hours) (h : Wayfare.sync ≤ t) : t ∈ suffix :=
  (Days.card entry_le).common_after ht h

lemma sync_mem : Wayfare.sync ∈ suffix := (Days.card entry_le).common_gate

lemma suffix_stable [FarApart] (ht : t ∈ suffix) (hs : ‖s - t‖ ≤ span t) : s ∈ suffix :=
  (Days.card entry_le).common_stable ht (hs.trans (span_rate t))

end

section
wvariable GridOK

lemma start_sync (hi : i ≤ entry) : t1.start i ≤ Wayfare.sync :=
  (start_gate (hi.trans entry_le)).trans
    (LaunchDepth.Track.Laws.gate_le GridOK.timed₁.laws hi entry_le)

end

wvariable Depth₁

lemma sync_deep (hi : i ≤ entry) (ht : t ≤ Wayfare.sync) : pr 403 ≤ d₁ i t :=
  ClockAgreement.ShortGates.nearE.lo.trans
    (Depth₁.line.toGate hi entry_le (PortEnvironment.toGate.mpr (.le ht)))

lemma depth_eq : EqOn (d₁ nodeN) (d₁ entry) suffix :=
  fun _ ht => Depth₁.line.same n_le entry_le ht.2

private lemma brief_depth [FarApart] (t) : d₁ entry t ∈ Icc 1 (pr 403.5) :=
  ⟨Depth₁.line.one_le entry_le t, (Depth₁.line.ceiling entry_le t).trans
    (ClockAgreement.ShortGates.nearE.hi.trans (by tfast))⟩

end

/-! ### Sweep gates

Precision is not needed: pick stops in a band around each requested marker.
-/

section
wvariable FarApart GridOK

private lemma stop_before_park (hi : i < t1.m) :
    t1.gate i + gap < Day.park :=
  ((PortEnvironment.gate_before GridOK.timed₁ hi le_rfl).left (.ball
    (by rw [add_sub_cancel_left]; exact gap_collar.trans PortEnvironment.snow))).1

lemma axial_park : Wayfare.stop 306 + gap < Day.park :=
  stop_before_park GridOK.d.lt

wvariable BufferedCylinder.Dates Depth₁ ClockAgreement.ShortGates Routes PrimeDay Material.Farm

private lemma stop_ok (q : ℚ) (hq : 0 < p.B q)
    (hs : p.B q + p.S 270 < p.B 403)
    (lo : pr (q - 0.05) ≤ pr q) (hi : Real.exp (p.B q + p.S 270) ≤ pr (q + 0.05)) :
    route.Gate (Wayfare.stop q) q := by
  have n := nearNode (p.B q) hq (hs.trans (by tfast))
  have e := Near.lt_marker ClockAgreement.ShortGates.nearE n hs
  have d {t} (ht : ‖t - Wayfare.stop q‖ < collar) :=
    Depth₁.line.gate Routes.routes₁ e.le n.lt.le ht
  have plus := d (show ‖stop q + gap - stop q‖ < collar by simpa using gap_collar)
  have minus := d (show ‖stop q - gap - stop q‖ < collar by simpa using gap_collar)
  refine ⟨?_, (stop_before_park n.lt).trans (gate_finish le_rfl),
    lo.trans (n.lo.trans plus.ge), minus.le.trans (n.hi.trans hi)⟩
  exact (start_sync le_rfl).trans_lt
    (((PortEnvironment.gate_before GridOK.timed₁ e n.lt.le).right (.ball (by
      change ‖stop q - (stop q - gap)‖ < _
      simpa using gap_collar.trans PortEnvironment.snow))).1)

wvariable ReferenceMotion.Days YardLaws

private lemma route_ok : route.Good where
  room _ hx _ hv := YardLaws.add hx (le_trans (le_of_lt hv) (by tfast))
  time := ⟨minimum, minimum_pos, fun t ht h hh =>
    screen_move entry_le ht (by rw [add_sub_cancel_left]; exact hh.le.trans (minimum_span t))⟩
  ord := LaunchDepth.Track.ord_screen t1 _
  small _ ht := norm_hours ht.1
  launch := start_mem entry_le
  finish := finish_mem entry_le
  extra _ ht := extra ht.1
  gap_pos := inv_pos.mpr (cpowN_pos _)
  gap := norm_gap
  depth t _ := brief_depth t
  flat _ _ _ _ h := Depth₁.line.nearby entry_le (h.trans (by tfast))
  nearer := (Depth₁.anti _).antitoneOn _
  collar _ _ h := le_antisymm
    ((Depth₁.line.ceiling entry_le _).trans (deepest entry_le le_rfl))
    ((Depth₁.line.ceiling entry_le _).trans (deepest entry_le h))
  axial := by refine stop_ok 306 ?_ ?_ ?_ ?_ <;> tfast
  mixed := by refine stop_ok 318 ?_ ?_ ?_ ?_ <;> tfast
  plane := by refine stop_ok 321 ?_ ?_ ?_ ?_ <;> tfast

end

/-! ## Spatial directions for the short journey -/

abbrev broad := ball 404.5

section
wvariable FarApart Depth₁ ClockAgreement.ShortGates

private lemma brief_box (t) : broad ⊆ Geo.box (d₁ entry t) (pr 402)⁻¹ := by
  intro v hv
  refine ⟨le_trans (le_of_lt hv) (by tfast),
    (norm_le_pi_norm _ _).trans (le_trans (le_of_lt hv) ?_)⟩
  trop [(brief_depth t).1, (brief_depth t).2]

end

section
variable [Material.Farm]

wvariable YardLaws

/-- Turn a spatial jet bound into a Loan. Dilate each direction *within*
this ball to permit arc interpolation. -/
lemma invoice {Y Y₀} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y]
    {f : AsymptoticVector3 → Y} {A : ℝ} (ha : 0 ≤ A) (hr : RegularOn f W)
    (hj : ∀ x ∈ Journey.W, JetBound broad f x A) :
      MovingDomain.LineExtensionBound (land broad) f A := by
  refine LineExtensionBound.mk' ha hr.ni fun x v ray => ?_
  have hv : v ∈ broad := ray.dir.elim id fun e => by
    rw [e]; exact lt_of_eq_of_lt (norm_zero) (inv_pos.mpr (Real.exp_pos _))
  obtain ⟨c, hc, hv⟩ := MovingDomain.exists_dilator hv
  exact MovingDomain.fare_of_cjet hr (YardLaws.isClopen 8).2 ray.stays
    (fun t ht => hj _ (ray.stays _ ht)) hc (lt_of_eq_of_lt (norm_smul _ _) hv)

variable [FarApart]

lemma zone : Journey.W ⊆ Polar.zone := by
  intro x hx
  have h := YardLaws.bands.axis x (yard8_band hx)
  rw [O2.norm_spin] at h
  exact ⟨le_trans (by tfast) h,
    (norm_hor_le x).trans ((YardLaws.size8 hx).trans (by tfast))⟩

private lemma axis_price {a} (h : Priced a) :
    MovingDomain.LineExtensionBound (land broad) a (pr 291) :=
  invoice (Real.exp_pos _).le (h.reg.mono zone)
    fun _ hx => (h.jet _ (zone hx)).mono_set fun _ hv =>
      mem_closedBall_zero_iff.mpr (le_trans (le_of_lt hv) (by tfast))

private lemma basis_price [Kit] : MovingDomain.LineExtensionBound (land broad) E.frame (pr 291) := by
  refine (((LineExtensionBound.const (land broad) Polar.Z).prod
    (axis_price Kit.axes.R_price).neg).prod
    (axis_price Kit.axes.D_price)).mono ?_
  rw [norm_asymptoticUnitVec]; trop []

end

omit p in
lemma split_ray {r : Route} {D δ P} {q w v}
    (a : MovingDomain.Ray (r.sheet D δ P) q (w, v)) (h : 0 < δ) :
    (‖w‖ < δ ∧ v = 0) ∨ (w = 0 ∧ v ∈ P) := by
  rcases a.dir with hj | e
  · exact Or.imp And.symm id hj
  rcases Prod.mk.inj e with ⟨rfl, rfl⟩
  exact Or.inl ⟨norm_zero.trans_lt h, rfl⟩

/-! ## Through-motion along an itinerary

Basic prices; also match the dot of our journey's frame with the through
time derivative, both for vorticity and to price using the strain.
-/

variable {x : AsymptoticVector3}

section
wvariable ReferenceMotion.Plate

omit p in
lemma project (i) (z) :
    Stroke.projector ((Plate.play i).string z) =
      1 - Matrix.vecMulVec ((Plate.play i).axis z)
        ((Plate.play i).axis z) := by
  rw [Stroke.projector, ← sq_clen]
  unfold ReferenceMotion.Playhead.axis ReferenceMotion.Playhead.D
  rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, ← inv_pow, sq]

wvariable BufferedCylinder.Day BufferedCylinder.Hall

/-- Circle written in terms of length and normalized axis. -/
private lemma circle (i cap) :
    (fun (q : 𝓡 × AsymptoticVector3) => (itinerary i cap).circle q.2 q.1) =
      fun q => (Plate.play i).D q •
        (1 - Matrix.vecMulVec ((Plate.play i).axis q)
          ((Plate.play i).axis q)) :=
  funext fun q => congrArg ((Plate.play i).D q • ·) (project i q)

end

wvariable BufferedCylinder.Day BufferedCylinder.Hall Material.Farm
abbrev road (i : ℕ) := LaunchDepth.Track.screen t1 i ×ˢ Journey.W

section
wvariable Plate.Charges

private lemma hero (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) :
    Geo.Hero (Plate.y i) W t (d₁ i t) ReferenceMotion.price
      (ReferenceMotion.rate t) ReferenceMotion.width :=
  (Plate.Charges.slice hi (by norm_num) t ht).1

lemma length (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W) :
    (Plate.play i).Length (d₁ i t) (t, x) :=
  Plate.Charges.length hi (by norm_num) t ht x hx

end

section
wvariable Plate.OnScreen YardLaws

private lemma circle_reg (hi : i ≤ t1.m) (cap) :
    RegularOn (fun q => (itinerary i cap).circle q.2 q.1) (Wayfare.road i) := by
  rw [circle]
  have a := (Plate.band_reg hi).2
  exact ((Plate.band_reg hi).1.smul
    ((RegularOn.const _).sub (a.vecMulVec a))).mono (prod_mono_right yard8_band)

lemma circle_ni (hi : i ≤ t1.m) (cap) (hx : x ∈ Journey.W) :
    NearlyInternalOn ((itinerary i cap).circle x) (LaunchDepth.Track.screen t1 i) := by
  have c := (Wayfare.circle_reg hi cap).ni.comp (NearlyInternalOn.id.prod (.const x))
    (fun t (ht : t ∈ (LaunchDepth.Track.screen t1) i) => ⟨ht, hx⟩)
  exact c

end

private lemma road_open [YardLaws] (i) : IsOpen (Wayfare.road i) :=
  (LaunchDepth.Track.open_screen t1 i).isOpen.prod (YardLaws.isClopen _).2

section
wvariable Plate.OnScreen

private lemma y_reg (hi : i ≤ t1.m) : RegularOn (Plate.y i) (Wayfare.road i) :=
  (Plate.OnScreen.steps hi).reg.mono (prod_mono_right yard8_band)

private lemma F_det (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W) :
    ((Plate.play i).F (t, x)).det = 1 :=
  ((Plate.OnScreen.steps hi).snap t ht).det x (yard8_band hx)

wvariable YardLaws

private lemma F_reg (hi : i ≤ t1.m) : RegularOn (Plate.play i).F (Wayfare.road i) :=
  (Wayfare.y_reg hi).frame (road_open _)

private lemma dot_eq (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W) :
    MovingDomain.dot (Plate.play i).F (t, x) =
      MovingDomain.frame (MovingDomain.dot (Plate.y i)) (t, x) :=
  MovingDomain.dot_frame ((Wayfare.y_reg hi).regAt ((road_open i).mem_nhds ⟨ht, hx⟩))

private lemma column_dot (hi : i ≤ t1.m)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W) :
    dirDerivWithin univ 1 (fun s => (Plate.play i).F (s, x)) t =
      MovingDomain.dot (Plate.play i).F (t, x) :=
  ((F_reg hi).regAt ((road_open i).mem_nhds ⟨ht, hx⟩)).dirDerivWithin_left 1

private lemma itinerary_dot (hi : i ≤ t1.m)
    (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W) (cap) :
    (itinerary i cap).dotF x t = MovingDomain.dot (Plate.play i).F (t, x) :=
  Eq.trans (cds_of_mem_nhds ((LaunchDepth.Track.open_screen t1 _).isOpen.mem_nhds ht) [1])
    (column_dot hi ht hx)

private lemma block (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W)
    (cap d) :
    Geo.bar d ((itinerary i cap).dotF x t) =
      Geo.strain (Plate.y i)
        (t, x) * Geo.fb (Plate.y i) d (t, x) := by
  rw [Geo.strain_fb ((F_det hi ht hx).trans_ne one_ne_zero)]
  unfold Geo.fb; congr 1
  rw [← dot_eq hi ht hx, itinerary_dot hi ht hx]

wvariable GridOK Plate.SpinLaw

lemma wedge (hx : x ∈ Journey.W) :
    ClockAgreement.HasSpin full.U (spin x • Polar.D x) (full.F x) (full.dotF x) where
  eq t ht v := by
    rw [itinerary_dot GridOK.n.lt.le ht hx lanes]
    exact Plate.SpinLaw.skew GridOK.n.lt.le (t, x) ⟨ht, yard8_band hx⟩ v

end

/-! ## Buying arcs along an itinerary

Permit: a dilate of the direction still lies in the through cone;
depth and through-rate constant along the slit. The dilation also
sets the cost for moving from the slit center.
-/

abbrev Roadpoint := 𝓡 × AsymptoticVector3
abbrev costDepth (i : ℕ) (q : Roadpoint) := d₁ i q.1
abbrev cone (i : ℕ) (q : Roadpoint) := ReferenceMotion.cone q.1 (costDepth i q)

structure Permit (i) (q v : Roadpoint) (c : 𝓡) : Prop where
  hi : i ≤ t1.m
  large : 1 < ‖c‖
  atRoad : q ∈ road i
  inCone : c • v ∈ cone i q

-- Shared along the slit
namespace Permit
variable {q v : Roadpoint} {c z : 𝓡} (b : Permit i q v c)
include b

private lemma time (hz : z ∈ MovingDomain.slit) :
    ‖(q + z • v).1 - q.1‖ ≤ ReferenceMotion.rate q.1 := by
  rw [Prod.fst_add, add_sub_cancel_left, Prod.smul_fst]
  exact le_trans (show ‖z • v.1‖ ≤ ‖c • v.1‖ by
    rw [norm_smul, norm_smul]
    gcongr; exact (MovingDomain.norm_le_of_slit hz).trans b.large.le) b.inCone.1

wvariable Depth₁
private lemma one : 1 ≤ costDepth i q := Depth₁.line.one_le b.hi _

variable [FarApart]

private lemma depth_eq (hz : z ∈ MovingDomain.slit) : costDepth i (q + z • v) = costDepth i q :=
  Depth₁.line.nearby b.hi ((b.time hz).trans_lt (by
    unfold ReferenceMotion.rate
    trop [reach_le_one b.atRoad.1.1]))

private lemma cone_eq (hz : z ∈ MovingDomain.slit) : cone i (q + z • v) = cone i q := by
  have e := reach_eq ((b.time hz).trans_lt (by unfold ReferenceMotion.rate; trop [reach_pos q.1]))
  unfold cone ReferenceMotion.cone ReferenceMotion.rate
  rw [b.depth_eq hz, e]

wvariable ReferenceMotion.Days YardLaws

omit [Depth₁] in
private lemma stays (z) (hz : z ∈ MovingDomain.slit) : q + z • v ∈ road i := by
  refine ⟨(Days.card b.hi).stable b.atRoad.1
    (b.time hz), YardLaws.stable b.atRoad.2 ?_⟩
  rw [Prod.snd_add, add_sub_cancel_left, Prod.smul_snd]
  have h : ‖c • v.2‖ ≤ ReferenceMotion.width := b.inCone.2.1
  trop [MovingDomain.norm_le_of_slit hz, b.large, h]

wvariable Plate.Charges

private lemma fb {z} (hz : z ∈ MovingDomain.slit) :
    JetBound (cone i q) (Geo.fb (Plate.y i) (costDepth i q))
      (q + z • v) ReferenceMotion.price := by
  rw [← b.cone_eq hz, ← b.depth_eq hz]
  exact (hero b.hi (b.stays z hz).1).frame _ (b.stays z hz).2

wvariable Plate.OnScreen

private lemma circleFare (cap) :
    Fare (fun z => (itinerary i cap).circle (q + z • v).2 (q + z • v).1)
      (pr 300 / costDepth i q) := by
  refine MovingDomain.fare_of_cjet (circle_reg b.hi cap) (road_open _) b.stays ?_ b.large b.inCone
  intro z hz
  have h := length b.hi (b.stays z hz).1 (b.stays z hz).2
  have a := h.axis.1
  rw [circle, ← b.cone_eq hz]
  refine (h.length.1.smul ((JetBound.const 1).sub (a.vecMulVec a))).mono ?_
  rw [norm_one]
  change _ / costDepth i (q + z • v) * _ ≤ _
  rw [b.depth_eq hz]
  trop [b.one]

private lemma barFare :
    Fare (fun z => Geo.fb (Plate.y i)
      (costDepth i q) (q + z • v)) ReferenceMotion.price :=
  MovingDomain.fare_of_cjet (Geo.reg_fb (y_reg b.hi) (road_open _) _) (road_open _) b.stays
    (fun _ => b.fb) b.large b.inCone

private lemma barMove :
    Fare (fun z => Geo.bar (costDepth i q)
      ((Plate.play i).F (q + z • v) - (Plate.play i).F q))
        (ReferenceMotion.price / ‖c‖) :=
  (MovingDomain.fare_slide (Geo.reg_fb (y_reg b.hi) (road_open _) _) (road_open _) b.stays
    (fun _ => b.fb) b.large b.inCone).congr fun _ _ => sub_mul ..

private lemma gradFare :
    Fare (fun z => Geo.strain (Plate.y i) (q + z • v)) ReferenceMotion.price := by
  refine MovingDomain.fare_of_cjet (Geo.reg_strain (y_reg b.hi) (road_open _) (fun _ h =>
    (F_det b.hi h.1 h.2).trans_ne one_ne_zero)) (road_open _) b.stays ?_ b.large b.inCone
  intro z hz
  rw [← b.cone_eq hz]
  exact (hero b.hi (b.stays z hz).1).grad _ (b.stays z hz).2

end Permit

/-! ### Paying for journey slits

Choose bigger boost on pure spatial slits. Here we can really cash in
the spatial margin to the through-motion estimates.
-/

private def boost (w : 𝓡) : 𝓡 :=
  if w = 0 then unitAt 401 else unitAt 326.4

wvariable FarApart Depth₁

private lemma spatial {v : AsymptoticVector3}
    (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W)
    (hv : v ∈ Geo.box (d₁ i t) (pr 402)⁻¹) :
    Permit i (t, x) (0, v) (boost 0) where
  hi := hi
  large := by rw [boost, ite_eq_left rfl]; trop []
  atRoad := ⟨ht, hx⟩
  inCone := by
    constructor
    · simp [ReferenceMotion.rate]; trop [reach_pos t]
    · exact Geo.box_mono (zero_lt_one.trans_le (Depth₁.line.one_le hi t))
        (by rw [boost, ite_eq_left rfl]; trop []) (Geo.smul_box _ hv)

private lemma temporal {c w}
    (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W)
    (large : 1 < ‖c‖)
    (scale : ‖c * w‖ ≤ ReferenceMotion.rate t) :
    Permit i (t, x) (w, 0) c := by
  refine ⟨hi, large, ⟨ht, hx⟩, scale, ?_⟩
  simpa using Geo.zero_box (zero_lt_one.trans_le (Depth₁.line.one_le hi t))
    (show 0 ≤ ReferenceMotion.width by tfast)

private lemma temporal_span {w}
    (hi : i ≤ t1.m) (ht : t ∈ (LaunchDepth.Track.screen t1) i) (hx : x ∈ Journey.W)
    (hw : ‖w‖ ≤ span t) :
    Permit i (t, x) (w, 0) (boost w) := by
  refine temporal hi ht hx ?_ ?_
  · unfold boost; split_ifs <;> trop []
  · unfold ReferenceMotion.rate boost
    unfold span at hw
    split_ifs with h
    · rw [h, mul_zero, norm_zero]; trop [reach_pos t]
    · trop [reach_pos t, hw]

wvariable YardLaws Plate.Charges Plate.OnScreen

section
wvariable ReferenceMotion.Days

private lemma base (cap) (l : Journey.Line)
    (b : Permit i (l.t, l.x) (l.w, l.v) (boost l.w)) :
    (itinerary i cap).Base l (d₁ i l.t) where
  F := b.barFare.mono (by tfast)
  dot := ((b.gradFare.matMul b.barFare).mono (by tfast)).congr
    (fun z hz => block b.hi (b.stays z hz).1 (b.stays z hz).2 cap _)
  move := b.barMove.mono (by unfold Line.discount boost; split_ifs <;> trop [])
  circle := b.circleFare cap

wvariable GridOK Cadence.Calendar BufferedCylinder.Dates

private lemma itinerary_ok (hi : i ≤ t1.m) {cap}
    (hs : ∀ t, cap ⊆ Geo.box (d₁ i t) (pr 402)⁻¹) :
    (itinerary i cap).OK where
  start := start_mem hi
  finish := finish_mem hi
  ord := LaunchDepth.Track.ord_screen t1 _
  small _ ht := norm_hours ht.1
  high _ _ := Depth₁.line.one_le hi _
  early _ := early hi
  late _ := later hi
  band := itinerary_band hi cap
  span _ ht := span_small ht.1
  tight t _ := tight_span t
  base := by
    rintro ⟨x, t, v, w⟩ ⟨hx, ht, h⟩
    apply base
    change (w = 0 ∧ v ∈ cap) ∨ v = 0 ∧ ‖w‖ < span t at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact spatial hi ht hx (hs t h)
    · exact temporal_span hi ht hx h.le
  F := (F_reg hi).comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ h => ⟨h.2, h.1⟩)
  det _ hx _ ht := F_det hi ht hx

lemma full_ok : full.OK := by
  refine itinerary_ok GridOK.n.lt.le ?_
  rintro t v ⟨hv, hz⟩
  refine ⟨le_trans (le_of_lt hv) (by tfast), le_trans hz.le ?_⟩
  trop [(full_depth t).1, (full_depth t).2]

wvariable ClockAgreement.ShortGates

lemma brief_ok : brief.OK :=
  itinerary_ok entry_le (cap := ball 406.2)
    fun t _ hv => brief_box t (lt_trans hv (show (pr 406.2)⁻¹ < (pr 404.5)⁻¹ by tfast))

end

/-! ## Pulse planning: scene fees -/

wvariable ClockAgreement.ShortGates

private lemma scene_sizes [Kit] (hx : x ∈ Journey.W) (ht : t ∈ brief.U) :
    scene.Sizes x t := by
  have one := (brief_depth t).1
  have hp := zero_lt_one.trans_le one
  have A := hero entry_le ht
  have bar := (A.frame x hx).norm
  have R := Kit.axes.R_price.jet x (zone hx)
  constructor
  · -- Z vertical, costs depth²
    have hZ : Polar.Z ∈ Geo.box (d₁ entry t) ((d₁ entry t) ^ 3) :=
      ⟨by rw [norm_asymptoticUnitVec]; trop [one],
        (norm_le_pi_norm _ _).trans (by rw [norm_asymptoticUnitVec]; trop [one])⟩
    exact (Geo.bar_mulVec_box hp bar hZ).trans (by
      change _ ≤ cost 307 * d₁ entry t ^ 2; trop [one])
  · have hR : -Polar.R x ∈ Geo.box (d₁ entry t) (pr 291) := by
      refine ⟨(norm_neg _).trans_le R.norm, ?_⟩
      simp [Polar.R, Polar.dr]
      trop [one]
    exact (Geo.bar_mulVec_box hp bar hR).trans (by
      change _ ≤ cost 307 / d₁ entry t; trop [one])
  · exact (length entry_le ht hx).string.1.norm.trans (by
      change _ ≤ cost 307 / d₁ entry t; trop [one])
  · have e : dirDerivWithin univ 1 (scene.path x) t =
      MovingDomain.frame (MovingDomain.dot (Plate.y entry)) (t, x) :=
      (column_dot entry_le ht hx).trans (dot_eq entry_le ht hx)
    rw [Scene.grad, e]
    exact (A.grad x hx).norm.trans (by tfast)

wvariable ReferenceMotion.Days

private lemma Permit.FFare {q v : Roadpoint} {c : 𝓡} (b : Permit entry q v c) :
    Fare (fun z => scene.F (q + z • v)) (pr 404) := by
  refine ((b.barFare.matMul (LineExtensionBound.const _
    (Geo.scale (costDepth entry q))⁻¹)).mono ?_).congr
    (fun _ _ => (Geo.bar_unscale _ _).symm)
  have hi : costDepth entry q ≤ pr 403.5 := (brief_depth q.1).2
  trop [b.one, hi, Geo.inv_sq_le (Geo.det_scale _) (Geo.norm_scale_le b.one)]

/-- File the short journey on a slab with width uniformly small compared
to the through-motion temporal rate. -/
lemma tower {D δ P}
    (hD : D ⊆ brief.U) (hs : P ⊆ broad) (hpos : 0 < δ)
    (hδ : ∀ t ∈ D, δ ≤ ReferenceMotion.rate t / pr 307.1) :
    MovingDomain.HasLineExtensionBound (route.sheet D δ P) scene.F := by
  refine ⟨pr 404, LineExtensionBound.mk' (Real.exp_pos _).le
    ((F_reg entry_le).ni.mono (prod_mono_left hD)) ?_⟩
  rintro ⟨t, x⟩ ⟨w, v⟩ r
  have ht := hD r.mem.1
  rcases split_ray r hpos with ⟨hw, rfl⟩ | ⟨rfl, hv⟩
  · refine (temporal (c := unitAt 307) entry_le ht r.mem.2 (by trop []) ?_).FFare
    have : 0 < ReferenceMotion.rate t := div_pos (reach_pos t) (Real.exp_pos _)
    trop [this, hδ t r.mem.1, hw, hpos]
  · exact (spatial entry_le ht r.mem.2 (brief_box t (hs hv))).FFare

wvariable GridOK BufferedCylinder.Dates

lemma scene_good [Routes] [PrimeDay] [Kit] : scene.Good where
  run := route_ok
  basis := basis_price.mono (by tfast)
  orientation x hx := (Kit.axes.frameE x (zone hx)).1
  filed := ⟨minimum, minimum_pos, tower Subset.rfl Subset.rfl minimum_pos fun t _ =>
    (minimum_span t).trans (by unfold span ReferenceMotion.rate; trop [reach_pos t])⟩
  det _ hx _ ht := F_det entry_le ht hx
  sizes _ hx _ ht := scene_sizes hx ht

end PressureFeedback.CoupledStages.Reserve.Wayfare

end

end OAI.MathematicalPhysics.NavierStokes
