module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Express
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CleatExposure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Rates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.WeatherProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Piece
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.IncidentVelocity

/-!
# Earnings

Paper III RX. Establish **Itinerary** (timeline through the second winding)
and **Customs** (exposure accounting).

Here we do step 1 of:
1. Pass earnings (computed from motion on short pieces only).
   The crop for light earnings works right through the neck.
   The earlier coupons even allow substitution from same-band
   purchases.
2. (in Voyage) Joining with the late motion (after the solver): deployment
   charge splits at V. This gives previous earnings; from V's
   own charge recover the next earnings and the **late** charge.
   Thus the bill at reactivation means redemption.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Verification of the second itinerary

Paper III RX.e. We must overlap the two winding solvers:

* the second track, through parking and the neck;
* the first track's **initial** path, from its deployment.

The neck band, wider than a winding collar, has two functions.
We can fit the first deployment rising edge (and so account
for that shutter's full charge on the first track itself).
And on the overlap we can identify the ambient using the
same pin on both sides: we're through every second-track gate
but still before the first-track gates.
-/

namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain SupplementaryPaths Set Cadence Ports Repinning
open PressureFeedback
open BufferedCylinder (Day Hall Dates Signal SignalOK Appointment AppointmentOK)
open scoped FastCol

section

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable {i : ℕ} {t : 𝓡}

/-! ### Order and coverage -/

private theorem open_first (i : ℕ) : OpenRep (fore i) :=
  (LaunchDepth.Track.open_screen t2 i).inter (openRep_thicken_Iic (Real.exp_pos _) _)

variable [GridOK]

private theorem route [Calendar] [Routes] : passage.OK encoreW 1 :=
  ⟨GridOK.timed₂, le_rfl, Routes.routes₂, Calendar.two⟩

variable [HarmonicTransfer.FarApart]

private theorem gap : PortEnvironment.Before (t2.gate t2.m) (t1.start 0) := by
  rw [GridOK.finish₂, GridOK.timed₁.laws.start_zero]
  refine ⟨Sloop.neck_lt_launch, ?_⟩
  rw [Sloop.neck_gap]
  tfast

private theorem disjoint_early (h : t ∈ rear) : t ∉ (LaunchDepth.Track.early t2) :=
  fun b => PortEnvironment.Before.iff.mp gap
    (((PortEnvironment.path.mp h.2).trans
      (PortEnvironment.toGate.mp b)).weaken PortEnvironment.snow.le)

omit [HarmonicTransfer.FarApart] in
private theorem not_half (h : t ∉ Sloop.half) : t ∈ (LaunchDepth.Track.path t1) 0 :=
  PortEnvironment.path.mpr (.le <| GridOK.timed₁.laws.start_zero.trans_le <|
    not_lt.mp fun k => h <| subset_thicken (Real.exp_pos _) k.le)

private theorem early [BufferedCylinder.Dates] (h : t ∈ Sloop.half) : t < TwoRegionControl.tBack :=
  (Sloop.half_early h).trans TwoRegionControl.watch.reset_back

open PortEnvironment.Era in
private theorem full_back [BufferedCylinder.Dates] : hours ∩ full ⊆ rear := by
  rintro t ⟨ht, hf⟩
  exact ⟨ht, not_half fun e => (rise_full hf).not_ge ((Sloop.half_early e).le.trans before_rise)⟩

variable [Routes]

private theorem rear_suffix : rear ⊆ (LaunchDepth.Track.suffixBand t2) t2.m :=
  fun t h => (Routes.routes₂.split t2.m t).resolve_left (disjoint_early h)

omit [GridOK] [HarmonicTransfer.FarApart] in
private theorem pair_early (hi : i < t2.m) :
    (LaunchDepth.Track.pairBand t2) i ⊆ (LaunchDepth.Track.early t2) := by
  rw [Routes.routes₂.pair hi]
  exact fun _ h => Routes.routes₂.to_mono hi le_rfl h.2

variable [Calendar]

private theorem rear_sub (hi : i ≤ t2.m) : rear ⊆ (LaunchDepth.Track.screen t2) i :=
  fun _ h => ⟨h.1, route.enter hi le_rfl (rear_suffix h)⟩

private theorem cover (hi : i ≤ t2.m) : (LaunchDepth.Track.screen t2) i = fore i ∪ rear := by
  refine Set.Subset.antisymm ?_ (union_subset inter_subset_left (rear_sub hi))
  intro t ht
  by_cases e : t ∈ Sloop.half
  · exact Or.inl ⟨ht, e⟩
  exact Or.inr ⟨ht.1, not_half e⟩

section
open Sloop
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Launch (K)
variable [BufferedCylinder.Dates]

omit [Routes] in
private theorem pin (hi : i ≤ t2.m) (a : t ∈ half) (b : t ∈ (LaunchDepth.Track.path t2) i) :
    t ∈ PortEnvironment.Launch.K.dial.pin := by
  rw [PortEnvironment.Launch.K.dial_pin]
  exact ⟨le_trans (by norm_num) (Calendar.two.margin hi b).le,
    ((Sloop.half_early a).trans K.pin_time.1).le⟩

variable [WindingPlacement.Interlude] [Almanac]

omit [Routes] in
private theorem piece_eq (hi : i ≤ t2.m) :
    piece i = passage.piece i ∩ half := by
  rcases hi.eq_or_lt with rfl | k
  · rw [Almanac.bridge, show passage.piece t2.m =
      (LaunchDepth.Track.screen t2) t2.m from passage.station]
    exact Set.Subset.antisymm
      (fun _ ⟨a, b⟩ => ⟨⟨PortEnvironment.Launch.K.dial_ok.pin_hours (pin hi a b), b⟩, a⟩)
      (fun _ h => ⟨h.2, h.1.2⟩)
  rw [show passage.piece i = piece i from (Roll.leg k).trans (piece_pair k).symm]
  exact (inter_eq_self_of_subset_left ((Almanac.path hi).trans inter_subset_left)).symm

/-! ### Weather -/

variable [Base] [Return.Baseline] [Weather] [Repinning.Pattern]

private theorem spans {x} (h : Pin PortEnvironment.Launch.K.dial x) : Spans x := by
  have f : Forecast t2 t2.m x :=
    Weather.two.forecast le_rfl (Weather.two.earlyPlay h le_rfl fun _ a =>
      pin (Nat.zero_le _) (Almanac.before a.2) a.1)
  refine
    { wake := f
      back hi _ a := f.suffix_eq hi (Routes.routes₂.suffix_anti hi le_rfl (rear_suffix a))
      row := ?_ }
  intro i hi t a
  obtain ⟨b₁, b₂⟩ := Almanac.path hi a
  dsimp only
  by_cases b : t ∈ (LaunchDepth.Track.early t2)
  · rw [Almanac.cmd_short i b]
    exact f.prog hi ⟨b₂, b⟩
  rcases hi.eq_or_lt with rfl | k
  · rw [piece_last, Routes.routes₂.short hi] at a
    rcases a with a | a
    · exact (b a.2).elim
    rw [Almanac.cmd_neck a]
    have n := Weather.held h ⟨pin hi b₁ b₂,
      (Sloop.half_early b₁).trans (by norm_num)⟩
    exact (f.suffix_eq hi ((Routes.routes₂.split ..).resolve_left b)).trans
      (n.trans (Pattern.dock a))
  rw [piece_pair k] at a
  exact (b (pair_early k a)).elim

end

/-! ### Pricing the shutter handoff -/

variable [BufferedCylinder.Signal] [BufferedCylinder.SignalOK]
  [BufferedCylinder.Appointment] [BufferedCylinder.AppointmentOK]

private theorem active (hi : i ≤ t2.m) (ht : t ∈ hours) (a : ramp i t ≠ 0) :
    t ∈ fore i := by
  constructor
  · by_cases b : light₁ 0 t = 0
    · exact ⟨ht, lighting₂.path GridOK.timed₂.laws hi fun h =>
        a (sub_eq_zero.mpr (h.trans b.symm))⟩
    exact rear_sub hi ⟨ht, lighting₁.path GridOK.timed₁.laws (Nat.zero_le _) b⟩
  -- Past the cut, both lights are fully on.
  have g : t2.gate i ≤ t1.launch := by
    rw [← GridOK.timed₁.laws.start_zero]
    rcases hi.eq_or_lt with rfl | k
    · exact gap.1.le
    exact ((GridOK.timed₂.laws.gate_lt k le_rfl).trans gap.1).le
  have k : t < t1.launch + onset := by
    refine not_le.mp fun h => a (sub_eq_zero.mpr ?_)
    have l : lag ≤ onset := (le_add_of_nonneg_right lag_pos.le).trans double_lag.le
    exact (lighting₂.full GridOK.timed₂ hi ((add_le_add g l).trans h)).trans
      (lighting₁.deploy_by h).symm
  exact ⟨t - onset, (sub_lt_iff_lt_add.mpr k).le, by rw [sub_sub_cancel]; tfast⟩

private theorem windows {d : Dial} (hd : d.OK) : Windows d where
  ok {i} _ :=
    (hd.screen t2 i).restrict (open_first i) inter_subset_left fun h k =>
      ⟨(hd.screen t2 i).mem h.1 k,
        mem_thicken_of_close h.2 ((hd.same_collar h.1.1 k).trans_le Sloop.wind_le)⟩
  pair := hd.pairBand Calendar.two
  half hi := ((lighting₂.mild _).sub (lighting₁.mild _)).shutter hd
    (fun _ => active hi) (fun _ h => Calendar.two.margin hi h.1.2)
  leg := lighting₂.strip_shutter hd GridOK.timed₂ Calendar.two

variable [BufferedCylinder.Dates] [WindingPlacement.Interlude] [Sloop.Almanac]
variable [Base] [Return.Baseline] [Weather] [Repinning.Pattern]

private theorem itinerary [ReferenceMotion.Safety] : Itinerary where
  route_ok := route
  cover := cover
  rear_suffix := rear_suffix
  full_back := full_back
  piece_eq := piece_eq

  open_rear := LaunchDepth.Track.open_screen t1 _
  open_first := open_first
  ord i := (LaunchDepth.Track.ord_screen t2 i).inter (ordConnected_thicken ordConnected_Iic)

  spans := spans
  zero := spans fun _ _ => rfl
  windows := windows
  lamp₁ := lighting₁
  lamp₂ := lighting₂

  safe _ _ h := ReferenceMotion.Safety.early ((early h.2).trans BufferedCylinder.back_end).le
  early _ _ h := early h.2

end

public theorem itineraryStep :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes BufferedCylinder.Dates Sloop.Almanac
      BufferedCylinder.AppointmentOK BufferedCylinder.SignalOK Weather
        Repinning.Pattern ReferenceMotion.Safety) (: Itinerary) := by
  filter_upwards
  intros
  exact itinerary

end PressureFeedback.VorticityClearance

/-! ## Billing exposures -/

noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain SupplementaryPaths Set Cadence PressureFeedback Repinning
open Ports Filter
open BufferedCylinder (Day Hall Signal)
open Return (fee)
open HarmonicTransfer (FarApart)
open scoped FastCol Repinning.Fast

namespace Booths

/-! ### Reading stamped motion -/

variable [Scale] [p : Params]

/-- Timeline of an exposure (here all shutters pay the same). -/
structure Frame (d : Dial) (U : Set 𝓡) (w : 𝓡 → 𝓡) : Prop where
  dial : d.OK
  ok : (d.clock.restrict U).OK
  sub : U ⊆ hours
  early : U ⊆ Iio TwoRegionControl.tBack
  shutter : Shutter d U w (Return.fee 300)

abbrev curl (Y : SupplementaryPaths.Motion) := MovingDomain.curlY Y (MovingDomain.dot Y)

/-- Stamp of motion, in the form for reading exposure. -/
structure Slide [Return.Baseline] (U : Set 𝓡) (Ω K : Set AsymptoticVector3)
    (Y : SupplementaryPaths.Motion) : Prop where
  labels : ∀ q ∈ U ×ˢ Ω, ‖q.2‖ ≤ Return.fee 300
  inlay : MovingDomain.Inlage U (U ×ˢ Ω) (U ×ˢ K)
  move : MovingDomain.Move (U ×ˢ Ω) Y
  source : Source (U ×ˢ Ω) (U ×ˢ K) (curl Y)
  safe : ∀ q ∈ U ×ˢ Ω, Safe q.1 (Y q)
  batch : Batched (U ×ˢ Ω) Y 1
  price : Batched (U ×ˢ Ω) (curl Y) cold

section
variable [Return.Baseline] [HarmFrame]
variable {U : Set 𝓡} {Ω K : Set AsymptoticVector3} {Y : SupplementaryPaths.Motion}
  {d : Dial} {w : 𝓡 → 𝓡}

theorem read (f : Frame d U w) (s : Slide U Ω K Y) :
    charge Ω Y w = emit (expose .bs (U ×ˢ Ω) Y (curl Y) w) := by
  apply emit_hours
  apply dim_eqOn
  intro t ht e
  rw [aura_eq (f.shutter.active t ht e), Repinning.beam, s.move.denPush_eq]
  rfl

theorem cash [Exposures] [FarApart] (f : Frame d U w) (s : Slide U Ω K Y) :
    Cash d (charge Ω Y w) warm := by
  rw [read f s]
  have h := Exposures.crop f.dial f.sub f.ok s.inlay s.move.toTravel s.labels s.safe
    s.batch s.source (Real.exp_pos _).le s.price f.shutter .bs
  exact h.cash.mono (by tfast)

theorem plot [Exposures] [Sales] (f : Frame d U w)
    {y : 𝓡 → SupplementaryPaths.Motion} (s : ∀ z, ‖z‖ < 1 → Slide U Ω K (y z))
    (t : Trail (U ×ˢ Ω) y) :
    Bill.Plot (fun z => charge Ω (y z) w) := by
  have a := s 0 (by simp)
  have h := Exposures.peered a.inlay
    (fun z h => (s z h).move.toTravel)
    (fun z h => (s z h).source)
    (fun z h => (s z h).safe)
    t.y t.curl
    (fun _ _ _ h l => (not_le_of_gt (f.early h.1) l).elim) .bs w
  exact (Sales.plot h).congr fun z hz => (read f (s z hz)).symm

end

/-! ### Issuing the frames -/

wvariable Itinerary

variable {d : Dial} {i : ℕ}

theorem half (g : d.OK) (hi : i ≤ t2.m) :
    Frame d (fore i) (ramp i) :=
  let a := Itinerary.windows g
  ⟨g, a.ok hi, fun _ h => h.1.1, Itinerary.early hi, a.half hi⟩

theorem leg (g : d.OK) (hi : i < t2.m) :
    Frame d (Sloop.piece i) (strip light₂ i) := by
  have s := Lap.own hi.le
  rw [Sloop.piece_pair hi] at s ⊢
  have a := Itinerary.windows g
  exact ⟨g, a.pair hi, fun _ h => (s h).1.1, s.trans (Itinerary.early hi.le), a.leg hi⟩

wvariable FarApart Booth LaunchLabels.AddressOK

theorem record (hi : i ≤ t2.m) {U Ω τ g π Y H} (e : U ⊆ fore i) (s : Ω ⊆ workspace)
    (r : LaunchedMotion U Ω sparkCore τ g π Y H 0)
    (b : Batched (U ×ˢ Ω) Y 1) (a : Batched (U ×ˢ Ω) (curl Y) cold) :
    Slide U Ω sparkCore Y where
  labels _ h := (LaunchLabels.AddressOK.bound (Booth.disk (s h.2))).trans (by tfast)
  inlay := Inlage.prod r.time r.op r.inset
  move := r.euler.move
  source := ⟨r.euler.reg_curl, r.euler.inside⟩
  safe q h := Itinerary.safe hi _ (e h.1) _ (r.size q h)
  batch := b
  price := a

wvariable GridOK Express Warranty Exposures Sales
variable [HarmFrame]

theorem issue (g : d.OK) : Customs := by
  have depth := GridOK.v.lt.le
  have roll {r : Pass} (v : r.Valid) : Slide (fore nodeV) front sparkCore (r.fast nodeV) :=
    record depth .rfl inter_subset_left (Express.run v Itinerary.zero depth)
      (Express.coldY v depth) (Express.coldCurl v depth)
  have row {i} (hi : i ≤ t2.m) {r : Pass} (v : r.Valid) :
      Slide (Sloop.piece i) workspace sparkCore (r.row i) :=
    let h := v.row hi
    record hi (Lap.own hi) .rfl h.run h.coldY h.coldCurl

  -- Price at any dial.
  have first {d : Dial} (o : d.OK) {r : Pass} (v : r.Valid) : Cash d r.prev warm := by
    unfold Pass.prev extras
    refine Cash.sum o (Real.exp_pos _).le ?_
    intro i hi
    have h := (Finset.mem_range.mp hi).trans_le depth
    exact cash (leg o h) (row h.le v)
  have second {d : Dial} (o : d.OK) {r : Pass} (v : r.Valid) : Cash d r.next warm :=
    cash (half o depth) (roll v)

  -- For the plots we can use a single fixed dial.
  have prev_plot {z} (v : Pass.Plot z) : Bill.Plot (fun t => (z t).prev) := by
    refine Bill.Plot.sum (Finset.range nodeV)
      (f := fun i t => coupon light₂ workspace (z t).row i) ?_
    intro i hi
    have h := (Finset.mem_range.mp hi).trans_le depth
    exact plot (leg g h) (fun _ hz => row h.le (v.valid hz)) (v.row h.le)
  have next_plot {z} (v : Pass.Plot z) : Bill.Plot (fun t => (z t).next) :=
    plot (half g depth) (fun _ h => roll (v.valid h)) (Express.trail v depth)

  refine {
    prev := first
    «next» := second
    earned := fun o _ v =>
      ((first o v).add (second o v) o).mono (max_le le_rfl le_rfl)
    prev_plot := prev_plot
    next_plot := next_plot
    earned_plot := fun v => (prev_plot v).add (next_plot v)
    coupon := ?_
  }
  intro r v i hi Ω K Y h p
  have hj := hi.trans_le depth
  have e := ((Express.hop_pair v hj).replay_pair p Warranty.two hj
    (Booth.pattern v.seal hj.le) v.seal.valid h).1
  exact charge_congr fun t ht hn => e ((Itinerary.windows g).leg hj |>.active t ht hn)

end Booths

public theorem customs [HarmFrame] :
    WStep (Itinerary GridOK FarApart Express Booth LaunchLabels.AddressOK
      Warranty Exposures Sales Calendar BufferedCylinder.Dates)
      (: Customs) := by
  filter_upwards
  intros
  exact Booths.issue PortEnvironment.Launch.K.dial_ok

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
