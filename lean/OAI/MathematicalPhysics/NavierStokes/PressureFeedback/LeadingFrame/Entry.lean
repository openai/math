module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Calibration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Session
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Debut
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Purpose

/-!
# Entering all the tilted P islands

Prepare sessions in P. Also give targets (Tickets) for the two-clearance
operation there; Crest will show we hit them.
-/

@[expose] public noncomputable section

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise
open Cadence ApertureScript NonlinearStack Playbill Playbill.GhostID
open PortEnvironment (cargoP)

variable [Scale]

/-!
## Entry in EP

Two P islands. Focus, isolated: the root is on the A19
motion; the clock is also rehearsed on wider widths in a
prelude. Halo, ordinary: root on Ghost in the free angles.
Each gets a full performance through the last probe.
-/

namespace Entry

open CoupledStages Stamp ReferenceMotion Geo.Ghost

variable [p : Params]

section
wvariable CoupledStages.Assigned

abbrev width (s : Stage) := (desk s).clock.width
abbrev river (s : Stage) : PaidRoute :=
  ⟨.P, world.start, ⟨world.U, width s⟩, d₁ nodeN⟩

wvariable Harp StageGeometry Badge

def solo (s : Stage) : Session world 16 1 where
  ch := focus
  b := banner
  pantry := pantry s
  correction := none
  fee := p.B 362.4
  tax := p.B 362.5
  m := .P
  widths := width s
  depth := d₁ nodeN
  vertical := (price 423)⁻¹
  rig := rigI
  slot := PolarPhase.embP ∘ pitchI
  ear := HearP.ie
  spin := 0
  root z := line (desk .duo).Y z.1

wvariable GhostID

def ordinary : Session world 16 3 :=
  { (solo .duo) with
    ch := halo
    rig := rigO
    slot := PolarPhase.embP ∘ pitchO
    ear := HearP.oe
    spin := g.spin
    root := fun z => yawPath nodeN z.1 z.2 }

end

/-! ### Seasons -/

def rehearsing (s : Stage) := s = .proto ∨ s = .duo

section
wvariable Anchored

lemma widths (s) : width s = (pantry s).ledger.clock.width := by
  rw [Anchored.ledger]
  rfl

wvariable CoupledStages.Assigned

lemma prelude : river .proto = tourPrelude := by
  rw [river, Anchored.start .proto, Anchored.U .proto, width, Assigned.assignment]
  rfl

lemma main : river .duo = tourDuo := by
  rw [river, Anchored.start .duo, Anchored.U .duo, width, Assigned.assignment]
  rfl

wvariable FarApart Theatre

lemma ticket : Ticket nodeN (river .duo).S := by
  rw [main]
  have d := Theatre.dial .Duo
  refine ⟨subset_refl _, fun t _ v hv => ((d.norm_le hv).trans (d.span_le _)).trans ?_⟩
  rw [mul_div_assoc, div_eq_mul_inv (Ports.reach t)]
  exact mul_le_mul_of_nonneg_left (by tfast) (Ports.reach_pos _).le

wvariable TimeStamps

lemma season : (river .duo).Season (price 296) :=
  main.symm ▸ Seasons.duo

lemma ok {s} (hs : rehearsing s) : (river s).OK := by
  rcases hs with rfl|rfl
  · exact prelude.symm ▸ Seasons.tourPrelude_ok
  · exact season.ok

end

section
wvariable GridOK TimeStamps FarApart Plate.Turns Plate.Receipt

/-- The same rehearsal wear for both the prelude and the full season.
It suffices to use the prelude receipt. -/
lemma plays {x} (hx : x ∈ yard 8) {widths}
    (sub : ∀ t ∈ tourPrelude.D, widths t ⊆ tourPrelude.S.dir t) :
    ({tourPrelude with S := ⟨tourPrelude.D, widths⟩} : PaidRoute).Welcome (Noon.roll nodeN x) := by
  have g := Noon.pre_E (cargoP 0) hx
  refine ⟨Source.base.height, Source.base.fee,
    ⟨g.toRuns, g.shape, fun _ ht _ hv => g.day _ ht _ (.inl (sub _ ht hv))⟩,
    show _ ≤ Budget.P.b^2 by tfast, by tfast,
    show _ ≤ Budget.P.h by tfast, fun _ ht _ hv => ?_⟩
  have small : _ ≤ (price 327)⁻¹ :=
    (TimeStamps.e (c := cargoP 0)).ink _ ht _ (sub _ ht hv)
  exact (mul_le_mul_of_nonneg_right small (by tfast)).trans (show _ ≤ Budget.P.η by tfast)

wvariable Assigned Anchored

lemma welcome {s} (hs : rehearsing s) {x} (hx : x ∈ yard 8) :
    (river s).Welcome (line (desk .duo).Y x) := by
  rw [Assigned.assignment]
  rcases hs with rfl|rfl
  · rw [prelude]; exact plays hx (fun _ _ => subset_refl _)
  · rw [main]; exact plays hx (fun _ => (TimeStamps.e (c := cargoP 0)).has_width)

end

/-! ### Crossing the spatial caps -/

section
wvariable Datebook FarApart

lemma petite {s t v} (hv : v ∈ (MovingDomain.Ledger.pet (pantry s).ledger) t) :
    ‖v.1‖ < (price 407)⁻¹ ∧ ‖v.1 2‖ < (price 423)⁻¹ := by
  rw [Datebook.ledger] at hv
  exact (StressInverse.cap_lt (by tfast) (by tfast)).mp ((norm_fst_le _).trans_lt hv)

end

omit p in
lemma box {d top h z a : ℝ} {v : AsymptoticVector3} (hd : d ∈ Icc 1 top)
    (hv : ‖v‖ < h) (hv' : ‖v 2‖ < z) (ha : h ≤ a) (hb : z * top ^ 3 ≤ a) :
    v ∈ Geo.box d a := by
  have pd : 0 < d := zero_lt_one.trans_le hd.1
  have zz := (norm_nonneg _).trans hv'.le
  exact ⟨hv.le.trans ha, (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul hv'.le (pow_le_pow_left₀ pd.le hd.2 3) (by positivity) zz).trans hb)⟩

omit [Scale] in section
variable [FarApart]

lemma nonneg : 0 ≤ p.B 362.4 := by tfast

lemma small : Real.exp (-10 * p.B 362.5) ≤ Budget.P.e := by tfast

lemma polar : price 300 ≤ Budget.P.h := by tfast

end

wvariable CoupledStages.HasStageBounds

lemma house_mem {z} (hz : z ∈ banner.S) : z.1 ∈ yard 8 := HasStageBounds.W.subset hz.1

wvariable Harp Badge CoupledStages.Shape Datebook FarApart
variable {z : Venue PolarPhase.K}

/-! ### Focus -/

section
wvariable TimeStamps GridOK Plate.Receipt Plate.Turns Assigned

lemma focus_pair {s t} (hz : z ∈ banner.S) (ht : t ∈ world.U)
    (v) (hv : v ∈ (MovingDomain.Ledger.pet (pantry s).ledger) t) :
    (solo s).Match z (z+v) ∧ (solo s).Now z (z+v) t := by
  obtain ⟨next, cap, pay⟩ := forward (Shape.wide_banner s) hz ht hv
  obtain ⟨h, wind⟩ := petite pay
  refine Session.invite (Session.friends _ ht hz next cap wind ?_)
  intro u hu
  have du : u ∈ (LaunchDepth.Track.screen t1) nodeN := Datebook.U.subset hu
  have n := GridOK.n.lt.le
  have x := house_mem hz
  have y := house_mem next
  change Neighbors .base (d₁ nodeN u) (line (desk .duo).Y _ _) (line (desk .duo).Y _ _)
  rw [Assigned.assignment]
  change Neighbors _ _ (Noon.roll nodeN _ _) (Noon.roll nodeN _ _)
  rw [Noon.plate n du x, Noon.plate n du y]
  refine Plate.Receipt.neighbors n _ du _ x _ ?_
  have d : d₁ nodeN u ∈ Icc 1 (price 420.1) :=
    (TimeStamps.e (c := cargoP 0)).span.range du
  exact box d h wind (by tfast) (by tfast)

wvariable Anchored CoupledStages.CastTicket Lamp Theatre RungP YardLaws
variable [PolarPhase.Kit]

lemma isolated {s} (hs : rehearsing s) : (solo s).OK where
  order := ⟨CastTicket.f_start, (fun n => Bool.noConfusion n), (fun n => Bool.noConfusion n), rfl⟩
  ticket := CastTicket.f_ticket
  heading := Shape.wide_banner s
  nonneg := nonneg
  small := small
  widths := widths s
  route := ok hs
  welcome hz := welcome hs (house_mem hz)
  base {z} hz := by
    change EqOn (world.pathF z focus.base) _ _
    rw [CastTicket.f_base]
    exact fun _ ht => Anchored.reads .duo _ ht _ (Datebook.W.symm.subset (house_mem hz)) _
  charged {z} hz := by
    refine ⟨Plate.spin z.1, ?_, by simp [Plate.spin],
      (fun n => Bool.noConfusion n), fun _ shore => ?_⟩
    · change Static _ (line (desk .duo).Y _) _
      rw [Assigned.assignment, Datebook.U]
      exact Noon.plate_spin GridOK.n.lt.le (house_mem hz)
    · have land : z.1 ∈ shoreI := shore
      have : z.1 ∉ PressureFeedback.yard 1 := fun h => land.2 (yard_mono (by norm_num) h)
      exact ReferenceMotion.spin_yard this
  petite := focus_pair
  source := rfl
  costumes := costumesI Carve.epRoom polar
  grip := RungP.ie

wvariable MeasureP

lemma isolated_stage : (solo .duo).Playing where
  toOK := isolated (.inr rfl)
  narrow := season.narrow
  sound _ := PaidRoute.beaconI season.exposing
    (.inr (fun hx _ ht => MeasureP.price _ hx _ ((Anchored.U .duo).subset ht))) (MeasureP.e _)

end

/-! ### Halo -/

wvariable GhostID Invoices

lemma ordinary_pair {t} (hz : z ∈ banner.S) (ht : t ∈ world.U)
    (v) (hv : v ∈ (MovingDomain.Ledger.pet (pantry .duo).ledger) t) :
    ordinary.Match z (z+v) ∧ ordinary.Now z (z+v) t := by
  obtain ⟨next, cap, pay⟩ := forward (Shape.wide_banner .duo) hz ht hv
  have wind := (petite pay).2
  refine Session.invite (Session.friends _ ht hz next cap wind ?_)
  intro u hu
  exact Invoices.yawNear u (Datebook.U.subset hu)
    _ (house_mem hz) _ (house_mem next) _ _ (Carve.within cap wind)

wvariable CoupledStages.CastTicket Anchored Assigned Theatre
  TimeStamps Lamp Opened Playback Premium RungP Budded
variable [PolarPhase.Kit]

lemma halo_stage : ordinary.Playing where
  order := ⟨CastTicket.h_start, (fun _ => rfl), (fun _ => rfl), rfl⟩
  ticket := CastTicket.h_ticket
  heading := Shape.wide_banner .duo
  nonneg := nonneg
  small := small
  widths := widths _
  route := season.ok
  narrow := season.narrow
  welcome hz := PaidRoute.welcome season.narrow
    (Invoices.yawPath le_rfl ticket _ (house_mem hz) _)
  base {z} hz := by
    change EqOn (world.pathF z halo.base) _ _
    rw [CastTicket.h_base]
    exact fun _ ht => Budded.reads (_, z) ⟨ht, Datebook.W.symm.subset (house_mem hz), trivial⟩
  charged {z} hz := by
    have hx := house_mem hz
    have static : Static world.U (ordinary.root z) (g.spin z) :=
      fun _ ht => (Playback.quill Opened.ghost).cauchy le_rfl _ (Datebook.U.subset ht) _ hx _
    refine ⟨_, static, ?_, (fun _ => rfl), fun n => Bool.noConfusion n⟩
    rw [← static _ Anchored.world_ok.start]
    exact (Premium.price.level le_rfl (z.2 - pose z.1) _
      (Datebook.U.subset Anchored.world_ok.start) _ hx).1
  petite := ordinary_pair
  source := rfl
  costumes := costumesO Carve.epRoom polar
  grip := RungP.oe
  sound hz := PaidRoute.regular season.ok season.narrow (house_mem hz)

end Entry

/-!
## Tickets at clearance plateaus
-/

namespace Tickets

/-! ### Clearance readings -/

section

wvariable RP.Harp RP.BannerID
open RP (halo world)

/-- P-halo paths by node. Ordinary absolute rates here. -/
abbrev row (x : AsymptoticVector3) (θ : PolarPhase.KP → 𝓡)
    (i : NonlinearStack.Node 5) : Path := world.pathF (x, θ) (halo.frame 0 i)

abbrev stroke (x) (θ) (i) :=
    halo.isle.stroke i (x, θ)

abbrev speed (x) (θ) (i) := fun t => (row x θ i t).2

/-- Solver on a clearance plateau, in agreement with `passO` at θ=0. -/
abbrev solve (x) (θ) (i) :=
    (halo.isle.jar i).cup.pathSolve (x, θ)

wvariable BufferedCylinder.Day BufferedCylinder.Hall

/-- Paying route in world time with the RP desk width. -/
def river : PaidRoute :=
  ⟨.P, world.start,
    ⟨world.U, RP.desk.clock.width⟩, d₁ nodeStar⟩

structure Clean (x : AsymptoticVector3) (θ : PolarPhase.KP → 𝓡) (i : Slot 5) (q : Cue)
    (s : Shot) (b : AsymptoticVector3) : Prop where
  active : RP.banner.Active i (x, θ)
  rate : halo.isle.rate i (x, θ) = speed x θ i.castSucc
  F : (Tickets.stroke x θ i).F = fun t => (row x θ i.castSucc t).1
  k : (Tickets.stroke x θ i).k = s.k
  spin : ∀ t ∈ world.U,
    DifferentialLayer.beta (row x θ i.castSucc t) = crossHat b
  tangent : (Tickets.stroke x θ i).Tangent world.U
    world.start (speed x θ i.castSucc)
    (fun _ => s.g) (stroke x θ i).n
  solver : (Tickets.stroke x θ i).Solver world.U
    world.start (speed x θ i.castSucc)
    (solve x θ i)
  pass : river.Pass q (row x θ i.castSucc) (row x θ i.succ) s (Tickets.stroke x θ i).n

section

variable {x θ i q s b}

theorem Clean.self
    (h : _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Tickets.Clean
    x θ i q s b) :
    Tickets.stroke x θ i = s.stroke
      (_root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Tickets.row
      x θ i.castSucc)
      (_root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Tickets.stroke
      x θ i).n := by
  unfold Shot.stroke
  rw [← h.k, ← h.F]

theorem Clean.good
    (h : _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Tickets.Clean
    x θ i q s b) :
    (Tickets.stroke x θ i).Good world.U := by
  rw [h.self]
  exact h.pass.cast.good

end

/-- P-halo clearance shot of strength σ (given `garb f`).
Use to cancel a spin component on f's axis. -/
def shot (f : GramTriple) (σ : 𝓡) : Shot :=
  ⟨f.ky, σ / PolarPhase.P.α, some f⟩

wvariable Material.Farm Playbill.GhostID CoupledStages.StageGeometry

/-- Root vorticity for both clearances (before the pair). -/
abbrev spin (x : AsymptoticVector3) : AsymptoticVector3 := g.spin (x, PolarPhase.EP.plan.theta x)

abbrev hammerShot (x) := shot (frameO 0 x) (clapper x (spin x))
abbrev chiselShot (x) := shot (frameO 1 x) (clinker x (spin x))

abbrev tailSpin (x) := clinker x (spin x) • PolarPhase.Polar.R x

/-- Through the first two slots at a clearance plateau.
In particular both strokes and both solvers are licensed,
and both shots have been taken on the paying route at these prices. -/
structure Clears (x : AsymptoticVector3) (θ : PolarPhase.KP → 𝓡) : Prop where
  root : EqOn (row x θ 2) (line RP.desk.Y x) world.U
  first : _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Tickets.Clean
    x θ 2 .one (hammerShot x) (spin x)
  next : _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Tickets.Clean
    x θ 3 .two (chiselShot x) (tailSpin x)

/-- Clearance tickets in the P campaign at θ=0. -/
class Rinsed : Prop where
  ok : river.OK
  clean : ∀ x ∈ landO,
    _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Tickets.Clears x 0

end

/-! ### Clearance shots for P tickets -/

open Carve

variable [Params]

lemma shot_pitch {f} (hf : f.Valid) (σ) : Pitch f (shot f σ).k 0 1 := by
  simpa only [one_smul, shot] using strong_pitch hf 1

lemma alpha_ne : PolarPhase.P.α ≠ (0 : 𝓡) :=
  inv_ne_zero (pow_ne_zero _ ((cpowN_pos _).trans_le (le_cceil _)).ne')

lemma shot_σ {f} (hf : garb f) (σ) : (shot f σ).σ = σ :=
  (hf.amp (shot_pitch hf.valid _) _).trans (by
    show PolarPhase.P.α * 1 * (σ / PolarPhase.P.α) = σ
    rw [mul_one, mul_div_cancel₀ _ alpha_ne])

lemma shot_cross {f} (hf : garb f) (σ) : (shot f σ).k ⨯₃ (shot f σ).g = σ • f.d :=
  hf.cross (hf.axis (shot_pitch hf.valid _) one_ne_zero _) (shot_σ hf _)

wvariable Playbill.GhostID CoupledStages.StageGeometry
variable [FarApart] [PolarPhase.Kit] {x : AsymptoticVector3} (hx : Lot x)

include hx

lemma clack (hw : spin x 2 = 0) :
    spin x + (hammerShot x).k ⨯₃ (hammerShot x).g = tailSpin x := by
  rw [hammerShot, shot_cross (hx.regular _)]
  exact hx.carve hw

lemma chink : tailSpin x + (chiselShot x).k ⨯₃ (chiselShot x).g = 0 := by
  rw [chiselShot, shot_cross (hx.regular _), axis_two, smul_neg]
  exact add_neg_cancel _

end Tickets

/-!
## Entry in P

Now both roots are on Ghost; we see through the standard
yawning section (zero yaw offset).
-/

namespace Strip

open RP Stamp Geo.Ghost
open PolarPhase (KP)
open Tickets (river)

variable [p : Params]

section
wvariable RP.Calendar

/-- Schedule choice for P. -/
structure Program (n : ℕ) where
  ch : Chamber world 5
  rig : RegistrationParameters n
  slot : Cue → Slot 5
  ear : Ear KP n
  spin : Venue KP → AsymptoticVector3

wvariable BannerID BufferedCylinder.Day BufferedCylinder.Hall

abbrev width := desk.clock.width

def Program.session {n} (r : Program n) : Session world 5 n where
  ch := r.ch
  b := banner
  pantry := basement
  correction := none
  fee := p.B 362.4
  tax := p.B 362.5
  m := .P
  widths := width
  depth := d₁ nodeStar
  vertical := (price 440)⁻¹
  rig := r.rig
  slot := r.slot
  ear := r.ear
  spin := r.spin
  root z := line desk.Y z.1

wvariable Harp
  Badge Material.Farm GhostID CoupledStages.StageGeometry

def solo : Program 1 := ⟨focus, rigI, pitchI, HearP.ir, 0⟩

def ordinary : Program 3 := ⟨halo, rigO, pitchO, HearP.ore, g.spinP⟩

end

section
wvariable RP.Ink

lemma house_mem {z} (hz : z ∈ BannerID.banner.S) : z.1 ∈ yard 8 := Ink.W.subset hz.1

end

section
wvariable Assigned

lemma lines : line desk.Y = path nodeStar 0 := by
  rw [Assigned.assignment]
  rfl

lemma widths_eq : width = Geo.Final.dial.width := by
  rw [width, Assigned.assignment]; rfl

wvariable Anchored

lemma tour : river = tourStrip := by
  rw [river, Anchored.start, Anchored.U, Assigned.assignment]; rfl

wvariable GridOK TimeStamps Invoices

lemma enter {x} (hx : x ∈ yard 8) :
    Receipt .ghost Tickets.river.S Tickets.river.R (line desk.Y x) := by
  rw [tour, lines]
  exact Invoices.path GridOK.star_n.le
    ⟨subset_refl _, (TimeStamps.p (c := cargoP 0)).reach⟩ 0 _ hx

end

section
wvariable Assigned
  Anchored FarApart TimeStamps Theatre

lemma season : Tickets.river.Season (Budget.P.h^2) :=
  tour.symm ▸ Seasons.strip

end

/-! ### Across spatial caps -/

abbrev rates (v : Venue KP) :=
  (StressInverse.cap (price 435) (price 455) v.1, PolarPhase.P.rate • v.2)

section

wvariable Assigned Anchored Datebook

lemma speeds (t v) : basement.ledger.cap t v = rates v := by
  change pantry.ledger.cap _ _ = _
  rw [Anchored.ledger, Assigned.assignment, Datebook.da]
  rfl

wvariable RP.Ink RP.Shape FarApart GridOK TimeStamps Invoices

theorem pair {n} (r : Program n) {z t} (hz : z ∈ BannerID.banner.S)
    (ht : t ∈ world.U)
    (v) (hv : v ∈ (MovingDomain.Ledger.pet basement.ledger) t) :
    r.session.Match z (z+v) ∧ r.session.Nearby z (z+v) t := by
  obtain ⟨next, cap, pay⟩ := forward Shape.basement hz ht hv
  change ‖_‖ < 1 at pay
  rw [speeds] at pay
  obtain ⟨h, w⟩ := (StressInverse.cap_lt (by tfast) (by tfast)).mp ((norm_fst_le _).trans_lt pay)
  refine r.session.friends ht hz next cap (w.trans_le (show _ ≤ (price 440)⁻¹ by tfast)) ?_
  intro u hu
  have du := Datebook.U.subset hu
  change Neighbors .ghost (d₁ nodeStar u) (line desk.Y _ _) (line desk.Y _ _)
  rw [lines]
  refine Invoices.near GridOK.star_n.le _ _ du _ (house_mem hz) _ (house_mem next) ?_
  have d : _ ∈ Icc 1 (price 450.1) := (TimeStamps.p (c := cargoP 0)).span.range du
  exact Entry.box d h w (by tfast) (by tfast)

end

/-! ### Resident spin -/

section
wvariable Opened Playback GridOK Premium TimeStamps

lemma strip_spin {x} (hx : x ∈ yard 8) :
    Static (LaunchDepth.Track.screen t1 nodeStar) (path nodeStar 0 x) (Tickets.spin x) ∧
    Tickets.spin x 2 = 0 ∧
    (x ∈ shoreI → Tickets.spin x = 0) := by
  have n := GridOK.star_n.le
  have st : Static (LaunchDepth.Track.screen t1 nodeStar) (path nodeStar 0 x) (Tickets.spin x) := by
    intro t ht
    exact Carve.axis_spin (Playback.quill Opened.ghost) n ht hx
  have t := ((TimeStamps.p (c := cargoP 0)).exposed Ports.ExposureLaw.one).1
  refine ⟨st, ?_⟩
  rw [← st _ t]
  refine ⟨(Premium.price.level n _ _ t _ hx).1, fun land => ?_⟩
  exact (Premium.ferrule n 0 1 Ports.ExposureLaw.one x
    ⟨hx, fun e => land.2 (yard_mono (by norm_num) e)⟩).blank

end

section
wvariable Opened Playback

lemma spin_eq {z} (hz : z ∈ BannerID.banner.S) : g.spinP z = Tickets.spin z.1 :=
  Carve.rp_yaw (Playback.quill Opened.ghost) hz.1 _

end

/-! ### Both programs -/

wvariable Assigned
  Anchored RP.Shape RP.Ink Datebook FarApart TimeStamps GridOK Theatre Invoices
wvariable Opened Playback Premium

lemma stage {n} (r : Program n)
    (order : OrderOfPlay r.session.rinse r.slot r.ch.start)
    (ticket : r.ch.Ticket banner (p.B 362.4) (p.B 362.5) r.session.last)
    (base : r.ch.base = RP.A)
    (source : r.rig.source = .ghost)
    (costumes : r.rig.Costumes BannerID.banner Budget.P.b Budget.P.h)
    (grip : r.rig.Grip BannerID.banner r.session.bo r.spin r.ear (price 440)⁻¹)
    (spin : r.session.rinse → r.spin = g.spinP)
    (dry : r.session.rinse = false → r.rig.shore = shoreI)
    (sound : ∀ x ∈ yard 8, Tickets.river.Sound r.rig x (line desk.Y x)) :
    r.session.Playing where
  order := order
  ticket := ticket
  heading := Shape.basement
  nonneg := Entry.nonneg
  small := Entry.small
  widths := by
    change width = pantry.ledger.clock.width
    rw [Anchored.ledger]
    rfl
  route := season.ok
  narrow := season.narrow
  welcome hz := PaidRoute.welcome season.narrow (enter (house_mem hz))
  base {z} hz := by
    change EqOn (world.pathF z r.ch.base) _ _
    rw [base]
    exact fun _ ht => Anchored.reads _ ht _ (Datebook.W.symm.subset (house_mem hz)) _
  charged {z} hz := by
    obtain ⟨st, v, blank⟩ := strip_spin (house_mem hz)
    exact ⟨_, by change Static _ (line desk.Y _) _; rwa [lines, Datebook.U],
      v, fun h => (spin_eq hz).symm.trans (congrFun (spin h).symm z),
      fun h l => blank ((dry h).subset l)⟩
  source := source
  costumes := costumes
  grip := grip
  petite hz ht v hv := Session.invite (pair _ hz ht v hv)
  sound hz := sound _ (house_mem hz)

wvariable CastTicket RungP Lamp
variable [PolarPhase.Kit]

lemma halo_stage : ordinary.session.Playing :=
  stage ordinary ⟨CastTicket.h_start, (fun _ => rfl), (fun _ => rfl), rfl⟩
    CastTicket.h_ticket CastTicket.h_base rfl (costumesO Carve.rpRoom Entry.polar)
    RungP.ore (fun _ => rfl) (fun n => Bool.noConfusion n)
    (fun _ => PaidRoute.regular season.ok season.narrow)

wvariable MeasureP

lemma isolated_stage : solo.session.Playing :=
  stage solo ⟨CastTicket.f_start, (fun n => Bool.noConfusion n), (fun n => Bool.noConfusion n), rfl⟩
    CastTicket.f_ticket CastTicket.f_base rfl (costumesI Carve.rpRoom Entry.polar)
    RungP.ir (fun n => Bool.noConfusion n) (fun _ => rfl)
    (fun _ _ => PaidRoute.beaconI season.exposing (.inl rfl) (MeasureP.p _))

end Strip

end OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame
