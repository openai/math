module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Deck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyCalendar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Datebook
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Volley
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Drive
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField GaugeSpace
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Playbill

open Analysis.AsymptoticField Set MovingDomain PressureFeedback NonlinearStack
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhase (pr)
open SupplementaryPaths Cadence
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages (Stage Tray)
open HarmonicTransfer (FarApart)
open JoinedLayer (Page)
open Return (Baseline)
open Material (Farm)
open BufferedCylinder (Day Hall Signal Appointment)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion (Plate)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels (Address)
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Common camera for EP

One family of RI desks, on the same path and with the same nominal
reference and circle data. Across the calls we vary

* the amount of magnification in time (beacon and pin pricing),
* the outermost support allowed for increments.

Thus poses and diagnostics line up exactly (we unpack the Installer
desk formula so fields can agree by definition). The epochs will
vary many other things, notably which returns are activated for sale;
that's not included here.
-/

section Edges

private lemma boundary (s : CoupledStages.Stage) : 1 < s.launch.edge ∧ s.launch.edge < 8 := by
  cases s <;> norm_num [Stage.launch, PortEnvironment.Launch.edge]

variable [Scale] [Material.Farm]

/-- Allowed core in this stage. -/
abbrev mark (s : CoupledStages.Stage) := yard s.launch.edge

lemma back_row (s) : yard 1 ⊆ mark s := yard_mono (boundary s).1.le

lemma house_mark (s) : mark s ⊆ house := yard_mono (boundary s).2.le

lemma house_inset [Params] [YardLaws] (s) : MovingDomain.Inset house (mark s) :=
  YardLaws.margin (boundary s).2 ((boundary s).2.trans (by norm_num))

lemma mark_mono {s t} (le : s ≤ t) : mark s ⊆ mark t :=
  have wide : (6.05 : ℝ) ≤ 6.28 := by norm_num
  yard_mono (follow (fun i j => i.launch.edge ≤ j.launch.edge) (fun _ => le_rfl)
    wide le_rfl wide le)

end Edges

section

variable [Scale] [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm] [ReferenceMotion.Plate]
  [JoinedLayer.Page] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]

abbrev dates := LaunchDepth.Track.screen t1 nodeN
abbrev lot := floor nodeN
abbrev firstDay := t1.start nodeN

def console (dial : Ports.Dial) (Ω : Set AsymptoticVector3) : StressInverse.ProbeBudget where
  tier := .E
  dial := dial
  launch := Playbill.firstDay
  act := ghost.activate
  U := dates
  D := lot
  K := dates ×ˢ Ω
  body := yard 2
  disk := PortEnvironment.shelf
  Y := Plate.y nodeN
  fade := light₁ nodeN
  circleV := PortEnvironment.cargoE.circleV
  circleS := PortEnvironment.cargoE.circleS
  depth := d₁ nodeN
  z _ := Z
  stars := ∅
  psi := id

/-- Explicit common-data presentation of `PressureFeedback.CoupledStages.Calendar.desk`. For example, the
diagnostics have no dependence on the two `console` parameters. -/
def camera (s : CoupledStages.Stage) := console s.launch.dial (mark s)

section

variable [Encore] [Act] [LaunchLabels.Address]

theorem camera_eq (s : CoupledStages.Stage) : camera s = s.launch.desk PortEnvironment.cargoE := by
  cases s <;> rfl

end

variable [Return.Baseline]

section

variable [CoupledStages.Calendar]

/-- Availability of each desk, and transfer of purchasing power
between them. -/
class OnSet : Prop where
  desk (s) : CoupledStages.desk s = camera s
  world (s) : (camera s).World
  office (s) : (camera s).Office
  sale (s) : (camera s).Sale
  money {s t} : s ≤ t → ∀ {x r}, (camera s).Money x r → (camera t).Money x r

namespace OnSet

variable [Playbill.OnSet]

theorem climate (s) : (camera s).Climate := (OnSet.world s).toClimate

theorem start : Playbill.firstDay ∈ dates := (climate .ghost).timing.start

theorem fibreK (s) : MovingDomain.fibre (camera s).K Playbill.firstDay = mark s :=
  ext fun _ => and_iff_right start

theorem era_dom (s) : (camera s).eraLedger.dom = lot := by
  have e : (camera s).era = house := ext fun _ => and_iff_right start
  rw [StressInverse.ProbeBudget.eraLedger, e]
  rfl

end OnSet

end

variable [FarApart]

private theorem migrate {D D' Ω Ω'}
    (h₁ : (console D Ω).Climate) (h₂ : (console D' Ω').Office)
    (sub : (console D Ω).K ⊆ (console D' Ω').K)
    (ddl : D'.Sub D)
    {x r} (h : (console D Ω).Money x r) : (console D' Ω').Money x r := by
  have led : (console D' Ω').L.sheet.Sub (console D Ω).L.sheet :=
    ⟨subset_rfl, fun _ _ h => Or.imp (fun h => ⟨h.1, ddl.width h₁.timing.dial _ h.2⟩) id h⟩
  exact {
    valid := {
      current := {
        h.valid.current with
        inset := h₂.zero.current.inset
        inside := fun _ ha b => sub (h.valid.current.inside ha b)
      }
      start := h.valid.start
      pin := fun _ q => h.valid.pin (ddl.pin q)
    }
    speed := ⟨h.speed.loan.restrict led, h.speed.lit⟩
    height := {
      h.height with
      curl := fun _ q => sub (h.height.curl q)
    }
    alpha := ⟨h.alpha.size, h.alpha.zero⟩
    fee := h.fee.restrict h₁.timing.dial ddl
  }

private theorem money {s t : CoupledStages.Stage}
    (h₁ : (camera s).Climate) (h₂ : (camera t).Office) (le : s ≤ t)
    {x r} (h : (camera s).Money x r) : (camera t).Money x r := by
  have sub : (camera s).K ⊆ (camera t).K := prod_mono subset_rfl (Playbill.mark_mono le)
  have ddl : t.launch.dial.Sub s.launch.dial :=
    follow (fun i j => j.launch.dial.Sub i.launch.dial)
      (fun _ => .refl _) (.refl _) PortEnvironment.Launch.step₂ PortEnvironment.Launch.step₂ le
  exact migrate h₁ h₂ sub ddl h

end

open Filter

theorem onSet : WStep (FarApart CoupledStages.Hosted CoupledStages.Assigned StressInverse.Law)
    (: Playbill.OnSet) := by
  filter_upwards
  intros
  have desk (s) := (CoupledStages.Assigned.assignment s).trans (camera_eq s).symm
  have w (s : CoupledStages.Stage) : (camera s).World := desk s ▸ CoupledStages.Hosted.desk_world s
  exact {
    desk := desk
    world := w
    office := fun s => (w s).office
    sale := fun s => (w s).sale
    money := fun {s t} h => money (w s).toClimate (w t).office h
  }

/-!
## Scenes and reels

Show estimates on a single piece of path, before the stitching.
`Matched` and `Reel.upgrade` will give the shadowing and peeling.
-/

section

variable [Scale] [p : Params]

abbrev Cut := Node 16
/-- Free-angle trajectory. -/
abbrev Film := Pt → AsymptoticVector3
abbrev Choir := Banner.Choir PolarPhase.K 16
abbrev Script := LayerMatching.Cast PolarPhase.K 16

/-- Use a fixed offset in the phases to read a free-angle motion. -/
def view (Y : Film) (ξ : Ang) : SupplementaryPaths.Motion :=
  fun p => Y (p.1, p.2, PolarPhase.EP.plan.theta p.2 + ξ)

/-- The raw frame pair, in free angles. -/
abbrev rawFrame (Y : Film) := Geo.taken PolarPhase.EP.plan.theta Y

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

abbrev alcove (U : Set 𝓡) : Set Pt := {p | p.1 ∈ U ∧ p.2.1 ∈ house}

abbrev band (i) := stageRoll.piece i

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP (now)

/-- Position and velocity, reading correctly on every section. We don't
differentiate a section and pay inverse temporal widths: we have a
velocity formula, priced already in free angles. -/
def ReadsNow (U : Set 𝓡) (Y : Film) (f : Pt → AsymptoticVector3 × AsymptoticVector3) : Prop :=
  ∀ ξ t x, t ∈ U → x ∈ house →
    f (t, x, PolarPhase.EP.plan.theta x + ξ) = RP.now (view Y ξ) (t, x)

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] in
theorem ReadsNow.plain (U) (Y : SupplementaryPaths.Motion) :
    ReadsNow U (aside Y) (aside (RP.now Y)) :=
  fun _ _ _ _ _ => rfl

/-- Free-angle ledger prices pay for kinematic proximity through the day. -/
theorem ReadsNow.near {U Y Z f g} (h : ReadsNow U Y f) (m : ReadsNow U Z g)
    {L : Chair} {l : MovingDomain.Ledger (AsymptoticVector3 × Ang)}
    (ok : l.OK) (dom : l.dom = alcove U) (clock : l.clock.width = L.dial.width)
    {δ} (price : MovingDomain.LineExtensionBound l (f - g) δ)
    (ξ) {t} (ht : t ∈ U) :
    Near L (view Y ξ) (view Z ξ) t δ := by
  refine Near.via fun x hx w hw => ?_
  have mem : (t, x, PolarPhase.EP.plan.theta x + ξ) ∈ l.dom := dom.symm ▸ And.intro ht hx
  rw [← clock] at hw
  refine (price.time_fare ok mem hw).congr fun z hz => ?_
  have hn := (dom.subset (ok.time_mem mem (ok.clock.same_slit (ok.time mem) hw hz))).1
  exact congrArg₂ _ (h ξ _ x hn hx).symm (m ξ _ x hn hx).symm

/-- Comparison on a piece. -/
def Side (s : CoupledStages.Stage) (U : Set 𝓡) (X Y : Film) (price : 𝓡 → ℝ) : Prop :=
  ∀ ξ, ∀ t ∈ U, Near s.launch (view X ξ) (view Y ξ) t (price t)

/-- Match between Ghost and Duo-oriented view at insertion cut. -/
abbrev Matched (U : Set 𝓡) (G F : Film) :=
  Side sp U F G (fun _ => PolarPhase.pr 460 / PolarPhase.pr 480)

abbrev peelPrice (i) (j) (t) :=
  PolarPhase.pr 460 / d₁ i t * ‖PolarPhase.P.ell j‖

variable [ReferenceMotion.Plate] [CoupledStages.StageGeometry]

/-- Basic estimates. -/
structure Scene (s : CoupledStages.Stage) (k : Cut) (i : ℕ) (U : Set 𝓡) (Y : Film) : Prop where
  filed : MovingDomain.HasLineExtensionBound ((row s.launch i).restrict (alcove U)) Y
  tag : CoupledStages.banner.Tag (U ×ˢ house) Y
  blind : ∀ t x, (t, x) ∈ U ×ˢ house → ∀ θ φ,
    Agree k θ φ → Y (t, x, θ) = Y (t, x, φ)
  near (ξ) : ∀ t ∈ U,
    Near s.launch (view Y ξ) (Plate.y i) t ((PolarPhase.pr 400)⁻¹ / d₁ i t)

/-- Estimates comparing different cuts before stitching. -/
structure Reel (s : CoupledStages.Stage) (n : Cut) (i : ℕ) (U : Set 𝓡) (Y : Cut → Film) : Prop where
  scene {k} : k ≤ n → Playbill.Scene s k i U (Y k)
  upgrade {j} : PolarPhase.EP.pNode j ≤ n →
    Side s U (Y n) (Y (PolarPhase.EP.pNode j)) (peelPrice i j)

/-- Finer station-path estimates for the actual motion at cut n. -/
structure Screened (s : CoupledStages.Stage) (n : Cut) (Y : Cut → Film) : Prop where
  reel : Playbill.Reel s n nodeN dates Y
  filed : MovingDomain.HasLineExtensionBound (front s.launch) (Y n)
  close (ξ) : ∀ t ∈ dates,
    Near s.launch (view (Y n) ξ) (Plate.y nodeN) t (PolarPhase.pr 429)⁻¹

variable [LaunchLabels.Address]

/-- Early frame comparison, through an entire leg. -/
def Prelude (i : ℕ) (U : Set 𝓡) (Y : Film) : Prop :=
  ∀ t x, (t, x) ∈ U ×ˢ house →
    ∀ θ, ‖Geo.bar₂ (d₁ i t)
      (rawFrame Y (t, x, θ) - Geo.reel (Function.uncurry (WindingPlacement.S₁ i)) (t, x))‖ ≤
        PolarPhase.pr 419 / d₁ i t

end

/-!
## Booking the early legs

Through all stages we use one deck. The total supplement for settlement
includes a fixed offset for charging any discrepancy of nominal
station vs baseline. See `LegService`.
-/

section

variable [Scale] [p : Params]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [ReferenceMotion.Plate] [CoupledStages.StageGeometry]

abbrev D := PolarPhase.pr 418

def deck : Deck PolarPhase.K 16 where
  b := CoupledStages.banner
  m := nodeN
  d := Playbill.D
  H := H
  p := p.B 414

/-- Launch script: slow potential (including nominal) and choir. -/
def script (x : StressInverse.Pose) (m : Choir) : Script :=
  ⟨Reference.potential + x.p, m⟩

/-- Permitted script. -/
structure Cleared (s : CoupledStages.Stage) (k : Cut) (c : Script) : Prop where
  ground : Ground PortEnvironment.shelf (Real.sqrt (PolarPhase.pr 412)) H (PolarPhase.pr 414) c.π
  holds : Holds (mark s) c.π
  loud : CoupledStages.banner.Loud c.m k (PolarPhase.pr 404)

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm] [ReferenceMotion.Plate] in
lemma loud_zero (m) : CoupledStages.banner.Loud m 0 (PolarPhase.pr 404) :=
  ⟨(Real.exp_pos _).le,
    fun _ hi => (Fin.not_lt_zero _ hi).elim, fun _ hi => (Fin.not_lt_zero _ hi).elim⟩

abbrev pulse (k : Cut) (c : Script) (ξ : Ang) := LayerMatching.potential CoupledStages.banner k c ξ

variable [LaunchLabels.Address]

omit [BufferedCylinder.Hall] in
theorem Cleared.issue [FarApart] {s k c} (h : Playbill.Cleared s k c) : deck.Issue k c where
  base := h.ground.mono (by positivity) (Real.exp_pos _) subset_rfl
    (Real.sqrt_le_iff.mpr ⟨by change 0 ≤ D; tfast, by change _ ≤ D ^ 2; tfast⟩) le_rfl le_rfl
  loud := ⟨(Real.exp_pos _).le, h.loud.voices,
    fun i hi z hz => (h.loud.bound i hi z hz).trans (by change _ ≤ PolarPhase.pr 414; tfast)⟩

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [ReferenceMotion.Plate] [LaunchLabels.Address] in
lemma core [CoupledStages.HasStageBounds] : CoupledStages.banner.core ⊆ house :=
  CoupledStages.HasStageBounds.core.symm ▸ house_mark sp

/-- The piece read with phases inserted is precisely the
deployment motion used in air/replay. -/
lemma motion [CoupledStages.HasStageBounds] (i k c ξ) :
    view (deck.action i k c) ξ = deck.motion i k c ξ := by
  unfold view
  rw [← CoupledStages.HasStageBounds.surface.theta]
  rfl

abbrev legs (i : ℕ) (c : Script) := fun k => deck.action i k c

variable [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]

variable [Slot.Stress]

/-- Bill from legs with fixed offset for change in station. -/
def supplement (k : Cut) (c : Script) : Repinning.Bill :=
  deck.fees k c +
    (charge house (Plate.y nodeN) (light₁ nodeN) +
      Slot.tau • Repinning.emit Reference.circle -
      Repinning.emit Repinning.Base.source)

variable [JoinedLayer.Page] [BufferedCylinder.Appointment]

/-- The early leg service. Billing and upgrade prices available
via `ready`; the remaining promises deliver eligibility, settlement
at nominal, reels for restoration and insertion sensitivity.
See Legs. -/
class LegService : Prop where
  ready : deck.Open
  clear {s k x m} :
    (camera s).Money x 1 → CoupledStages.banner.Loud m k
      (PolarPhase.pr 404) → Playbill.Cleared s k (script x m)
  reference (m) : Repinning.Cash (camera sg).dial (supplement 0 (script 0 m)) rg
  reel {k c i} :
    deck.Issue k c → i < nodeN → ∀ s,
    Playbill.Reel s k i (slot i) (legs i c) ∧ Prelude i (slot i) (deck.action i k c)
  insertion {i c a} :
    deck.Trial roundE c → i < nodeN → ‖a‖ ≤ rc / rg →
    Matched (slot i) (deck.action i roundE (c 0)) (deck.action i roundE (c a))

end

/-!
## Assembling a show

Inputs: finished stage on the station piece, charged against the
legs' extras; comparisons between stages at the Ghost cut. Join
via the path geometry on T1. Not assuming the restored Euler
property of any motion other than those pieces. For the final
estimates we compare *through the insertion cut* on each piece;
those shorter-cut motions need not themselves stitch.
-/

section

variable [Scale] [p : Params]

/-- Inputs for show assembly: script (also used to play the early legs),
resident pack candidate, and station pieces (the shorter cuts used
only for comparisons). -/
structure Take where
  c : Script
  x : Repinning.Pack
  station : Cut → Film

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]
  [ReferenceMotion.Plate] [Address] [CoupledStages.StageGeometry]

/-- Any piece. -/
def Take.film (a : Take) (i : ℕ) : Cut → Film :=
  if i < nodeN then legs i a.c else a.station

/-- Assembled show. Only uses the cut being played. -/
def Take.play (a : Take) (s : CoupledStages.Stage) : Show where
  c := a.c
  x := a.x
  Y := stageRoll.join (fun i => a.film i s.cut)

/-- The Ghost cut (Duo station evaluated there, using Duo candidate). -/
def Compared (g f : Take) : Prop :=
  Matched dates (g.station roundE) (f.station roundE) ∧
  ∀ i, i < nodeN → Matched (LaunchDepth.Track.pairBand t1 i) (legs i g.c roundE) (legs i f.c roundE)

variable [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]

/-- Core support for active slots through the show. -/
def Tight (s : CoupledStages.Stage) : Prop :=
  ∀ i : Slot 16, i.succ ≤ s.cut →
    ∀ z ∈ CoupledStages.banner.S, CoupledStages.banner.Active i z → z.1 ∈ mark s

/-- The station is launched and settled, accounting for the legs.
We do not need it to be the output of a solver. -/
structure Released (s : CoupledStages.Stage) (a : Take) : Prop where
  cleared : Cleared s s.cut a.c
  shore : Tight s
  screened : Screened s s.cut a.station
  tour (ξ) :
    Tour t1 nodeN house (mark s) WindingPlacement.gate₁ (pulse s.cut a.c ξ)
      (view (a.station s.cut) ξ) a.x 0
  cheap : Repinning.Cheap s.launch.dial a.x
  pinned : a.x.Pinned
  pin : Repinning.Pin s.launch.dial a.x
  paid (ξ) : Repinning.request a.x =
    charge house (view (a.station s.cut) ξ) (light₁ nodeN) + deck.fees s.cut a.c -
      Repinning.emit Repinning.Base.source

/-- Gluing to the early legs; agreement for the supplied station.
See Montage. -/
class ConsistentContinuation : Prop where
  staged {s a} : Released s a → Staged s.launch CoupledStages.banner s.cut (a.play s)
  station {s a} : Released s a →
    EqOn ((a.play s).Y nodeN) (a.station s.cut) (alcove dates)
  final {g f} : Released sg g → Released sp f → Compared g f →
    Final CoupledStages.banner (g.play sg) (f.play sp)

end

/-!
## The station camera

The batch and pose determine stress, trajectory, and frame on the station
path for each cut. We state the restoration and price promises here.

These are usable on candidates, not just the final solved states; in
particular the candidate must give valid motion kinematics so velocities
can be read from the displacement symbols.
-/

section

variable [Scale] [p : Params]

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages (score world pantry terms)
open Motor

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm] [ReferenceMotion.Plate]
  [JoinedLayer.Page] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
variable [CoupledStages.Calendar] [CoupledStages.StageGeometry]

/-- Batch (through a given cut) to be played through the stack. -/
abbrev StackData := Batch CoupledStages.world.Sym 16

variable (s : CoupledStages.Stage) (x : StressInverse.Pose) (b : StackData)

abbrev projector := Motor.root (camera s) x.v
/-- Root deformation in station symbols. -/
abbrev lens := Motor.motor (camera s) CoupledStages.world x.v

def resolve := NonlinearStack.solve (CoupledStages.score s).stack b

/-- Station trajectory: stack output laid over the root trajectory. -/
def stationFilm (k : Cut) : Film :=
  (CoupledStages.score s).lay (resolve s b k) (projector s x) k

def symbol := NonlinearStack.stress (CoupledStages.score s).stack b

/-- Stress on station. -/
def ticker (k : Cut) : StressInverse.Stress := CoupledStages.world.draw (symbol s b k)

/-- Stress charge, read on reference labels via sliding. -/
def debit (k : Cut) : StressInverse.Stress := slide (camera s) x.v (Playbill.ticker s b k)

variable [Return.Baseline]

/-- Stack ready through a cut and attached to the candidate's root
deformation. -/
structure Exposed (k : Cut) : Prop where
  money : (camera s).Money x rg
  ready : Ready (CoupledStages.score s).stack (CoupledStages.pantry s).stock CoupledStages.terms b k
  root : b.root = Playbill.lens s x

/-- A frame symbol evaluated in physical space on each section. -/
def project (F : DifferentialLayer.Defo CoupledStages.world.Sym)
    (p : Pt) : DifferentialLayer.Defo 𝓡 :=
  CoupledStages.world.pathF p.2 F p.1

/-- Ghost station capture. Y could be the stitched show (provided
it agrees here). -/
structure Print (Y : Film) : Prop where
  pref : DifferentialLayer.DPred ((CoupledStages.score sg).stack.pref roundE)
    ((Playbill.resolve sg b roundE).F roundE)
  near : (CoupledStages.pantry sg).stock.F.B ((resolve sg b roundE).F roundE - b.F roundE)
    (-(CoupledStages.terms.a roundE))
  reads : ∀ p ∈ CoupledStages.world.S, project
    ((Playbill.resolve sg b roundE).F roundE) p = rawFrame Y p
  check : Geo.Ghost.Check Y (project (b.F roundE))

/-- Inputs to assembly. -/
def footage (m : Choir) : Take where
  c := script x m
  x := x.b
  station := Playbill.stationFilm s x b

variable [LaunchLabels.Address] [Repinning.Base] [Slot.Stress]

/-- Settled invoice at the station. -/
def Funded (m : Choir) : Prop :=
  (camera s).ρ x = invoice (camera s) x.v 0 (Playbill.debit s x b s.cut) Slot.tau
    (Repinning.Base.repin x.b.clip, supplement s.cut (script x m))

/-- The supplied choir matches the slot launches. -/
def Hears (m : Choir) : Prop :=
  ∀ i : Slot 16, i.succ ≤ s.cut → Volley.Launch b m i

/-- Restoration, frame prices and insertion sensitivity.
Match estimate here is on the Ghost cut in the longer program's
candidate ball. See Station. -/
class StationService : Prop where
  release {s x b m} : Playbill.Exposed s x b s.cut → Tight s →
    Cleared s s.cut (script x m) → (CoupledStages.flag s).Voices m s.cut →
    Playbill.Hears s b m → Funded s x b m →
    Released s (Playbill.footage s x b m)
  capture {x b Y} : Playbill.Exposed sg x b roundE →
    EqOn Y (Playbill.stationFilm sg x b roundE) (alcove dates) → Playbill.Print b Y
  insertion {x : 𝓡 → StressInverse.Pose} {b a} :
    (∀ z, ‖z‖ < 1 → Playbill.Exposed sp (x z) (b z) roundE) →
    Pulse lot (fun z => (x z).v) →
    Family (Mark.analytic _) (CoupledStages.score sp).stack (CoupledStages.pantry sp).stock b roundE →
    ‖a‖ ≤ rc / rg →
    Matched dates (Playbill.stationFilm sp (x 0) (b 0) roundE) (stationFilm sp (x a) (b a) roundE)

end

/-!
## The camera in motion
-/

variable [Scale] [p : Params]

open CoupledStages
open Motor

/-- Velocity allowance throughout. -/
abbrev float := StressInverse.Tier.E.speed * rg

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm] [ReferenceMotion.Plate]
  [JoinedLayer.Page] [BufferedCylinder.Signal] [BufferedCylinder.Appointment] [Return.Baseline]

section
variable [FarApart] {s : Stage} {x : StressInverse.Pose} (h : (camera s).Money x rg)
include h

lemma mild_of_money : Mild (camera s) x.v float :=
  ⟨by tfast, by change float * StressInverse.Tier.E.speed ^ 4 ≤ 1; tfast, h.speed.loan, h.speed.lit⟩

lemma cheap_of_money : Repinning.Cheap (camera s).dial x.b := by
  have f := h.fee
  change Repinning.Fee _ _ (StressInverse.Tier.E.repin * rg) (StressInverse.Tier.E.issue * rg)
    (StressInverse.Tier.E.diagnose * rg) at f
  exact f.mono (by tfast) (by tfast) (by tfast)

end

variable [CoupledStages.Calendar] [StageGeometry] [OnSet]

lemma matched [Shape] (s) : Matches (camera s) (score s) (pantry s) := by
  rw [← OnSet.desk]
  exact Shape.matched s

lemma service [Shape] [Canteen] (s) :
    Motor.Service (camera s) (score s) (pantry s) :=
  (matched s).service (OnSet.climate s)

end PressureFeedback.Playbill

end

end OAI.MathematicalPhysics.NavierStokes
