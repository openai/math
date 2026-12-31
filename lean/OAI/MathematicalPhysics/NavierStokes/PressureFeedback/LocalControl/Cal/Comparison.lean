module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Panels
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Projection
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.TrialAtmosphere


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LocalControl.Cal

open Analysis.AsymptoticField ChamberPackets IV Set
open scoped FastCol FastVector ContDiff

open ReturnCalibration Coupon

/-! ## Setting

A calibration, for us, uses an adjustment from the tuning solver of
this proof. More precisely, any coupon of that solver. This covers
all matching bills + repins as specified by `Voucher.pay`.

At coupon `c`, use the variation along `FinalInsertion.Surveys.footage c`,
at zero, with magnification `FinalInsertion.magnify`. See `FinalInsertion.Footage`.
We compare through the D-period. Identify through the corresponding
Col span (`era`) the nominal fields to be compared.

We use self velocity `a.source` and total velocity
`a.pack.ambient + a.source` in this span on the nominal plot.
These really are readings on nominal Euler runs. The self field
is the whole-space one induced by the vortex; the total velocity
uses Pack incident histories, and agrees with material
velocity on the run's image. We do **not** differentiate
coordinates or follow moving points when we take variations.

The common base fields are `forecast` (self), `ideal.ambient`
(incident), vorticity curl of the self field.
-/

wvariable Coupon VX.Theater Relay.Helm

abbrev era := VX.Theater.scene.showtime.span

def vort (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  ccurl univ (u t)

def core (t : 𝓡) (y : AsymptoticVector3) := ‖y‖ ≤ 1 ∧ AmbientField.TrajectoryColumnBounds.clearance t y

section
open FinalInsertion MovingDomain Cadence
wvariable FinalInsertion.Footage

/-- Read a picture by a full Euler run. The source through the era
is precisely the self field (no lighting ramp there).
Launch position and Y can contain passive relabelings, not needed:
we will differentiate Eulerian fields. -/
def OnScreen (a : Picture) : Prop :=
  ∃ Y : SupplementaryPaths.Motion, ∃ g H,
    SupplementaryPaths.LaunchedMotion (LaunchDepth.Track.screen t2 0) arena pen
      (t2.start 0) g (a.start 0) Y H 0 ∧
    EqOn H a.pack.ambient (LaunchDepth.Track.screen t2 0) ∧
    (∀ t ∈ (LaunchDepth.Track.screen t2) 0, ∀ x ∈ arena,
      Repinning.Safe t (Y (t, x)) ∧ core t (Y (t, x))) ∧
    (∀ t ∈ (LaunchDepth.Track.screen t2) 0, a.source t =
      SupplementaryPaths.light₂ 0 t • SupplementaryPaths.aura arena Y t) ∧
    EqOn a.source (SupplementaryPaths.aura arena Y) era ∧
    ∀ t ∈ era, vort a.source t =
      MovingDomain.put arena (MovingDomain.freeze Y t)
        (MovingDomain.curlAt (MovingDomain.freeze Y t) (MovingDomain.freeze (MovingDomain.dot Y) t))

def Magnified (f : 𝓡 → AsymptoticVector3) (a : AsymptoticVector3) : Prop :=
  HasDerivAt f (magnify⁻¹ • a) 0

open Surveys

/-- Identify adjustment, self velocity and vorticity through
runs. Use together with `Footage`. -/
class Setting : Prop where
  nonzero : magnify ≠ 0
  dark : ∀ t ∈ Ports.hours, t ∉ (LaunchDepth.Track.screen t2) 0 → SupplementaryPaths.light₂ 0 t = 0
  era : Cal.era ⊆ (LaunchDepth.Track.screen t2) 0
  light : ∀ t ∈ Cal.era, SupplementaryPaths.light₂ 0 t = 1
  reg (c) : RegularOn (fun p => (footage c p.1).source p.2.1 p.2.2)
    (Metric.ball 0 1 ×ˢ (Ports.hours ×ˢ univ))
  screen {a} : Picture.Shows a → OnScreen a
  velocity (c) : ∀ t ∈ Ports.hours, ∀ y,
    Magnified (fun z => (footage c z).source t y) (estimate c t y)
  curl (c) : ∀ t ∈ Ports.hours, ∀ y,
    Magnified (fun z => vort (footage c z).source t y) (vort (estimate c) t y)
  air (c) : ∀ t ∈ Ports.hours, ∀ y,
    Magnified (fun z => (footage c z).pack.ambient t y) ((bid c).incident t y)
end

/-!
## The adjustment including the launch and the warm-up

* `Setup`, `Shift`: a single smooth Euler solution and an adjusted
  nominal solution (first variation, momentum formulation),
  from warm launch through the end of the slot. "Compact" here
  means bounded support. Both solutions are on the
  physical positions; incident fields from `ideal`, `bid`.
  Only behavior near support matters in the equations: it's
  where these fields are nonsingular that we're describing the flow.
  Self contribution is the whole-space one (for momentum, Leray
  projection — velocity corresponding to the curl of the momentum).
* This identifies `forecast`, `estimate` — in particular the
  emissions being used in both matching equations:
  zero before launch; self fields with lighting from launch on.
  So between this and `Setting`: through the D period (`era`),
  these are the self fields themselves, base and variation, and are
  also as read by the nonlinear solver and its variations along plots.
  No need to identify early launch via differentiating a nonlinear
  solution map 1:1 with fixed labeling (or recover a self field from a
  ramp going through zero).
* Warm launch is via the scalar potentials on this *same* claim:
  see `Burns`, `Lights` and `LaunchTable`. Profiles given through
  calibration knobs represent these (`Loads`). Even the deep Euler
  comparator of bookings (base) and visits to these knobs (matching
  first variation, with scaling) agrees, by representation, with
  these adjusted nominal fields through the **whole** warm leg.
  For persistent comparison to prepared viscous evolution
  see `Compared` (through D).
-/

section
open Function Cadence Entry
open scoped Matrix

wvariable Installed HarmonicTransfer.BufferedCylinder.Day
  HarmonicTransfer.BufferedCylinder.Hall Encore Act Repinning.Base

/-- Total velocity of the extended **nominal** solution. -/
def baseFlow (F : Fire) (t : 𝓡) :=
  ideal.ambient t + NearlyInternal.cBs (F.w t)

/-- The launch chart and timeline.

Read `S.I` (warm-up) then `era`, both on screen
(here and `Setting`). Thus through the closed end
`Slot.last`. The chart is in split labels as for
`Entry.Burns`: aperture `S.D` is open; core labels
`S.A`. Seats gives representation through real deep
time in these same coordinates. -/
structure LaunchTable (S : Stove) : Prop where
  launch : S.s = t2.launch
  middle : S.f ≤ HarmonicTransfer.Slot.last
  late : era = Icc S.f HarmonicTransfer.Slot.last
  early : S.I ⊆ (LaunchDepth.Track.screen t2) 0
  times : IsOpen (LaunchDepth.Track.screen t2 0)
  seated : Seats (fun i => (panel i).b) (fun i => (panel i).P) S
  zone (t) : S.zone t = {x | ‖x‖ ≤ 1}
  chart : RegularOn (uncurry S.T) (univ ×ˢ S.D)
  det (t) : ∀ x ∈ S.D, (jacobianWithin univ (S.T t) x).det = 1
  image (t) : ∀ x ∈ S.D, ‖S.T t x‖ ≤ 1
  setting : ∀ t ∈ S.I, ideal.ambient t = S.H t

abbrev programs := fun i => (panel i).P

abbrev replays (k : RepresentativeSequence ChamberPersistence.Booking) := fun i => (k i).x.E

wvariable HarmonicTransfer.Return.Baseline

/-- Smooth, compact source (vorticity or momentum). -/
structure Developed (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn (uncurry f) (LaunchDepth.Track.screen t2 0 ×ˢ univ)
  safe {t y} : t ∈ (LaunchDepth.Track.screen t2) 0 → f t y ≠ 0 → Repinning.Safe t y ∧ core t y

/-- Nominal vorticity. The Euler equation here is for late times;
for early times it's part of `Burns`. -/
structure Setup (S : Stove) (F : Fire) : Prop where
  start : Burns S F
  developed : Developed F.w
  div : ∀ t ∈ era, cdiv univ (F.w t) = 0
  eqn : ∀ t ∈ era, ∀ y,
    let v := baseFlow F t
    dirDerivWithin univ 1 (F.w · y) t + dirDerivWithin univ (v y)
      (F.w t) y = dirDerivWithin univ (F.w t y) v y
  self : ∀ t ∈ (LaunchDepth.Track.screen t2) 0, forecast t =
    SupplementaryPaths.light₂ 0 t • NearlyInternal.cBs (F.w t)
  cold : ∀ t ≤ t2.launch, forecast t = 0
  profile : Loads S F.ψ (fun i => (panel i).profile (panel i).base)
  visits {k : RepresentativeSequence ChamberPersistence.Booking} : (Ev i, (rig i).accepts (k i)) →
    Mimics programs F.w (fun i => (replays k i).ω) ∧
      Sounds programs (fun t => NearlyInternal.cBs (F.w t)) (fun i => (replays k i).ω)

/-- Momentum solution of the linearized equation for a calibration.
Again early (`Lights`) then late. -/
structure Shift (S : Stove) (F : Fire) (c : Code) (K : Spark) : Prop where
  start : Lights S F K
  developed : Developed K.π
  silent : ∀ t ∈ S.I, (bid c).incident t = 0
  eqn : ∀ t ∈ era, ∀ y,
    let v := baseFlow F t
    dirDerivWithin univ 1 (K.π · y) t + dirDerivWithin univ (v y) (K.π t) y +
        (jacobianWithin univ v y)ᵀ *ᵥ K.π t y =
      (NearlyInternal.cLeray (K.π t) y + (bid c).incident t y) ⨯₃ F.w t y
  self : ∀ t ∈ (LaunchDepth.Track.screen t2) 0, estimate c t =
    SupplementaryPaths.light₂ 0 t • NearlyInternal.cLeray (K.π t)
  cold : ∀ t ≤ t2.launch, estimate c t = 0
  profile {Z : ∀ i, (panel i).Knob} : Represents Z (Coins.bid c) →
    Loads S K.ψ (fun i => (panel i).profile (Z i))
  visits {Z : ∀ i, (panel i).Knob} : Represents Z (Coins.bid c) →
    ∀ {k : RepresentativeSequence ChamberPersistence.Booking}
      {r : RepresentativeSequence ℝ}, (Ev i, (rig i).Visit (Z i) (k i) (r i)) →
      BridgeSpark programs K r (replays k)

/-- Calibration including the warm-up. -/
class Preroll : Prop where
  solution : ∃ S F, LaunchTable S ∧ Setup S F ∧ ∀ c, ∃ K, Shift S F c K

end

/-! ## Extensions and alignment

Read total velocity with these incident fields:

* nominal: `Cage.Cloud.H`; real: exactly D's nominal atmosphere;
* calibration: panel; real: panel `.per`.

Both agree with Pack on the core; the latter agrees
even for all points coming from D's workspace. Through both
regions these conventions also read as billed Pack formulas,
up to very high power clearance of payload residuals (`Glazed`).

Alignment also checks the D nominal self velocity and vorticity:
they already correspond to the base K motion.
-/

wvariable Installed Repinning.Base

def Times (T : RepresentativeSequence ℝ) := Ev i, T i ∈ (rig i).s.I

def Samples (T : RepresentativeSequence ℝ) (t : 𝓡) := Times T ∧ Represents T t

abbrev InBox (X : RepresentativeSequence R3) := Ev i, X i ∈ perBox (rig i).s.L

/-- Representation on D's box (at actual times, including endpoints). -/
def Echoes (U : RepresentativeSequence VX.Field) (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3) :=
  ∀ ⦃T t X x⦄, Samples T t → VRep X x → InBox X →
    VRep (fun i => U i (T i) (X i)) (u t x)

def inside (x : AsymptoticVector3) := ‖x‖ < Real.exp ((inferInstance : Params).S 218)

/-- Representation in the inner region, using incident extensions
(and before the velocity kernel truncation matters). -/
def Inner (U : RepresentativeSequence VX.Field) (u : 𝓡 → AsymptoticVector3 → AsymptoticVector3) :=
  ∀ ⦃T t X x⦄, Samples T t → VRep X x → inside x →
    VRep (fun i => U i (T i) (X i)) (u t x)

/-- The same nominal motion behind real preparation
(with incident extension convention above); times
and regions of comparison. -/
class Aligned : Prop where
  all_times {T} : Times T → ∃ t : 𝓡, Represents T t
  span : era = {t | ∃ T, Samples T t}
  box {X} : InBox X → ∃ x, VRep X x
  inner {X x} : VRep X x → inside x →
    InBox X ∧ (Ev i, ‖X i‖ ≤ (rig i).s.L / 100)
  work {T X} : Times T →
    (Ev i, X i ∈ ChamberPersistence.workspace (rig i).c (rig i).f (T i)) →
    ∃ x, VRep X x ∧ inside x ∧ ∀ t, Represents T t → AmbientField.TrajectoryColumnBounds.Glazed t x
  core {t x} : Cal.core t x → inside x
  glazed : ∀ t ∈ era, ∀ x, Cal.core t x → AmbientField.TrajectoryColumnBounds.Glazed t x
  base : Inner (fun i => (rig i).s.H) Cage.Cloud.H
  panel (c) : Inner (air c).per (air c).wind
  curl : Echoes (fun i => (rig i).s.w) (vort forecast)
  self : Inner (fun i => ChamberPersistence.selfField (rig i).s.L (rig i).s.w) forecast

/-! ## Comparison

Actual accuracy through a power threshold. We give it directly for
the model, and for physical variations under D, with the same
quantifiers as D. Use the `π` handed out for a visit. (In
particular, one can then use this π for a direct launch.)
-/

open VX (Field)

/-- Real representative of adjusted nominal vorticity on the entire
period and through the chamber box; space-time derivatives affordable
to order two. No PDE required. -/
structure Version (c : Code) (w : RepresentativeSequence Field) : Prop where
  curl : Echoes w (vort (estimate c))
  regular : Ev i, ContDiff ℝ 2 (Function.uncurry (w i))
  smooth : ∃ b, Ev i,
    JetBoundOn 2 1 1 (Function.uncurry (w i)) ((rig i).s.I ×ˢ perBox (rig i).s.L) (scalePower b i)

section
variable {u : Index} (R : Rig u)

/-- Compare `(w, wind h plus self field BS(w))` to `(w', total v')`
at fixed physical points. Moment comparison, including time Lipschitz,
is in `ChamberPersistence.Tracks`: vorticity probes, as for smooth separated tests.
Thus also outward/inward smooth readings via `Rig.Moments`. -/
structure Agree (h w w' v' : Field) (ε : ℝ) : Prop where
  velocity : ∀ t ∈ R.s.I, ∀ x ∈ ChamberPersistence.workspace R.c R.f t,
    ‖v' t x - (h t x + ChamberPersistence.selfField R.s.L w t x)‖ ≤ ε
  regular : ∀ t ∈ R.s.I, Continuous (w t)
  regular' : ∀ t ∈ R.s.I, Continuous (w' t)
  moment : ChamberPersistence.Tracks R.s (w' - w) ε

/-- Accuracy for this model launch with this wind, and for the
corresponding scaled first variations as in D. Use `PanelAir` and
`Factory` for realization (in particular visits and direct at scale 1). -/
structure Match (π : R3 → R3) (h w : Field) : Prop where
  model :
    let m := ChamberPersistence.model R.c R.f π h
    Agree R h w (ChamberPersistence.wave R.s R.f m)
      (ChamberPersistence.incoming R.s R.f h m) (u.bank.big 970)⁻¹
  actual : ∀ l q d n r, ChamberPersistence.Reel R.s l d n →
    ChamberPersistence.Reads R.s R.c R.f l q n →
    ChamberPersistence.Pairs R.c q r π → ChamberPersistence.Target R.s R.c R.f (r • l.A₁) h →
    Agree R h w (r • n.w₁) (r • ChamberPersistence.first R.s l n) (u.bank.small 985)⁻¹

end

/-- The velocity induced by the representative (truncated BS)
represents the adjusted self velocity out to radius `L / 100`.
In particular on the entire inside region. -/
def Feeds (c : Code) (w : RepresentativeSequence Field) :=
  ∀ ⦃T t X x⦄, Samples T t → VRep X x → (Ev i, ‖X i‖ ≤ (rig i).s.L / 100) →
    VRep (fun i => ChamberPersistence.selfField (rig i).s.L (w i) (T i) (X i)) (estimate c t x)

/-- Smooth apertures of this same velocity. All times through
the period for the outgoing slot, receiving times for the inward slot. -/
def Apertures (c : Code) (w : RepresentativeSequence Field) :=
  let v i := ChamberPersistence.selfField (rig i).s.L (w i)
  ∀ ⦃T t⦄, Samples T t →
    Represents (fun i => (rig i).outward (v i) (T i)) (Repinning.send (estimate c t)) ∧
    ((Ev i, T i ∈ (rig i).B.obs) →
      Represents (fun i => (rig i).inward (v i) false (T i)) (Repinning.receive t (estimate c t)))

/-- Any version, any representative knob (`exists_rep` provides one).
Eventually the knob is affordable, so visits are available
with r = 1, even at the same baseline as other canonical visits.
Corresponding to any such visit — in fact, any visit, no matter what r — there is
a model launch π, giving the comparison. -/
class Compared : Prop where
  version (c) : ∃ w, Cal.Version c w
  feeds {c w} : Cal.Version c w → Feeds c w ∧ Apertures c w
  compare {c w} {Z : (i : ℕ) → (rig i).panel.Knob} :
    Cal.Version c w → Represents Z (Coins.bid c) →
      Ev i, ‖Z i‖ ≤ (index i).P 856 ∧
      ∀ k r, (rig i).Visit (Z i) k r →
        ∃ π, ChamberPersistence.Qualified (rig i).s (rig i).c (rig i).f k r π ∧
          Cal.Match (rig i) π ((air c).per i) (w i)

end PressureFeedback.LocalControl.Cal

end

end OAI.MathematicalPhysics.NavierStokes
