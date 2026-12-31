module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Journey
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Harness
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Service


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain SupplementaryPaths Set Cadence PressureFeedback
open BufferedCylinder (Day Hall Signal)
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Paths up to and across the neck

Paper III RX. Timeline interface for staging reactivation.

* Full path of the second track: `t2.screen i`. Routing by a
  Roll with final station at the parking gate (`t2.m`).
* Early portion (`fore`): deployment to end of neck,
  through the launch of path 0 of the first track, with collar.
  Pieces on this portion are exactly Sloop pieces.
* Late portion (`rear`): simply path 0 of the first track, common
  to all these paths. Weather on it uses the *absolute* ambient.

Keep windows and ramp placement here; stitching in other files.
-/

section
open Ports Repinning

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]

def passage : Roll := ⟨t2, t2.m⟩

def fore (i : ℕ) := LaunchDepth.Track.screen t2 i ∩ Sloop.half

abbrev rear := LaunchDepth.Track.screen t1 0

variable [BufferedCylinder.Signal]

/-- Early shutter, before handing off to the late shutter. -/
def ramp (i : ℕ) := light₂ i - light₁ 0

/-- Weather authority through the second winding. -/
structure Spans [Base] [WindingPlacement.Interlude] (x : Pack) : Prop where
  wake : Wake passage x
  row {i} : i ≤ t2.m →
    EqOn (x.shorter t2 i) (fun t => VJet.ceval (Sloop.cmd i t)) (Sloop.piece i)
  back {i} : i ≤ t2.m → EqOn (x.shorter t2 i) x.ambient rear

/-- Dial openings used for exposures. -/
structure Windows (d : Dial) : Prop where
  ok {i} : i ≤ t2.m → (d.clock.restrict (fore i)).OK
  pair {i} : i < t2.m → (d.clock.restrict (LaunchDepth.Track.pairBand t2 i)).OK
  half {i} : i ≤ t2.m → Shutter d (fore i) (ramp i) (Return.fee 300)
  leg {i} : i < t2.m →
    Shutter d (LaunchDepth.Track.pairBand t2 i) (strip light₂ i) (Return.fee 300)

class Itinerary [WindingPlacement.Interlude] [Base] [Return.Baseline] : Prop where
  route_ok : passage.OK encoreW 1
  cover {i} : i ≤ t2.m → (LaunchDepth.Track.screen t2) i = fore i ∪ rear
  rear_suffix : rear ⊆ (LaunchDepth.Track.suffixBand t2) t2.m
  full_back : hours ∩ PortEnvironment.Era.full ⊆ rear
  piece_eq {i} : i ≤ t2.m → Sloop.piece i = passage.piece i ∩ Sloop.half

  open_rear : OpenRep rear
  open_first (i) : OpenRep (fore i)
  ord (i) : (fore i).OrdConnected

  spans {x : Pack} : Pin PortEnvironment.Launch.K.dial x → Spans x
  zero : Spans 0
  windows {d : Dial} : d.OK → Windows d
  lamp₁ : Lighting t1 light₁
  lamp₂ : Lighting t2 light₂

  safe {i} : i ≤ t2.m → ∀ t ∈ fore i, ∀ y, ‖y‖ ≤ 1 → Safe t y
  early {i} : i ≤ t2.m → fore i ⊆ Iio TwoRegionControl.tBack

end

/-! ## The pass

Paper III RX. After fixing the static angular offsets, this is the
short-path data. Through every piece, a stamped Euler trajectory, making a
common purchase: that path's launch has the Cauchy datum encoded by a sealed
axial momentum.

There are two earnings. **Previous**: light coupons on launches before
the comparison depth (nodeV; the station for K). **Next**: earnings from
the comparison launch itself, on the way to the joint with the older
motion. Used checking weather on the *actual* offset (zero), up through
the joint inclusive with a deployment overlap.

This accounting also makes sense during a solve: the pieces may have
been bought from the short solver for a *trial* launch.
-/

section
open Repinning WindingPlacement

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address]

structure Pass where
  π : AsymptoticVector3 → 𝓡
  row : ℕ → SupplementaryPaths.Motion

namespace Pass
variable (r : Pass)

/-- Early trajectory (agreement required on front only). -/
def fast := passage.join r.row

section
variable [BufferedCylinder.Signal] [Return.Baseline]

def prev : Bill := extras nodeV (coupon light₂ workspace r.row)

def «next» : Bill := charge front (r.fast nodeV) (ramp nodeV)

def earned : Bill := r.prev + r.next

end
end Pass

variable [Interlude] [VorticityPreparation.LaunchDepth.Cabinet] [ReferenceMotion.Plate]

abbrev warm := Real.exp (-0.25 * Cadence.delta)

structure Pass.Valid (r : Pass) : Prop where
  «seal» : Seal r.π
  row {i} : i ≤ t2.m → Stamped i r.π (r.row i)

structure Pass.Plot (r : 𝓡 → Pass) : Prop where
  valid {z} : ‖z‖ < 1 → (r z).Valid
  row {i} : i ≤ t2.m → Trail (Sloop.piece i ×ˢ workspace) (fun z => (r z).row i)

end

section
open WindingPlacement LaunchLabels

omit p
variable [BufferedCylinder.Day] [Act] [Address]

theorem lantern_core : lantern ⊆ eraCore :=
  (show lantern ⊆ cars 0.1 from fun _ h => ⟨none, h⟩).trans
    (cars_mono (by norm_num))

theorem spark_inner [Material.Farm] : sparkCore ⊆ yard 7.2 ∩ eraCore :=
  inter_subset_inter (yard_mono (by norm_num)) lantern_core

end

/-! ## Customs

Services on any valid pass, including before solving for the late part of
the trajectory. Match and stitch on the active lanes; bill both kinds of
earnings, including on discs.
-/

section
open Repinning WindingPlacement

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address]
variable [Interlude] [VorticityPreparation.LaunchDepth.Cabinet] [ReferenceMotion.Plate]

class Booth : Prop where
  wax : MovingDomain.Inset (LaunchLabels.Address.disk ∩ active) waxCore
  spark : MovingDomain.Inset front sparkCore
  disk : workspace ⊆ LaunchLabels.Address.disk
  front_open : OpenRep front
  pattern {π} : Seal π → ∀ {i}, i ≤ t2.m → Pattern (LaunchLabels.Address.disk ∩ active) (R₂ i) π

section
variable [Base]

/-- Overlaps and the fast motion. -/
class Express : Prop where
  hop_pair {r : Pass} : r.Valid → ∀ {i}, i < t2.m →
    Hop t2 i (LaunchDepth.Track.pairBand t2 i) workspace sparkCore gate₂ r.π (r.row i)
  hop_short {r : Pass} : r.Valid → ∀ {i}, i ≤ t2.m →
    Hop t2 i (LaunchDepth.Track.shortBand t2 i) workspace sparkCore gate₂ r.π (r.row i)
  patch {r : Pass} : r.Valid → ∀ {i j}, i ≤ j → j ≤ t2.m →
    EqOn (r.fast i) (r.row j) (passage.patch i j ×ˢ front)
  run {r : Pass} : r.Valid → ∀ {x}, Spans x → ∀ {i}, i ≤ t2.m →
    LaunchedMotion (fore i) front sparkCore (t2.start i) (gate₂ i) r.π (r.fast i) (x.shorter t2 i) 0
  coldY {r : Pass} : r.Valid → ∀ {i}, i ≤ t2.m →
    Batched (fore i ×ˢ front) (r.fast i) 1
  coldCurl {r : Pass} : r.Valid → ∀ {i}, i ≤ t2.m →
    Batched (fore i ×ˢ front) (MovingDomain.curlY (r.fast i) (MovingDomain.dot (r.fast i))) cold
  trail {r} : Pass.Plot r → ∀ {i}, i ≤ t2.m →
    Trail (fore i ×ˢ front) (fun z => (r z).fast i)

end

variable [BufferedCylinder.Signal] [Return.Baseline]

/-- Bills on trials and on discs. -/
class Customs : Prop where
  prev {d : Ports.Dial} : d.OK → ∀ {r : Pass}, r.Valid → Cash d r.prev warm
  «next» {d : Ports.Dial} : d.OK → ∀ {r : Pass}, r.Valid → Cash d r.next warm
  earned {d : Ports.Dial} : d.OK → ∀ {r : Pass}, r.Valid → Cash d r.earned warm
  prev_plot {r} : Pass.Plot r → Bill.Plot (fun z => (r z).prev)
  next_plot {r} : Pass.Plot r → Bill.Plot (fun z => (r z).next)
  earned_plot {r} : Pass.Plot r → Bill.Plot (fun z => (r z).earned)
  /-- Any purchase of the previous coupons reads the same. -/
  coupon {r : Pass} : r.Valid → ∀ {i}, i < nodeV → ∀ {Ω K Y}, Holds Ω r.π →
    Hop t2 i (LaunchDepth.Track.pairBand t2 i) Ω K gate₂ r.π Y →
    coupon light₂ workspace r.row i = charge Ω Y (strip light₂ i)

end

/-! ## The cleared stage (RX)

Data: the successful pass and the late motion, at each P-angle offset.
Correctness:

* `Bonded`: the two pieces join; at offset zero the account is right.
  Expressed at the actual history dial used solving for this stage.
* `Clearances`: paths `Cleared.Y` give Euler, Journey, etc.; the
  actual deployment (zero offset) is resident.

`Cleared.Y` works on the active lanes (`front`) for any whole path,
and on the full workspace throughout `rear`. On the parking launch
(`i = t2.m`) it works even through all non-active labels the whole way.

There are also two further services for this motion:
restoring passive labels on longer paths (V through parking),
and sharp activation through winding gates.
-/

section
open Repinning WindingPlacement

abbrev Angle := Yaw PolarPhase.KP

class Cleared where
  pass : Angle → Pass
  tail : Angle → SupplementaryPaths.Motion
  x : Pack

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address]
variable [Interlude] [VorticityPreparation.LaunchDepth.Cabinet] [ReferenceMotion.Plate]
variable [BufferedCylinder.Signal] [Base] [Return.Baseline]
variable [Cleared]

namespace Cleared

def launch (σ : Angle) := (pass σ).π

open Classical in
/-- Full path. Use on the front (and on `rear` on the whole workspace). -/
def Y (σ : Angle) (i : ℕ) : SupplementaryPaths.Motion :=
  fun z => if z.1 ∈ rear then tail σ z else (pass σ).fast i z

abbrev vanguard := Y 0 nodeV

end Cleared

open Cleared

/-- At reactivation. -/
class Bonded : Prop where
  valid (σ) : (pass σ).Valid
  wear (σ τ) {i} : i ≤ t2.m → ∀ t ∈ Sloop.piece i,
    Sloop.Wear workspace i ((pass σ).row i) ((pass τ).row i) t
  tail (σ) :
    MovingDomain.Euler (rear ×ˢ workspace) (rear ×ˢ sparkCore)
      (tail σ) (recv x.ambient (tail σ)) 0
  cage (σ) : ∀ q ∈ rear ×ˢ workspace, ‖Cleared.tail σ q‖ ≤ 1
  overlap (σ) :
    EqOn ((pass σ).row t2.m) (Cleared.tail σ) ((rear ∩ Sloop.piece t2.m) ×ˢ workspace)

  cheap : Cheap PortEnvironment.Launch.Strip.dial x
  pinned : x.Pinned
  bill : Redeems PortEnvironment.Launch.Strip.dial x
    ((pass 0).earned + charge workspace (Cleared.tail 0) (light₁ 0) - emit Base.source)

class Clearances : Prop where
  early (σ) {i} : i ≤ t2.m →
    EqOn (Y σ i) ((pass σ).fast i) (fore i ×ˢ front)
  late (σ i) : EqOn (Y σ i) (tail σ) (rear ×ˢ workspace)
  patch (σ) {i j} : i ≤ j → j ≤ t2.m →
    EqOn (Y σ i) ((pass σ).row j) ((passage.patch i j ∩ Sloop.half) ×ˢ front)
  parking (σ) :
    EqOn (Y σ t2.m) ((pass σ).row t2.m) (Sloop.piece t2.m ×ˢ workspace)

  journey (σ) : Journey passage front sparkCore gate₂ (launch σ) (Y σ) x 0
  parkTour (σ) :
    Tour t2 t2.m workspace sparkCore gate₂ (launch σ) (Y σ t2.m) x 0
  spans : Spans x
  /-- Charge read from the V path itself plus reader's older coupons. -/
  bill :
    emit (deployed light₂ front (Y 0)) =
      (pass 0).prev + charge front vanguard (light₂ nodeV)
  resident : Resident PortEnvironment.Launch.Strip.dial x (deployed light₂ front (Y 0))

end

/-! ## Sunlight at V and sharper winding prices

Replay the early pieces on sharper estates, observing the
activation from V to the next gate. These are the results needed
setting up geometry and the K call.
-/

section
open WindingPlacement PortEnvironment
open Cleared

class Solar where
  color : Color

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address]

/-- Vertical rate on the active lanes, with pair stability under
synchronized shifts. -/
structure Sharpened (Y : SupplementaryPaths.Motion) (t : 𝓡) (Z : ℝ) : Prop where
  jet {a} : a ∈ front →
    JetBound ({d : 𝓡 | ‖d‖ ≤ Real.exp (-p.S 209.5)} ×ˢ window waxX⁻¹ Z⁻¹) Y (t, a) 1
  stable {a b} : a ∈ front → b ∈ front → ∀ v : AsymptoticVector3, ‖hor v‖ < waxX⁻¹ → ‖v 2‖ < Z⁻¹ →
    ‖(Y (t, a + v) - Y (t, b + v)) - (Y (t, a) - Y (t, b))‖ ≤ ‖Y (t, a) - Y (t, b)‖

variable [Solar] [Cleared]

abbrev Solar.sky := Era.sun color

class LightUp : Prop where
  sun : Era.Sun Solar.color
  awake (σ) : Awake Solar.sky (Y σ nodeV)
  path (σ) : ∀ t ∈ (LaunchDepth.Track.screen t2) nodeV ∩
    (LaunchDepth.Track.early t2), Sharpened (Y σ nodeV) t (Era.cap t)

variable [Repinning.Base]
open scoped Matrix

open PortEnvironment.Launch

/-- Path motion laws on the exact domain for the K solver. -/
class Vanguard : Prop where
  law (σ) : MovingDomain.Euler K.domain K.work (Y σ nodeV) (K.air (Y σ nodeV) x) 0
  size (σ) : ∀ q ∈ K.domain, ‖Y σ nodeV q‖ ≤ 1
  cauchy (σ) : ∀ q ∈ K.domain,
    MovingDomain.curlY (Y σ nodeV) (MovingDomain.dot (Y σ nodeV)) q =
      MovingDomain.frame (Y σ nodeV) q *ᵥ WaveMatch.spin (launch σ) q.2
  spark (σ) : ∀ q ∈ K.domain,
    MovingDomain.curlY (Y σ nodeV) (MovingDomain.dot (Y σ nodeV)) q ≠ 0 → q.2 ∈ sparkCore
  tangent (σ) : ∀ q ∈ K.domain,
    let y := Y σ nodeV
    ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 →
      ((MovingDomain.frame y q)ᵀ * Geo.skew y q * MovingDomain.frame y q) i j = 0
  self (σ) : ∀ t ∈ K.clock.dom,
    let y := Y σ nodeV
    MovingDomain.freeze (MovingDomain.glow K.domain y (MovingDomain.dot y)) t = aura front y t

end

/-! ## Through the gaps

The second-track trajectory from V on active lanes. At the
actual angle offset (before K insertion), now carried through all
passives as well, via the jumps of labels across winding gates.
The resulting label price is called rough (distinguishing from
the sharper prices on active lanes).

Each piece agrees after a static volume-preserving relabel with
the same path as used for active lanes; the relation includes
the last piece, with its part crossing into and through the first
track. Keep also the smaller earned bias, as a request we can
issue when extending back after insertion.
-/

section
open WindingPlacement Cleared

class Rough where
  y : SupplementaryPaths.Motion
  rotor : ℕ → VV.Rotor

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Act] [Encore] [VorticityPreparation.LaunchDepth.Cabinet]
variable [Material.Farm] [LaunchLabels.Address]
variable [Repinning.Base] [Cleared] [Rough]

abbrev Rough.bias := (rotor nodeV).bias

open Rough

class Across : Prop where
  bearing {i} : nodeV ≤ i → i ≤ t2.m → VV.Bearing .first (R₂ i) waxX (rotor i)
  start : rotor nodeV = .push bias
  terminal : (rotor t2.m).bias = 0
  relay : VV.Bias VV.Run.second.P (R₂ nodeV) bias

  range : VV.Range workspace
  active : EqOn y vanguard (LaunchDepth.Track.screen t2 nodeV ×ˢ front)
  leg {i} : nodeV ≤ i → i < t2.m →
    EqOn y (VV.relabel (rotor i).send ((pass 0).row i)) (passage.patch nodeV i ×ˢ workspace)
  station :
    EqOn y (VV.relabel (rotor t2.m).send (Y 0 t2.m)) (passage.patch nodeV t2.m ×ˢ workspace)
  run : LaunchedMotion (LaunchDepth.Track.screen t2 nodeV) workspace sparkCore (t2.start nodeV)
    (gate₂ nodeV ∘ VV.shift bias) (launch 0) y (x.shorter t2 nodeV) 0
  glow : EqOn (aura workspace y) (aura front vanguard) (LaunchDepth.Track.screen t2 nodeV)

end

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
