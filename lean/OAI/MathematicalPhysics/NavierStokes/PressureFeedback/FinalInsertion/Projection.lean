module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertionProbe
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Station
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.DiagnosticRightInverse
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.PicardRelabeling
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching.Service
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.ShortTimeLaunchEstimates


open OAI.Analysis.AsymptoticField.AnalyticBall OAI.Analysis.AsymptoticField.AnalyticDisc
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open Cadence PortEnvironment LayerMatching WindingPlacement LaunchLabels ReferenceMotion
open BufferedCylinder (Day Hall)
open scoped Matrix Matrix.Norms.Elementwise

section

variable [Scale] [p : Params]

section

abbrev Pt := 𝓡 × XA

structure Warm where
  launch : LayerMatching.Cast (Fin 19) 16
  player : ℕ → LayerMatching.Player (Fin 19)

structure Picture extends Warm where
  Y : Pt → AsymptoticVector3
  pack : Repinning.Pack

/-- The nominal picture. -/
class Nominal where
  picture : Picture

/-- The shift of labels used on
the station; this one shift is used across *all* pictures — only
afterwards, to get one sealed nominal motion, is there a second tour. -/
class Handoff where
  bias : 𝓡 → AsymptoticVector2

variable [Room] [Stage] [Gates]

/-- Launch potential with independent angle. -/
def Warm.potential (w : Warm) : XA → 𝓡 :=
  (flag false).total w.launch.π w.launch.m 17

/-- At phase offset. -/
def Warm.start (w : Warm) (β : Ang) : AsymptoticVector3 → 𝓡 :=
  LayerMatching.potential (flag false) 17 w.launch β

/-- Observe a motion in offset convention. -/
def watch {α : Type} (f : Pt → α) (x : Pt) : α :=
  f (x.1, x.2.1, Stage.reed.phase x.2.1 + x.2.2)

end

/-!
## Booking the extras

Including a short local run at V; usable also for actuators.
Use the envelope of potential support for this solve, and the
smaller holder of launch curl later when restricting to the annulus.
The potential itself need not lie in that smaller holder!
-/

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [Address] [VorticityPreparation.LaunchDepth.Cabinet]
  [Material.Farm] [Plate]
variable [Room] [Stage] [Gates]

abbrev arena := yard 8
abbrev pen := yard 7.2 ∩ eraCore
abbrev vault := shelf ∩ eraCore

def stint (i : ℕ) := if i <
    nodeV then (LaunchDepth.Track.pairBand t2) i else (LaunchDepth.Track.shortBand t2) i

def extra (i : ℕ) := Studio.two.make vault width (p.B 807) i (stint i)

/-- Rates and supports of the slow planar wave potential.
`dirs` here meaning purely spatial widths. -/
structure Slow (π : AsymptoticVector3 → 𝓡) : Prop where
  reg : Regular π
  jet (x) : JetBound (flag false).xdirs π x (exp (p.B 797))
  shell : Function.support π ⊆ vault
  spin : Function.support (ccurl univ fun x => π x • asymptoticUnitVec 2) ⊆ pen

/-- All voices have the cheap price for deep launches. -/
structure Opens (f : Cast (Fin 19) 16) : Prop where
  slow : Slow f.π
  loud : (flag false).Loud f.m 17 (exp (p.B 807))

/-- Widths and readiness of every estate. -/
class Ready : Prop where
  blue {i} : i ≤ nodeV → (extra i).Blue t2 i gate₂ width (Studio.two.j i)
  pass {i} : i ≤ nodeV → Pass (flag false) (extra i)
  seed {π} : Slow π → ∀ {i}, i ≤ nodeV → (extra i).Seed π
  dirs : (flag false).xdirs = WindingPlacement.window width⁻¹ (R₂ nodeV ^ 2)⁻¹

/-- Tameness in the probe angle. -/
def Tuneful (Y : Pt → AsymptoticVector3) (S : Set Pt) : Prop :=
  ∀ y ∈ S, ∀ k, StdBandR (fun ξ => Y (y.1, y.2.1, y.2.2 + Pi.single 18 ξ) k)

namespace Warm

structure Runs (w : Warm) : Prop where
  opens : Opens w.launch
  earned {i} : i ≤ nodeV → Earned (extra i) (flag false) 17 w.launch (w.player i)

structure Spool (w : Warm) : Prop extends Runs w where
  tame {i} : i ≤ nodeV → Tuneful (w.player i).Y ((extra i).stage (flag false)).S

/-- Analytic family, also with compact variation of launch.
(Component π does not move.) -/
structure Roll (w : 𝓡 → Warm) : Prop where
  spool : ∀ z, ‖z‖ < 1 → Spool (w z)
  fixed : ∀ z, ‖z‖ < 1 → (w z).launch.π = (w 0).launch.π
  m (i) : ∀ x ∈ (flag false).S, Disc (fun z => (w z).launch.m i x)
  recital {i} : i ≤ nodeV → Recital (extra i) (flag false) (fun z => (w z).player i)

end Warm

/-!
## Projecting each picture

Each warm leg can be used on its full local piece, including overlap.
Each picture includes a full run on station. `source` is the true wind
for emission accounting: use the pieces directly on their footprints
in the whole itinerary.

* `Archive`: can splice. Fit, agreement and placement.
* `Warm.Slices`: per piece runs on the arena.
* `Picture.Shows`: the picture as received from K.
* `Picture.Roll`: analytic family.

Use offset convention for VV output (`VR.Footage`, `carriage`
and `station`, hence also `leg` and `piece`); still phase
convention for the station function `a.Y` itself.
-/

variable [Return.Baseline]

abbrev dial := Launch.K.dial

def Warm.footage (w : Warm) (i : ℕ) : VR.Footage :=
  ⟨watch (w.player i).Y, 0⟩

abbrev Warm.leg (w : Warm) (i : ℕ) := VV.seat (w.footage i)

/-- Useful also without a station motion (e.g., actuators). -/
structure Warm.Slices (w : Warm) : Prop where
  hop {i} : i ≤ nodeV → ∀ β,
    SupplementaryPaths.Hop t2 i (stint i) arena pen gate₂ (w.start β) (w.leg i β)
  safe {i} : i ≤ nodeV → ∀ y ∈ ((extra i).stage (flag false)).S,
    Repinning.Safe y.1 ((w.player i).Y y)
  drive : VV.Drive .second width w.leg
  aura {i} : i ≤ nodeV → ∀ β,
    EqOn (SupplementaryPaths.aura arena (w.leg i β))
      (SupplementaryPaths.aura Address.disk (w.leg i β)) (stint i)

/-- Discharge position paid in the true placement. -/
def span := LaunchDepth.Track.screen t2 nodeV
def floor : World (Fin 19) :=
  { Room.world with U := span, W := arena }

variable [Handoff]

abbrev port := gate₂ nodeV ∘ VV.shift Handoff.bias

namespace Picture
variable (a : Picture)

def carriage (u : Pt → AsymptoticVector3) : VV.Carriage :=
  { Ω := arena
    bias := Handoff.bias
    localY := a.toWarm.footage
    station := ⟨watch a.Y, u⟩ }

def station (β : Ang) : SupplementaryPaths.Motion :=
  fun z => watch a.Y (z.1, z.2, β)

def piece (β : Ang) (i : ℕ) :=
  if i < nodeV then a.toWarm.leg i β else a.station β

/-- Source at zero offset. -/
def source : TwoRegionControl.Wind :=
  fun t => SupplementaryPaths.light₂ 0 t •
    SupplementaryPaths.aura arena (a.piece 0 (VV.route.select 0 t)) t

variable [Repinning.Base]

/-- Run acquired through a full K solve. -/
structure Shows : Prop where
  spool : a.toWarm.Spool
  cheap : Repinning.Cheap dial a.pack
  pin : Repinning.Pin dial a.pack
  run (β) : SupplementaryPaths.LaunchedMotion span arena pen (t2.start nodeV) port
    (a.start β) (a.station β) (a.pack.shorter t2 nodeV) 0
  safe : ∀ y ∈ floor.S, Repinning.Safe y.1 (a.Y y)

  nice : floor.Nice a.Y
  tame : Tuneful a.Y floor.S
  gate : ∀ y ∈ Room.world.S, ∀ i b, y.2 ∈ (flag false).gate i b →
    a.Y (y.1, y.2.1, y.2.2 + b) = a.Y y
  quiet : ∀ y ∈ floor.S, y.2.1 ∉ Room.core →
    ∀ θ, a.Y (y.1, y.2.1, θ) = a.Y y

  probe : Probe (flag false).S (a.launch.m 16)
    (exp (p.B 842 - p.B 900 / 2))

structure Roll (f : 𝓡 → Picture) : Prop where
  shows : ∀ z, ‖z‖ < 1 → (f z).Shows
  warm : Warm.Roll (fun z => (f z).toWarm)
  y : ∀ y ∈ floor.S, Disc (fun z => (f z).Y y)
  pack : Repinning.Pack.Plot (fun z => (f z).pack)

structure Plays : Prop where
  fit (u) : (a.carriage u).Fit width
  plays (u β) : (a.carriage u).Plays pen (a.start β) a.pack β
  source_patch : ∀ i, i ≤ nodeV → ∀ t ∈ VV.route.patch 0 i,
    a.source t = SupplementaryPaths.light₂ 0 t • SupplementaryPaths.aura arena (a.piece 0 i) t

end Picture

variable [Repinning.Base]

/-- Can splice every such run. -/
class Archive : Prop where
  slices {w : Warm} : w.Runs → w.Slices
  plays {a : Picture} : a.Shows → a.Plays

end

/-!
## K columns from analytic families

Together with nominal `Shows` and `Archive`, this is the interface
to linearization in VX. Use the nominal second tour for placing
supports after differentiation, not the columns' own tours.

* Calibration columns stored as a family indexed by Hinge coupon.
  Receipts at the stationary nominal K solution produce exactly such
  analytic families.
* Actuator: arbitrary eligible tiny pulse prescribed; uses just the
  warm solve. Matching through neighbor legs as usual.

In each case the tangent data are a fixed scalar times pointwise
derivatives.
-/

section

variable [Scale] [p : Params]

open ReturnCalibration

/-- Inline data for accessing the coupon plots. -/
class Surveys [Coupon] where
  footage : Coupon.Code → 𝓡 → Picture

/-- Calibration derivation multiplier. The analytic plot uses
*solve radius* testing on its inverse scale. -/
def magnify := cpowN (2 * Master.toll 1 + p.B 810)

/-- Actuator derivation multiplier. The analytic plot uses *warm*
testing on its inverse scale. -/
def sparkPrice := cpowN (p.B 853 - p.B 900 / 2)

def Warm.letter [Room] [Stage] [Gates] (a : 𝓡) (w : 𝓡 → Warm) : XA → 𝓡 :=
  a • Motor.change (fun z => (w z).potential)

/-- Letter sent for calibration. -/
def letter [Coupon] [Room] [Stage] [Gates] [Surveys] (c : Coupon.Code) : XA → 𝓡 :=
  Warm.letter magnify (fun z => (Surveys.footage c z).toWarm)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [Address] [VorticityPreparation.LaunchDepth.Cabinet]
  [Material.Farm] [Plate]
variable [Room] [Stage] [Gates]

variable [Handoff] [Nominal] [Repinning.Base] [Return.Baseline]

/-- Actuation tests only use warm plots. -/
class Actuate : Prop where
  plot {m} : Pulse m → ∃ w, Warm.Roll w ∧ w 0 = Nominal.picture.toWarm ∧
    Warm.letter sparkPrice w = spark m

variable [Coupon] [Surveys]

/-- All calibration bids and estimates arise from true Euler
plots at one common picture. -/
class Footage : Prop where
  shows : Nominal.picture.Shows
  dial : Coupon.dial = FinalInsertion.dial
  ideal : Coupon.ideal = Nominal.picture.pack
  forecast : Coupon.forecast = Nominal.picture.source
  survey (c) : Picture.Roll (Surveys.footage c)
  zero (c) : Surveys.footage c 0 = Nominal.picture
  bid (c) : HasSlope (fun z => (Surveys.footage c z).pack)
    (magnify⁻¹ • Coupon.bid c)
  estimate (c) : Coupon.estimate c =
    magnify • (fun t => Motor.change (fun z => (Surveys.footage c z).source t))
  joint (c) : RegularOn (fun q => (Surveys.footage c q.1).source q.2.1 q.2.2)
    (Metric.ball 0 1 ×ˢ (Ports.hours ×ˢ univ))

end

/-!
## Nominal receipts

Clearance of the slow launch component. Spread through all angles,
on the warm pieces before transfer. And on the probe circle a stronger
Fourier decay receipt; this time also on station. Use at fixed phase
in all other angles; thus also available at any fixed offsets.

`read` covers observing split horizontal coordinates, including
relative to a fixed reference.
-/

section

variable [Scale] [p : Params]

open Nominal

def Spectral (S : Set Pt) (f : Pt → AsymptoticVector3) : Prop :=
  ∀ y ∈ S, ∀ k, VR.Decay (fun z => f (VR.cycle y z) k)

def Audible (S : Set Pt) (f : Pt → AsymptoticVector3) : Prop :=
  Spectral S f ∧ Spectral S (dirDerivWithin univ (1, 0, 0) f)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [LaunchLabels.Address]
  [Material.Farm] [ReferenceMotion.Plate] [VorticityPreparation.LaunchDepth.Cabinet]
variable [Room] [Stage] [Gates] [Nominal]

abbrev audience (i : ℕ) := ((extra i).stage (flag false)).S

class Recorded : Prop where
  «seal» : VorticityClearance.Seal picture.launch.π
  spread {i} : i ≤ nodeV → ∀ y ∈ audience i, ∀ θ,
    ‖(picture.player i).Y y - (picture.player i).Y (y.1, y.2.1, θ)‖ ≤
      exp (-p.B 824) / R₂ i
  warm {i} : i ≤ nodeV → Audible (audience i) (picture.player i).Y
  station : Audible floor.S picture.Y
  read {i f} : i ≤ nodeV → (extra i).Reader f →
    (∀ x ∈ (extra i).Ω, ‖f x‖ ≤ VR.price) →
    ∀ y ∈ audience i, VR.Decay (fun z => f ((picture.player i).q (VR.cycle y z)))

end

/-!
## Arena inclusions
-/

section

variable [Scale] [p : Params]

section

wvariable Location

lemma room_arena : Room.world.W ⊆ arena := by rw [Location.W]; exact inter_subset_left
lemma room_pen : Room.core ⊆ pen := by rw [Location.core]; exact inter_subset_left

end

section
wvariable Plate.OnScreen

theorem arena_disk : arena ⊆ Address.disk :=
  (yard_band (by norm_num)).trans
    (Plate.OnScreen.front.contains.trans Plate.OnScreen.front.sub)

end

omit p in
lemma pen_arena [BufferedCylinder.Day] [Act]
    [Material.Farm] [Address] : pen ⊆ arena :=
  inter_subset_left.trans (yard_mono (by norm_num))

end

/-!
## Joining the nominal K pieces

Choosing *a single second tour*, on the nominal picture. We can do this
before specifying the station's static field `u`. The Eulerian data,
even through the passive gaps after relabeling, do not depend on this
field. They are supplied here by the second tour's `Travel`.

* `Projector.movie` is the resulting joined placement from launch zero;
  through any footprint of a piece its Y is of course that of the piece,
  after a fixed relabel (`Playing.patch`).
* Even without fixing a particular tour, the source reads exactly on
  each piece (`Picture.plays_of`). This is what we use on whole plots.
-/

open VV

section
variable [Scale]

/-- The nominal choice of relabels. -/
class Projector where
  tour : VV.Tour
end

section
variable [Scale] [Params] [Material.Farm] [Stage] [Handoff]

namespace Picture

variable (a : Picture) (u : Pt → AsymptoticVector3)

theorem seat_piece [Act] (β : Ang) (i : ℕ) :
    seat ((a.carriage u).piece i) β = a.piece β i := by
  rw [Carriage.piece_eq, piece]
  split <;> rfl

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [Address] [VorticityPreparation.LaunchDepth.Cabinet]

/-- RollsOut: the data motion for travel do not refer to the static field. -/
theorem all_rolls {a : Picture} {d : Tour}
    (r : (a.carriage 0).RollsOut d) : ∀ u, (a.carriage u).RollsOut d := by
  intro u
  obtain ⟨H, f, h⟩ := r.tour
  have f' : (a.carriage u).Fit H := ⟨f.op, f.range, f.bias, f.drive, f.meet⟩
  exact ⟨⟨H, f', h⟩, r.stays, r.here, r.patch, r.look_through⟩

variable [Room] [Gates] [Repinning.Base]

theorem source_of {d : Tour}
    (v : (a.carriage u).Travel pen (a.start 0) a.pack 0 d)
    {t} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) :
    a.source t = SupplementaryPaths.light₂ 0 t • SupplementaryPaths.aura arena
      (seat ((a.carriage u).movie d) 0) t := by
  obtain ⟨_, _, h⟩ := v.route_ok
  obtain ⟨lb, ub, ht⟩ := h.select_spec (Nat.zero_le _) ht
  have e := v.aura lb ub ht
  rw [a.seat_piece] at e
  exact congrArg (SupplementaryPaths.light₂ 0 t • ·) e.symm

theorem plays_of [Bridge]
    (f : ∀ u, (a.carriage u).Fit width)
    (p : ∀ u β, (a.carriage u).Plays pen (a.start β) a.pack β) :
    a.Plays := by
  refine ⟨f, p, ?_⟩
  obtain ⟨d, r⟩ := Bridge.engage (f 0)
  have v := Bridge.play r (p 0 0)
  obtain ⟨_, _, h⟩ := v.route_ok
  intro i hi t ht
  rw [a.source_of 0 v (h.patch_screen (Nat.zero_le _) hi ht)]
  have e := v.aura (Nat.zero_le _) hi ht
  rw [a.seat_piece] at e
  exact congrArg (SupplementaryPaths.light₂ 0 t • ·) e

end Picture

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [Address] [VorticityPreparation.LaunchDepth.Cabinet]
  [Room] [Gates] [Repinning.Base] [Nominal] [Projector]

open Projector Nominal

abbrev Projector.movie (u : Pt → AsymptoticVector3) := (picture.carriage u).movie tour

class Playing : Prop where
  rolls (u) : (picture.carriage u).RollsOut tour
  travel (u β) : (picture.carriage u).Travel pen (picture.start β) picture.pack β tour

variable [Playing]

theorem Playing.source (u) {t} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) :
    picture.source t = SupplementaryPaths.light₂ 0 t • SupplementaryPaths.aura arena
      (seat (movie u) 0) t :=
  picture.source_of u (travel u 0) ht

theorem Playing.patch (u) {i} (hi : i ≤ nodeV) {t} (ht : t ∈ VV.route.patch 0 i)
    {x} (hx : x ∈ arena) (β) :
    (movie u).Y (t, x, β) = picture.piece β i (t, (tour.rotor i).send x) := by
  rw [← picture.seat_piece u]
  exact (rolls u).patch (Nat.zero_le _) hi (show (t, x, β) ∈ _ from ⟨ht, hx, trivial⟩)

end

theorem thread : WStep (Archive Footage Bridge) (Projector : Playing) := by
  filter_upwards
  intros
  have p := Archive.plays Footage.shows
  obtain ⟨d, r⟩ := Bridge.engage (p.fit 0)
  let this : Projector := ⟨d⟩
  exact ⟨this, ⟨Picture.all_rolls r, fun u β => Bridge.play (Picture.all_rolls r u) (p.plays u β)⟩⟩

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
