module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Canvas
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Seed
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Setup
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Semiplay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw

/-!
# Clear geometry handoffs

* Premia through raw, short, rough placements. Back through virtual
  launch at V or parking, without K pulses.
* All prices are for the *motion*. For angular regularity of
  the underlying free-angle fields on active lanes see instead `PressureFeedback.VorticityClearance.Display`.

Main tickets:
* `Premium`: motion packets (including temporal prices,
  Cauchy, movement stability, late chart).
* `Poster`: late comparison through evenings, rough paired in late labels.
* `Lateral`: close-angle price.
* `Publish`: booking K desks with these motions.

See Canvas for much of the pricing.
Even after threading the rough placement through the gaps,
we retain a late chart which tames the frame on B through
all times in the placement.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField Set PressureFeedback PortEnvironment MovingDomain
open BufferedCylinder (Day Hall)
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale] [p : Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]

/-!
## Flags available in room A

Throughout the corresponding sleeve. These prices are used to run
additional effects.

* full time-sheet through the P time windows;
* pointwise price even on the dotted frame variation;
* neighbors over sleeves and stronger short-sleeve estimate;
* vanishing curl in the lane;
* see Lateral for lateral estimates over angles.
-/

/-- Red = lane A in the workspace. -/
abbrev red := yard 8 ∩ WindingPlacement.lanes false

def sheet (i : ℕ) : MovingDomain.Sheet 𝓡 :=
  ⟨LaunchDepth.Track.screen t2 i, Launch.Strip.dial.width⟩

def path (Y : Pose) (x : AsymptoticVector3) : LeadingFrame.Path :=
  fun t => Geo.reel Y (t, x)

/-- Vertical loss for the encumbered frame; explicit
`.clear.height` for calculations. -/
abbrev tall (r : ℝ) := LeadingFrame.rise (boost 0.75) r
abbrev chill := small 208.5

abbrev Standard (i : ℕ) (p : LeadingFrame.Path) (t : 𝓡) (c : ℝ) :=
  LeadingFrame.Point (dipped i t) (tall (dipped i t)) c (p t)

/-- Temporal receipt plus the improved price when deep. -/
structure Signal (i : ℕ) (p : LeadingFrame.Path) : Prop where
  receipt : LeadingFrame.Receipt .clear (sheet i) (dipped i) p
  faster : ∀ t ∈ (LaunchDepth.Track.screen t2) i, deep i t → Standard i p t chill
  quiet : LeadingFrame.Static (LaunchDepth.Track.screen t2 i) p 0

abbrev fee := boost (-0.975)
abbrev priceX := boost (-0.976)

/-- Room A rates including neighbors through glass-like widths. -/
structure Flag (i : ℕ) (Y : Pose) : Prop where
  lane : ∀ x ∈ red, Signal i (path Y x)
  horizontal {t x y} : t ∈ (LaunchDepth.Track.screen t2) i → x ∈ red → y ∈ red →
    y - x ∈ WindingPlacement.window priceX glassZ →
    LeadingFrame.Neighbors .clear (dipped i t) (Geo.reel Y (t, x)) (Geo.reel Y (t, y))

/-- Tracking even at solar-era widths (relative change has
norm strictly less than one). At low depth we have not just tracking
but column comparisons; even at another low-depth time on the
same screen, with the *same* shift. -/
def Wide (Y : Pose) : Prop :=
  ∀ t ∈ (LaunchDepth.Track.screen t2) nodeV, ∀ x ∈ red, ∀ y : AsymptoticVector3,
    ‖hor (y - x)‖ ≤ boost (-0.979) → ‖y 2 - x 2‖ < (Era.cap t)⁻¹ →
      LeadingFrame.Tracks (Geo.reel Y (t, x)) (Geo.reel Y (t, y)) ∧
      ∀ u ∈ (LaunchDepth.Track.screen t2) nodeV, dipped nodeV u ≤ LeadingFrame.Source.clear.b ^ 100 →
        LeadingFrame.Neighbors .clear (dipped nodeV u) (Geo.reel Y (u, x)) (Geo.reel Y (u, y))

abbrev inkDirs := WindingPlacement.window priceX (big 801)⁻¹

/-- Additional latitude on the short path. -/
structure Strong (Y : Pose) : Prop where
  reg : RegularOn (Geo.reel Y) (LaunchDepth.Track.screen t2 t2.m ×ˢ red)
  bill : ∀ t ∈ (LaunchDepth.Track.screen t2) t2.m, ∀ x ∈ red,
    JetBound inkDirs (fun y => Geo.reel Y (t, y)) x (big 801)
  like : ∀ t ∈ (LaunchDepth.Track.screen t2) t2.m, ∀ x ∈ red, ∀ y ∈ red,
    y - x ∈ inkDirs → LeadingFrame.Close (dipped t2.m t) (tall (dipped t2.m t)) fee
       (Geo.reel Y (t, x)) (Geo.reel Y (t, y))
  -- Even through the dip.
  vertical {t x} : t ∈ (LaunchDepth.Track.screen t2) t2.m → t ≤ dipEnd → x ∈ red →
    ‖MovingDomain.frame Y (t, x) *ᵥ asymptoticUnitVec 2‖ ≤ big 650 * dipped t2.m t ^ 2

abbrev lateral := (big 352.9)⁻¹

/-- P-parallel price for changes in frame columns
and velocity gradient (see `Lateral`). -/
def Turn (r : ℝ) (p q : LeadingFrame.Pose) : Prop :=
  LeadingFrame.Bill r (tall r) lateral lateral (q.1 - p.1) ∧
    ‖LeadingFrame.A q - LeadingFrame.A p‖ ≤ lateral

/-! ## Premium on each cleared motion -/

open VorticityClearance VorticityClearance.Cleared

section

variable [ReferenceMotion.Plate]

/-- One lot of placement assertions on domain S, motion Y
through launch i. ψ is the chart to late labels. b records a static
horizontal vorticity, in label axes (`cauchy`), which also equals
`LeadingFrame.ω` on the frame / dotted-frame pair. -/
structure Packet (S : Set Point) (i : ℕ) (Y : Pose) (ψ : Chart)
    (b : AsymptoticVector3 → AsymptoticVector3) : Prop where
  legacy : Atlas.Legacy S i Y
  dawn : Dawn S i Y
  glass : Glass S i Y
  flag : Flag i Y
  moor : Moor S i Y ψ

  spin : ∀ q ∈ S, LeadingFrame.ω (Geo.reel Y q) = b q.2
  cauchy : ∀ q ∈ S, MovingDomain.curlY Y (MovingDomain.dot Y) q = MovingDomain.frame Y q *ᵥ b q.2
  level : ∀ q ∈ S, b q.2 2 = 0

/-- Maps to late labels. -/
class Charts where
  raw : Angle → Chart

variable [Charts] [Cleared] [Rough]

/-- Late chart for raw (offset zero); also for short and rough. -/
abbrev anchor := Charts.raw 0

/-- Cleared motion with offset σ, through launch K domain. -/
abbrev rawPose (σ : Angle) := Y σ nodeV

/-- Through launch index m (covers the dip but doesn't go back as far as raw). -/
abbrev shortPose := Y 0 t2.m

/-- Static vorticity in label axes. -/
abbrev brand (σ : Angle) := WaveMatch.spin (Cleared.launch σ)

/-- Uniform geometry on all three motions (`Packet`),
plus wider rates on raw and short. -/
class Premium : Prop where
  raw (σ) : Packet Launch.K.domain nodeV (rawPose σ) (Charts.raw σ) (brand σ)
  short : Packet (full t2.m) t2.m shortPose anchor (brand 0)
  rough : Packet (full nodeV) nodeV Rough.y anchor (brand 0)

  roomy (σ) : Roomy Launch.K.domain (rawPose σ)
  sunny (σ) : Sunny (rawPose σ)
  wide (σ) : Wide (rawPose σ)
  ink : Ink shortPose
  strong : Strong shortPose

/-- A-sector estimates even through angles. -/
class Lateral [RP.BannerID] : Prop where
  turn {t x y σ τ} :
    t ∈ (LaunchDepth.Track.screen t2) nodeV → x ∈ red → y ∈ red →
    y - x ∈ step (vega ^ 4) →
    turned ((RP.banner.theta y + τ) - (RP.banner.theta x + σ)) →
      Turn (dipped nodeV t) (Geo.reel (rawPose σ) (t, x)) (Geo.reel (rawPose τ) (t, y))

/-- Safety of the rough placement with respect to watches. -/
class Safety [Return.Baseline] : Prop where
  safe {q} : q ∈ full nodeV → Repinning.Safe q.1 (Rough.y q)

end

/-! ## Evening claims -/

section

open Playbill

variable [Motif] [FinalID] [CoupledStages.StageGeometry]
variable [Cleared] [Rough] [Charts]

/-- Incumbent after Epic yaw (offset zero). -/
abbrev old := FinalID.f.yP 0 0

/-- Rough motion in late labels. -/
abbrev roughLate := late Rough.y anchor

/-- Evening comparison to previous motion (two versions:
raw at the same label and rough in late labels). -/
class Poster : Prop where
  reg : RegularOn old (Atlas.J ×ˢ yard 8)
  proxy {t x} : Evening t → x ∈ yard 8 → Guide old (t, x)
  compare {t x} : Evening t → (t, x) ∈ Launch.K.domain → Stamp vanguard old (t, x)
  pairing : Pairing roughLate old

end

/-! ## Installation -/

variable [ReferenceMotion.Plate] [Repinning.Base] [Return.Baseline]
variable [BufferedCylinder.Appointment] [BufferedCylinder.Signal]
variable [Cleared] [Charts] [FinalInsertion.InsertionBounds]

/-- The K book reads and pays on this geometry, in either mode. -/
class Publish : Prop where
  bearing : Bearing.K vanguard anchor Cleared.x
  y : FinalInsertion.InsertionBounds.base.Y = vanguard
  psi : FinalInsertion.InsertionBounds.base.psi = anchor
  world (dark) : (FinalInsertion.desk dark).World
  loaded (dark) : Loaded Launch.K (FinalInsertion.desk dark)

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
