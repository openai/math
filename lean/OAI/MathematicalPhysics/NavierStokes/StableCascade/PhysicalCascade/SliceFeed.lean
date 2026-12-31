module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Feeds
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Bill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Climate


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade

open Analysis.AsymptoticField Set Mesh
open PoseLine (bundle)
open FrameRegistration.Raw (α P)
open scoped FastVector

variable [Scale] [p : Params]

/-! ## Main

Everything intrinsic, on a single take (pre or post), so *before* the
pose factor. Ambient velocity in slot time, including rough input.
-/

/-- Right-open on each side of the assignment cut. -/
abbrev Take.spin (i : ℕ) (k : Take) :=
  Ico k.mainStart (k.mainStop i)

/-- Intrinsic viscosity, actual transport velocity and reported
time derivative. -/
structure Engine where
  κ : ℝ → ℝ
  v : ℝ → Flow
  dot : ℝ → Flow

namespace Engine

variable [Almanac] (e : Engine)

abbrev dust := chilly 0.01

open FrameRegistration.Raw

/-- Running with intrinsic report `g` in a session with pose bundle `b`
and posed ambient input `h`. -/
structure Running (i : ℕ) (k : Take) (g : ℝ → Flow) (b : Bundle) (h : ℝ → Flow) : Prop where
  evolves : HasDtR g e.dot (k.main i)
  price : ∀ t ∈ k.spin i, ∀ y, ‖e.dot t y‖ ≤ pigment i
  tail : ∀ t ∈ k.spin i, ∀ y, D i t y ≤ 0.2 →
    JetBoundAt 2 1 1 (g t) y (dust i) ∧ ‖e.dot t y‖ ≤ dust i
  transport : ∀ t ∈ k.spin i, ∀ y, 0.2 < D i t y →
    e.dot t y = e.κ t • coordLaplacian (g t) y - lieTwo (e.v t) (g t) y
  viscosity : ∀ t ∈ k.spin i, e.κ t = a b t * (FrameRegistration.Raw.m b)⁻¹ ^ 2 * viscosity i
  self_agree : ∀ t ∈ k.spin i, ∀ y, ‖y‖ ≤ 3 * PhysicalCascade.rc i →
    JetBoundAt 1 1 1 (e.v t - (h t + a b t • biotSavart 0 (g t))) y (dust i)
  ink : k = .pre → Well.Filled i 0.13 0.18 e.κ e.v

end Engine

variable [Almanac] [Calendar] [SlotSession] [Swept]
  [Main.Downbeat] [PoseLine]

class MainFeed.Fired [MainFeed] [AmbientField.Climate] [Overture] [ClimateLine] : Prop where
  good : Ev i, ∀ s : Session i, Trial s →
    ∀ k, ∃ e : Engine, e.Running i k (mainQ s k) (bundle s) (AmbientField.Climate.read s)

/-! ## Trip

Many simultaneous pieces, already accounting for all interactions
within this chamber; report in slot coordinates.
-/

namespace TripFeed

abbrev dust := chilly 0.0094

/-- Collection of simultaneous pieces on a passage. -/
structure Crew where
  Cell : Type
  [fin : Fintype Cell]
  piece : Cell → Ribbon.Piece

attribute [instance] Crew.fin

variable [TripFeed] [Width] [Command] [Lighthouse] {i : ℕ}

/-- Raw main contribution used on trip. -/
def fromMain (s : Session i) (t : ℝ) : Flow :=
  (α (bundle s) t)⁻¹ • (P (bundle s) t).seat.symm.turn (Lighthouse.proxy s t)

def across (s : Session i) : Passage → ℝ → Flow
  | .issue => fromMain s
  | _ => 0

/-- Raw predicted velocity for the trip. -/
def drift (s : Session i) (k : Passage) (t : ℝ) :=
  FrameRegistration.Raw.atLarge i (FrameRegistration.Raw.regular (bundle s) t) + gust s t +
    (across s k t + biotSavart 0 (tripQ s k t))

/-- Need at any query needing velocity comparison. -/
def clear (i : ℕ) (k : Passage) (t : ℝ) (x : R3) :=
  ‖x‖ ≤ acr 1064 i ∧ (k = .issue → D i t x ≤ 0.04)

structure Crew.Good (s : Session i) (k : Passage) (c : Crew) : Prop where
  card : Fintype.card c.Cell ≤ pigment i - 1
  sum : EqOn (∑ j, (c.piece j).q) (tripQ s k) k.leg
  good (j) : (c.piece j).Good k.start k.stop (pigment i)
  spot (j) : ∀ t ∈ Ico k.start k.stop, ∀ x,
    (c.piece j).Fits (dust i) (viscosity i) (α (bundle s) t) t
      (drift s k t) x (clear i k t x)

variable [Intake]

/-- The trip inputs after solving the Trial. In particular the
through-slice wall comparison needed also in main, through the berth. -/
structure Motion (s : Session i) : Prop where
  wall : ∀ t ∈ Ico 0.13 1, ∀ y, 0.18 ≤ D i t y →
    JetBoundAt 1 1 1 (AmbientField.atWall (Intake.wall s) t -
      α (bundle s) t • (P (bundle s) t).seat.turn (biotSavart 0 (tripQ s .issue t))) y (dust i)
  crew (k : Passage) : ∃ c : Crew, c.Good s k

class Moving : Prop where
  good : Ev i, ∀ s : Session i, Trial s → Motion s

end TripFeed

end StableCascade.PhysicalCascade

end

end OAI.MathematicalPhysics.NavierStokes
