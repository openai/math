module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitLens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitStop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion

/-!
# Nominal ray geometry

Common representation for free rays originating at gates and bends.
Absolute times, in inner chart unless otherwise specified.
For ruling lines we use both charts (`Lens.line`, explicit Side).
"Launch" refers to the cast's defining knot, even though we often
run the ray backwards from there.

See Atlas for geometric guarantees and Route for beam paths.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Cyl Ray

def Region.rulingSide : Region → Side
  | .interior | .annulus => .inner
  | .exterior => .outer

namespace Kit
open Ep

namespace Cast

section
variable [Epoch] [Cur]

def Ok : Cast → Prop
  | .stem p _ => board.HasPort p
  | .probe a _ => a ∈ board.gates ∧ (board.node a).detect
  | .fan l θ => l.Ok ∧ θ ∈ Set.Icc 0 1
  | .rule l => l.Ok

def Printing (c : Cast) : Prop :=
  ∃ p i, c = stem p i ∧ board.Printing p

/-- Unit launch. -/
def z : Cast → Phase 3
  | .stem p _ => gateZ p
  | .probe a _ => probeZ a
  | .fan l θ => Ray.dir (l.leg.sweep stationI θ)
  | .rule l => Ray.dir (X.tail l.pt, l.leg.ruling stationI)

variable (c : Cast)

/-- Launch time. -/
def u : ℝ := c.knot.t

/-- Phase at t (momentum **not** normalized). -/
def pose (t : ℝ) : Phase 3 := flow stationI 0 c.u t c.z
def pt (t : ℝ) : X 4 := event t (c.pose t)
/-- Unit spatial momentum. -/
def dir (t : ℝ) : X 3 := (Ray.dir (c.pose t)).2

/-- Depth from launch time. -/
def d (t : ℝ) : ℝ := Wedge.depth rates c.u t
/-- Comoving phase with reference time the launch. -/
def sample (t : ℝ) : Phase 3 := station.wideZoom.sample c.u c.u c.z t
/-- Angular label of the tail (past limit; non-printing casts). -/
def y : X 2 := Passage.yLabel station.wideZoom c.u c.u c.z

/-- Run to outer edge of overlap in inner chart. -/
def finish : ℝ := endTime station.wide c.u c.z
/-- Stop instead at work level a. -/
def stop (a : ℝ) : ℝ := rayStop c.u c.z a

/-- Domain for the exclusion tests. Includes buffers past work levels;
unlimited past for non-stems. For rulings includes full run through overlap. -/
structure Has (t : ℝ) : Prop where
  finish : t ≤ c.finish
  gap : ¬ c.Rule → gap (station.H .inner) (c.pt t) ≤ design.δ / 2
  stem : c.Stem → c.u - design.τ / 3 ≤ t
end

/-- Occurrence in the test domain. -/
structure Here [Epoch] (c : ℋ Cast) (t : ℋ ℝ) : Prop where
  ok : Ev c.Ok
  has : Ev (c.Has t)

/-- At live depth: depth has power exponent zero. -/
structure Live [Epoch] (c : ℋ Cast) (t : ℋ ℝ) : Prop extends Here c t where
  mag : K.Mag 0 (c.d t)

end Cast

namespace Lens

variable [Epoch] [Cur] (l : Lens)

/-- Ruling aim (unit phase). -/
def z : Phase 3 := (Cast.rule l).z

/-- Interior (also annular) ruling stop. -/
def finish : ℝ := endTime station.wide l.t l.z
/-- Exterior ruling entry. -/
def entry : ℝ := birth station.wide l.t l.z
/-- Exterior ruling stop. -/
def stop : ℝ := ruleStop l.t l.z

def lineTimes : Side → Set ℝ
  | .inner => Set.Iic l.finish
  | .outer => Set.Icc l.entry l.stop

def line (s : Side) (t : ℝ) : Phase 3 :=
  through station.wide s l.t t l.z

/-- Ruling line in region R; inner line for interior/annulus, outer for exterior. -/
def ruling (R : Region) : Ruling where
  times := l.lineTimes R.rulingSide
  x t := (l.line R.rulingSide t).1
  dir t := (Ray.dir (l.line R.rulingSide t)).2

end Lens
end Kit

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
