module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Arena
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Signal
public import OAI.Analysis.AsymptoticField.Thicken
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated

/-!
# RT schedule

Paper II §RT.r2, schedule interface.

A `Kit` supplies the three winding motions:

* hop: straight cylinder to the root node;
* loop: shallow launch comparison there, varying with twist parameter;
* step: one further winding step, for making room for two stress ramps.

The schedule output (`Booking`) is in chronological time ending at `tEnd`.
The method assembles it by a symmetry schedule read *backwards*. The loop
and step inputs are already posed at root (i.e., forward map includes root).
In the output timeline:
* A row starts at root. Perform loop, then step out and back with the pair
  of stress ramps, then hop backwards to straight.
* A return row performs just hop.
* Rows alternate, with orthogonal reorientations; first row is **not** a return,
  and uses the original orientation. These are features of the construction;
  `Booking.Good` records only the structure needed downstream.

Endpoint symmetry: solve backwards from straight, interaction clock small,
modulated stress. The starting state has O(2) symmetry (`Booking.Good.symm`).
The result includes dependence on the phase parameter.

The method does not concern itself with seams in the *physical evolution*
between visits to the node. It does display the exact loop cuts for this
purpose (`Visit`), and display the exact steps where the stress modulation
is used (`Watch`).

See `Score` (`Scheduling.assemble`) for the construction and `Using`
for dynamics lemmas.

For deep launch: the actual first loop will be replaced by a more expensive path from
a deeper node. See `Calendar` for the installation.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol

variable [Scale] [p : Params]

/-- Input motion width (sufficient for any of the three). -/
abbrev legWidth := Real.exp (-p.S 213)
/-- Final schedule time width. -/
abbrev schedWidth := Real.exp (-2 * p.S 213)
/-- Time dilution applied every time the loop is used. -/
abbrev loopScale := cpowN (-p.S 214)

theorem loopScale_pos : 0 < loopScale := cpowN_pos _

theorem norm_loopScale : ‖loopScale‖ = scoreTime := norm_cpowN _

theorem norm_loopScale_lt : ‖loopScale‖ < 1 :=
  norm_loopScale.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (p.S_pos _)))

theorem schedWidth_le [FarApart] : schedWidth ≤ legWidth * ‖loopScale‖ := by
  rw [norm_loopScale, legWidth, scoreTime, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by separate)

/-- Time geometry for the evolution: unit ball in `𝓡`. -/
abbrev dates : Set 𝓡 := {t | ‖t‖ ≤ 1}

section

omit p

lemma dates_open : IsOpen dates := phases_open

lemma zero_date : (0 : 𝓡) ∈ dates := zero_phase

lemma straight_date : tEnd ∈ dates := by
  change ‖(0.37 : 𝓡)‖ ≤ 1
  exact (norm_mono (by norm_num) (show (0.37 : 𝓡) ≤ 1 by norm_num)).trans norm_one.le

end

/-- A performance with stress modulation. -/
structure Motif where
  play : 𝓡 → Play
  dip : 𝓡 → 𝓡

/-- Constant settings during a performance: clock (interaction multiplier),
effective stress, amount to decrease stress during dips. -/
structure Dial where
  clock : 𝓡
  base : 𝓡
  cut : 𝓡

structure Dial.OK (p : Dial) : Prop where
  clock : ‖p.clock‖ ≤ dn 0.001
  base : ‖p.base‖ ≤ dn (-1e5)
  cut : ‖p.cut‖ ≤ dn (-1e5)

structure Dial.Plot (p : 𝓡 → Dial) : Prop where
  clock : Disc (fun z => (p z).clock)
  base : Disc (fun z => (p z).base)
  cut : Disc (fun z => (p z).cut)

namespace Motif

variable (M : Motif)

structure Good (T : Tube) (width : ℝ) : Prop where
  ready : T.Ready
  arena : Arena T M.play univ width
  bounds (t) : M.dip t ∈ Icc 0 1
  ni : NearlyInternal M.dip
  disc {t p} : WDisc t width p → Disc (fun z => M.dip (p z))

def stress (d : Dial) (t : 𝓡) := d.base - M.dip t * d.cut

def drive (d : Dial) : Drive where
  stage t := shot M.play t (M.stress d t)
  clock _ := d.clock

/-- Canonical trajectory from straight. -/
def run (d : Dial) (T : Tube) (s : Straight) : 𝓡 → State :=
  (M.drive d).follow T s tEnd s.initial

/-- Rest with no dip. -/
structure Rest (t : 𝓡) (e : AsymptoticVector3 → AsymptoticVector3) : Prop where
  dip : M.dip t = 0
  play {δ} : δ ∈ phases → (M.play δ).Rest t e

/-- Phase-independent on a time set. -/
def Fixed (S : Set 𝓡) : Prop :=
  ∀ δ ∈ phases, ∀ t ∈ S, (M.play δ).Same (M.play 0) t

end Motif

/-- Inputs. -/
structure Kit where
  /-- Root chart. -/
  root : AsymptoticVector3 → AsymptoticVector3
  hop : Play
  step : Play
  /-- Loop duration (loop's native time units). The other durations are 1. -/
  dur : 𝓡
  loop : 𝓡 → Play
  /-- When the first loop is to end. -/
  park : 𝓡

namespace Kit

variable (K : Kit)

/-- Shallow launch. -/
def start := K.park - loopScale * K.dur

/-- Endpoint of the step. -/
def top := K.step.f 1

structure Timing : Prop where
  near : ‖K.park - TwoRegionControl.tReset‖ < 1
  pos : 0 < K.dur
  norm : ‖K.dur‖ = 1

structure Nice (T : Tube) : Prop extends Timing K where
  ready : T.Ready
  hop : Arena T (fun _ => K.hop) univ legWidth
  step : Arena T (fun _ => K.step) univ legWidth
  loop : Arena T K.loop univ legWidth
  /-- High stretch during the loop, to give small physical vorticity. -/
  long : ∀ t, ∀ x ∈ T.dom, dn 1e-20 ≤ (shot K.loop t 0).stretch x
  hop_start {t} : t ≤ 1 / 4 → K.hop.Rest t id
  hop_end {t} : 3 / 4 ≤ t → K.hop.Rest t K.root
  step_start {t} : t ≤ 1 / 4 → K.step.Rest t K.root
  step_end {t} : 3 / 4 ≤ t → K.step.Rest t K.top
  loop_start {δ t} : δ ∈ phases → Fringe legWidth t 0 →
    (K.loop δ).Rest t K.root
  loop_end {δ t} : δ ∈ phases → Fringe legWidth K.dur t →
    (K.loop δ).Rest t K.root

end Kit

/-- Play on an interval starting at `a`. Signed time scale `d`:
use the old play at time `(t - a) / d`. -/
def Scheduling.fit (P : Play) (a d : 𝓡) := P.inTime (-a / d) d⁻¹

open Scheduling

/-- Exhibition of a loop on an interval.
Orientation is applied to the *whole* play (an orthogonal conjugation). -/
structure Visit (K : Kit) (M : Motif) (a b : 𝓡) (g : O2) : Prop where
  stop : b = a + loopScale * K.dur
  order : a < b
  dip {t} : t ∈ Icc a b → M.dip t = 0
  play {δ t} : δ ∈ phases → t ∈ Icc a b →
    (M.play δ).Same ((fit (K.loop δ) a loopScale).conj g) t

/-- Timing marks of the pair of stress ramps in one row. -/
structure Marks where
  rise : 𝓡
  high : 𝓡
  fall : 𝓡
  low : 𝓡
  turn : 𝓡

/-- Exhibit the ramps of the dip on one interval. -/
structure Ramps (f : 𝓡 → 𝓡) (a b : 𝓡) (m : Marks) : Prop where
  rise : a < m.rise
  high : m.rise < m.high
  fall : m.high < m.fall
  low : m.fall < m.low
  turn : m.low < m.turn
  lt : m.turn < b
  before {t} : t ∈ Icc a m.rise → f t = 0
  one {t} : t ∈ Icc m.high m.fall → f t = 1
  after {t} : t ∈ Icc m.low b → f t = 0
  mono : MonotoneOn f (Icc m.rise m.high)
  anti : AntitoneOn f (Icc m.fall m.low)

/-- Exhibit step and ramps. Here `a` is when the loop ends. The step
starts there, and lasts until `m.turn`. The ramps take place during
endpoint waits of that step. -/
structure Watch (K : Kit) (M : Motif) (a b : 𝓡) (g : O2) (m : Marks) : Prop where
  ramps : Ramps M.dip a b m
  play {δ t} : δ ∈ phases → t ∈ Icc a m.turn →
    (M.play δ).Same ((fit K.step a (m.turn - a)).conj g) t
  front {t} : t ∈ Icc a m.high → (fit K.step a (m.turn - a)).Rest t K.root
  back {t} : t ∈ Icc m.fall m.turn → (fit K.step a (m.turn - a)).Rest t K.top
  front_gap : schedWidth ≤ ‖m.rise - a‖
  back_gap : schedWidth ≤ ‖m.turn - m.low‖

/-- One row executes a launch loop and ramp pair; everything after
its loop is phase-independent. -/
structure Row (K : Kit) (M : Motif) (a b mid : 𝓡) (g : O2) (m : Marks) : Prop where
  lt : mid < b
  visit : Visit K M a mid g
  watch : Watch K M mid b g m
  fixed : M.Fixed (Icc mid b)

/-- Other rows are returns: phase-independent, with no dip. -/
structure Plain (M : Motif) (a b : 𝓡) : Prop where
  dip {t} : t ∈ Icc a b → M.dip t = 0
  fixed : M.Fixed (Icc a b)

/-- A schedule: motion with dip, timeline, and ramp marks for the first row. -/
structure Booking where
  M : Motif
  A : Timeline
  first : Marks

namespace Booking

variable (B : Booking)

structure Good (K : Kit) (T : Tube) : Prop where
  nice : K.Nice T
  good : B.M.Good T schedWidth
  start : B.A.start = K.start
  stop : B.A.stop = tEnd
  span : B.A.span ⊆ dates
  rows (i) : i < B.A.n →
    Plain B.M (B.A.t i) (B.A.t (i + 1)) ∨
      ∃ mid g m, Row K B.M (B.A.t i) (B.A.t (i + 1)) mid g m
  first : Row K B.M K.start (B.A.t 1) K.park 1 B.first
  before {t} : Fringe schedWidth t K.start → B.M.Rest t K.root
  park {t} : ‖t - K.park‖ < schedWidth → B.M.Rest t K.root
  after {t} : Fringe schedWidth tEnd t → B.M.Rest t id
  symm {d : Dial} : d.OK → ∀ {s : Straight}, s.Good T → ∀ g : O2,
    EqOn ((B.M.run d T s K.start).orient g) (B.M.run d T s K.start) T.dom

/-- No dip during or before the first loop, even with a small timing collar. -/
lemma Good.dip_front {B : Booking} {K T} (h : B.Good K T) {t}
    (ht : Fringe schedWidth t K.park) : B.M.dip t = 0 := by
  rcases ht with ht | ht
  · rcases le_total t K.start with l | l
    · exact (h.before (.inl l)).dip
    · exact h.first.visit.dip ⟨l, ht⟩
  · exact (h.park ht).dip

end Booking

/-- Run a loop as its own motif, for slicing an evolution. -/
def Kit.solo (K : Kit) : Motif := ⟨K.loop, fun _ => 0⟩

def Dial.solo (d : Dial) : Dial := ⟨loopScale * d.clock, d.base, 0⟩

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
