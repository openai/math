module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.SchedStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Theater
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind TwoRegionControl Excursion Set
open scoped FastCol

/-- Budget for constructing a theater or a hall. -/
class TheaterBudget [Params] : Prop where
  budget : Play.Budget aperture scoreErr scoreTime synthRate

variable [Scale]

class Day where
  theater : LaunchDepth.Theater
  h : ℕ

variable [p : Params] [Day]

namespace Day

abbrev deck := theater.D
abbrev loom := theater.L
abbrev passes := loom.passes

def short := loom.short passes

/-- Launch date (deep). -/
def launch := tReset - loopScale * (loom.deep h).time

/-- Root winding track. Purely temporal data here, e.g. the gates,
do not depend on `r`; `dayTrack` will specialize `r` to the size of
the root supplied by the hall. -/
abbrev trackAt (r : 𝓡) : LaunchDepth.Track := ⟨theater, r, loopScale, launch⟩

def gate (i : ℕ) := (trackAt 1).gate i

def park := gate passes

/-- Longitudinal depth factor (total). -/
def depth := loom.turns ^ passes

/-- Remaining factor at gate `i`. -/
abbrev rest (i : ℕ) := loom.turns ^ (passes - i)

end Day

open Day

class DayOK : Prop where
  law : theater.Law aperture scoreErr
  width : deck.width = scoreTime
  mesh : loom.turns ≤ Real.exp (p.S 216)
  proper : h < passes
  depth : Day.depth ≤ Real.exp (p.B 900)

/-- Some consequences of `DayOK` and separation. -/
class Dates : Prop where
  gate_mark : gate h = tReset
  gate_strict {i j} : i < j → j ≤ passes → gate i < gate j
  gate_norm {i j} : i < j → j ≤ passes → ‖gate j - gate i‖ = scoreTime
  launch_lt {i} : i ≤ passes → launch < gate i
  gate_le {i} : i ≤ passes → gate i ≤ park
  launch_norm {i} : i ≤ passes → ‖gate i - launch‖ = scoreTime
  reset_le : tReset ≤ park
  park_lt : park < tEnd
  near : ‖park - tReset‖ < 1
  launch_lo : tReset - (power 215)⁻¹ ≤ launch
  launch_hi : launch ≤ tReset - (power 213)⁻¹
  wide : legWidth ≤ loom.tick * deck.width

omit p in
theorem rest_passes : rest passes = 1 := by simp [Day.rest]

section
variable [DayOK]

theorem DayOK.mark : h ≤ passes := DayOK.proper.le

theorem one_lt_turns : 1 < loom.turns := DayOK.law.laws.turns_lt

theorem one_le_rest (i) : 1 ≤ rest i := one_le_pow₀ one_lt_turns.le

theorem rest_le_depth (i) : rest i ≤ depth :=
  pow_le_pow_right₀ one_lt_turns.le (Nat.sub_le _ _)

theorem trackAt_setup {r} (hr : 0 < r) (nr : ‖r‖ = 1) :
    (trackAt r).Setup aperture scoreErr :=
  ⟨DayOK.law.toFrame, hr, nr, loopScale_pos, norm_loopScale_lt.le⟩

variable [Dates] [FarApart]

theorem gap_lt_park : tReset + gap < park := by
  rw [← Dates.gate_mark, ← lt_sub_iff_add_lt']
  have hp := sub_pos.mpr (Dates.gate_strict DayOK.proper le_rfl)
  change gap < gate passes - gate h
  apply col_lt hp.le
  rw [Dates.gate_norm DayOK.proper le_rfl, norm_gap]
  change (Real.exp (p.S 210))⁻¹ < Real.exp (-p.S 214)
  rw [← Real.exp_neg, Real.exp_lt_exp]
  separate

theorem back_lt_park : tBack < park := back_lt.trans gap_lt_park

end

/-! ## Hall -/

class Hall where
  R : ℝ
  root : Root
  hop : Play

variable [Hall]

abbrev Hall.r := castleSize root

class HallOK : Prop where
  castle : Castle Hall.root Hall.R
  hop : Hop Hall.root Hall.R Hall.hop

/-- Canonical winding schedule on a track (`PressureFeedback.Cadence.t1` in the larger proof). -/
abbrev dayTrack := trackAt Hall.r

theorem dayTrack_setup [DayOK] [HallOK] : dayTrack.Setup aperture scoreErr :=
  trackAt_setup HallOK.castle.size_pos HallOK.castle.size_norm

theorem dayTrack_width [FarApart] [Dates] : schedWidth ≤ dayTrack.width :=
  schedWidth_le.trans <| calc
    _ = ‖loopScale‖ * legWidth := mul_comm ..
    _ ≤ ‖loopScale‖ * (loom.tick * deck.width) :=
      mul_le_mul_of_nonneg_left Dates.wide (norm_nonneg _)
    _ = _ := (mul_assoc ..).symm

/-- The excursion (dive leg only). -/
def dive (w : Root) (D : LaunchDepth.Deck) :=
  D.pulse.conj 1 (castleSize w)

/-- On another path, the excursion (dive) used in ramping. -/
theorem dayDive_good [Play.Laws] [DayOK] [HallOK] :
    (dive Hall.root deck).Good aperture scoreErr scoreTime 1 Set.univ := by
  rw [← DayOK.width]
  exact DayOK.law.deck.pulse.good.conj _ HallOK.castle.size_norm

/-! ## Appointment -/

/-- Relative loop family, in native time. -/
def shortPlay (δ : 𝓡) : Play := deck.replay Hall.r δ Day.short

/-- The kit of three motions. -/
def kit : Kit where
  root := castleMap Hall.root
  hop := Hall.hop
  step := castlePre Hall.root (dive Hall.root deck)
  dur := Day.short.time
  loop δ := castlePre Hall.root (shortPlay δ)
  park := park

class Appointment where
  booking : Booking

variable [Appointment] [Signal]

open Appointment

/-- Start deep in place of the first loop. -/
def actual :=
  Play.cut park (castlePre Hall.root dayTrack.whole) (booking.M.play 0)

/-- Width guaranteed for this play. -/
def actualWidth := min warpWidth ((depth * loom.turns ^ 3)⁻¹ * dn (-1.1))

/-- Placement at a gate (also at launch for `i = 0`). -/
def gateMap (i : ℕ) := dayTrack.anchor i ∘ kit.root

class AppointmentOK : Prop where
  booked {b : Base} : b.Nice → b.R ≤ Hall.R → booking.Good kit (b.tube Hall.root.final)

  good : actual.Good aperture scoreErr schedWidth actualWidth univ
  early {t} : Fringe schedWidth t park → actual.Same (castlePre Hall.root dayTrack.whole) t
  late {t} : Fringe schedWidth park t → actual.Same (booking.M.play 0) t
  start {t} : Fringe schedWidth t launch → actual.Rest t (gateMap 0)
  reached {i t} : i ≤ passes → ‖t - gate i‖ < schedWidth →
    actual.Rest t (gateMap i)
  endPlay {t} : Fringe schedWidth tEnd t → actual.Rest t id
  outside {i x} : i ≤ passes → 1 < ‖x‖ → gateMap i x = x

  launch : Signal.launch = Day.launch
  cmd : Signal.total = actual.cmd
  dip : Signal.dip = booking.M.dip
  dip_front {t} : Fringe schedWidth t park → Signal.dip t = 0

/-- Last date of the low vorticity estimate. -/
abbrev cut := Appointment.booking.first.turn

/-- Ready to spend. -/
abbrev paid := Appointment.booking.first.low

/-- Order, separation and quiet gap. -/
class PaidOK : Prop where
  after : park < paid
  cut : paid < cut
  before : BufferedCylinder.cut < tEnd
  gap : schedWidth ≤ ‖BufferedCylinder.cut - paid‖
  quiet {t} : t ∈ Icc paid BufferedCylinder.cut → Signal.dip t = 0
  peak : ∃ t, Signal.dip t = 1

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
