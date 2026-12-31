module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Pure
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Quiet.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- A finite-step neck program and markers for tracking the windings
through it. Use cuts `0` through `m`. -/
structure Reel where
  m : ℕ
  cut : ℕ → 𝓡
  play : ℕ → Play
  chart : ℕ → AsymptoticVector3 → AsymptoticVector3
  depth : ℕ → ℝ
  enter : ℕ
  turn : ℕ
  exit : ℕ
  thread : ℕ → AsymptoticVector3 ≃ AsymptoticVector3
  refuge : AsymptoticVector3 → AsymptoticVector3
  core : 𝓡

class Interlude where
  reel : Reel

export Interlude (reel)

variable [w : Params]

abbrev neckT := Real.exp (-w.S 212.35)
abbrev neckL := Real.exp (-w.S 245)
abbrev dipDepth := Real.exp (0.205 * Cadence.delta - w.B 720)
abbrev buckle := Real.exp (w.S 250)

namespace Reel

variable (r : Reel)

def dipSteps := Ico r.enter r.exit
def dipCuts := Icc r.enter r.exit

def dock := r.chart r.enter

/-- Aux placement at a dip cut: move the entire refuge by
the same thread. -/
def aux (i : ℕ) := (r.thread i) ∘ r.refuge

/-- Genuine placement at cut i. -/
def anchor (i : ℕ) := (r.thread i) ∘ r.chart i

/-- Monotone price; stays at split depth during the dip. -/
def base (i : ℕ) := if r.enter ≤ i ∧ i ≤ r.exit then splitDepth else r.depth i

def endpoint (i : ℕ) := (r.play i).f (r.cut (i+1))

/-- Working through collars of radius neckT. -/
def band (i : ℕ) := thicken neckT (Icc (r.cut i) (r.cut (i+1)))

/-- Genuine placement through the current step; use on the band. -/
def run (i : ℕ) (t : 𝓡) := (r.play i).f t ∘ r.anchor i

def runBase (i : ℕ) (t : 𝓡) := (r.play i).f t ∘ r.chart i

def runAux (i : ℕ) (t : 𝓡) := (r.play i).f t ∘ r.aux i

/-- Command, zero outside neck. -/
def cmd (t : 𝓡) :=
  ∑ i ∈ Finset.range r.m, (r.play i).cmd t

open Quiet (Sound Muted)

/-- Quiet score of one dip step. On pulses of the timeline
the accumulated trajectory is obtained by playing the relative pulse
from the pulse's starting position (commands agree up to retiming); the relative
pulse is unit quality and muted. The timeline starts and ends at
the step dates. -/
structure Muffle (c t₀ t₁ : 𝓡) (P : Play) (A : Timeline) (Q : Hyper ℕ → Play) : Prop where
  start : A.start = t₀
  stop : A.stop = t₁
  sound {j} : j < A.n → Quiet.Sound encoreW 1 neckT (Q j)
  mute {j} : j < A.n → Muted c encoreW 1 neckT (Q j)
  plays {j} : j < A.n → Quiet.Plays c A.span P (Q j) (A.t j) (A.dur j)

variable [Day] [Act] [Encore] [Hall]

/-- Depth and timing schedule through the reel. -/
structure Timing : Prop where
  first : r.cut 0 = neck
  last : r.cut r.m = t1.launch
  cut_lt {i j} : i < j → j ≤ r.m → r.cut i < r.cut j
  cut_norm {i j} : i < j → j ≤ r.m → ‖r.cut j - r.cut i‖ = 1
  enter_pos : 0 < r.enter
  enter_lt : r.enter < r.turn
  turn_lt : r.turn < r.exit
  exit_lt : r.exit < r.m
  bound : (r.m : ℝ) ≤ w.B 860

  depth_first : r.depth 0 = R₂ t2.m
  depth_last : r.depth r.m = R₁ 0
  depth_enter : r.depth r.enter = splitDepth
  depth_turn : r.depth r.turn = dipDepth
  depth_exit : r.depth r.exit = splitDepth
  down : AntitoneOn r.depth (Iic r.turn)
  up : MonotoneOn r.depth (Icc r.turn r.exit)
  tail : AntitoneOn r.depth (Icc r.exit r.m)
  depth_next {i} : i < r.m → r.depth (i+1) ≤ buckle * r.depth i
  depth_prev {i} : i < r.m → r.depth i ≤ buckle * r.depth (i+1)
  base : AntitoneOn r.base (Iic r.m)
  base_prev {i} : i < r.m → r.base i ≤ buckle * r.base (i+1)

end Reel

open Quiet (Supported Sound)

variable [Day] [Act] [Encore] [Hall] [LaunchDepth.Cabinet] [Address] [Interlude]

class Recorded : Prop where
  timing : reel.Timing

  /- Each step comes with a workspace motion. -/
  play {i} : i < reel.m → (reel.play i).Good encoreW 1 neckT neckL univ
  before {i t} : i < reel.m → t ∈ thicken neckT (Iic (reel.cut i)) →
    (reel.play i).Rest t id
  after {i t} : i < reel.m → t ∈ thicken neckT (Ici (reel.cut (i+1))) →
    (reel.play i).Rest t (reel.endpoint i)
  exterior {i x} : i < reel.m → 1 < ‖x‖ → reel.endpoint i x = x
  cmd {i} : i < reel.m → EqOn reel.cmd (reel.play i).cmd (reel.band i)
  cmd_before {t} : t ∈ thicken neckT (Iic neck) → reel.cmd t = 0
  cmd_after {t} : t ∈ thicken neckT (Ici t1.launch) → reel.cmd t = 0

  /- Reset placements. -/
  pane {i} : i < reel.m →
    Pane (fun _ => reel.base i) univ (reel.runBase i) (reel.play i).cmd
  chart_first : EqOn (reel.chart 0) (gate₂ t2.m) disk
  chart_last : EqOn (reel.chart reel.m) (gate₁ 0) disk

  /- Genuine placements; workspace rebasings during the dip. -/
  anchor_next {i} : i < reel.m →
    EqOn (reel.endpoint i ∘ reel.anchor i) (reel.anchor (i+1)) disk
  dock {i} : i ∈ reel.dipCuts → reel.chart i = reel.dock
  thread_trivial {i} : i ∉ Ioo reel.enter reel.exit → reel.thread i = Equiv.refl _
  thread_next {i} : i ∈ reel.dipSteps →
    reel.endpoint i ∘ reel.thread i = ⇑(reel.thread (i+1))
  warp {i} : i ∈ reel.dipCuts →
    Warp (reel.thread i).symm ((splitDepth / reel.depth i) ^ 2)

  /- Auxiliary placements during dip. -/
  aux_here {i} : i ∈ reel.dipCuts →
    EqOn (reel.aux i) (reel.anchor i) (disk ∩ lanes false)
  pane_aux {i} : i ∈ reel.dipSteps →
    Pane (fun _ => reel.depth i) univ (reel.runAux i) (reel.play i).cmd
  apart_aux {i} : i ∈ reel.dipSteps →
    ∀ t, ∀ ⦃p⦄, p ∈ disk ∩ lanes false → ∀ ⦃q⦄, q ∈ disk ∩ lanes true →
      gapW ≤ ‖reel.runAux i t p - reel.runBase i t q‖

  /- Quiet ball and the dip score. -/
  core_norm : ‖reel.core‖ = 1
  core_ge : 100 ≤ reel.core
  small {i} : i ∈ reel.dipCuts → Supported (reel.core/4) (reel.thread i)
  left {p} : p ∈ disk ∩ lanes false → clen (reel.dock p) ≤ reel.core/4
  right {p} : p ∈ disk ∩ lanes true → 100*reel.core < clen (reel.dock p)
  aux_left {i p} : i ∈ reel.dipCuts → p ∈ disk → clen (reel.aux i p) ≤ reel.core/4
  quiet {i} : i ∈ reel.dipSteps →
    ∃ A Q, Reel.Muffle reel.core (reel.cut i) (reel.cut (i+1)) (reel.play i) A Q

  /- Also place at the dock, then play **any** elementary pulse.
  This is for testing a whole listener algorithm. -/
  listen {P} : Quiet.Sound encoreW 1 neckT P →
    Pane (fun _ => splitDepth) univ (fun t => P.f t ∘ reel.dock) P.cmd

end PressureFeedback.WindingPlacement

/-!
## Pricing through the dip

Take the depth clocks on a T2 winding path, extending through the
neck and the launch-zero T1 winding path.

There are two prices `d₂ b i t`. The `true` clock is the **base**,
never increasing. The `false` clock **dips** during the excursion in
the neck and agrees at all other times. Use for the B and A rooms
respectively (`lanes true`, `lanes false`). As on T1, a sharp price
constant on small time patches, not asserted to be an NI history.

See `Cadence` for `GaugeLine` API. The sleeve collars at the ends of the neck
(and throughout it) got larger width `neckT` than the winding collars;
the `Depth₂` API includes those collars.
-/

namespace PressureFeedback.Cadence

open Analysis.AsymptoticField WindingPlacement BufferedCylinder Set
open scoped FastCol

variable [Scale] [Params] [Interlude]

/-- Depth at a cut of the neck reel. -/
def knot (b : Bool) (k : ℕ) := if b then reel.base k else reel.depth k

/-- Cut index for the depth clock. The neck contributes at all times,
just staying at a fixed value before and after it is played. -/
def stop (t : 𝓡) :=
  sInf {k | k = reel.m ∨ t ∈ thicken neckT (Iic (reel.cut k))}

variable [Day] [Act] [Encore] [Hall]

/-- Depth price through T2, neck and T1. -/
def d₂ (b : Bool) (i : ℕ) (t : 𝓡) :=
  (R₂ (LaunchDepth.Track.site t2 i t) - R₂ t2.m) + knot b (stop t) + (d₁ 0 t - R₁ 0)

def neckBand := thicken neckT (Icc neck t1.launch)

abbrev dipStart := reel.cut reel.enter
abbrev dipTurn := reel.cut reel.turn
abbrev dipEnd := reel.cut reel.exit

/-- Between any two different prices, there is an interval of length
at least `exp(-S 209)` paying at any desired intermediate scale
(within the buckling ratio `exp(S 250)`). -/
def DepthVisits (R : 𝓡 → ℝ) : Prop :=
  ∀ {x y}, R x ≠ R y → ∀ d ∈ uIcc (R x) (R y), ∃ a b, a ≤ b ∧
    Icc a b ⊆ uIcc x y ∧ Real.exp (-(inferInstance : Params).S 209) ≤ ‖b - a‖ ∧
    ∀ t ∈ Icc a b, R t ∈ Icc d (buckle*d)

/-- API for the two depth clocks of the T2 paths. -/
class Depth₂ : Prop where
  gear : Gearing t2 R₂
  endR : R₂ t2.m = Real.exp rNeck
  line (b) : GaugeLine t2 R₂ (d₂ b)
  anti (i) : Antitone (d₂ true i)
  down (i) : AntitoneOn (d₂ false i) (Iic dipTurn)
  up {i} : i ≤ t2.m → MonotoneOn (d₂ false i) (Icc dipTurn dipEnd)
  tail (i) : AntitoneOn (d₂ false i) (Ici dipEnd)
  base_dist (i t) : d₂ false i t ≤ d₂ true i t
  away (i t) : t ∉ Ioo dipStart dipEnd → d₂ false i t = d₂ true i t
  dock {i} : i ≤ t2.m → ∀ t ∈ Icc dipStart dipEnd, d₂ true i t = splitDepth
  dip {i} : i ≤ t2.m → d₂ false i dipTurn = dipDepth

  late (b) {i t} : i ≤ t2.m → t ∈ (LaunchDepth.Track.path t1) 0 → d₂ b i t = d₁ 0 t
  lead (b) {i t} : i ≤ t2.m → t ∈ neckBand → d₂ b i t = knot b (stop t)
  cut (b) {i k t} : i ≤ t2.m → k ≤ reel.m → ‖t - reel.cut k‖ < neckT →
    d₂ b i t = knot b k
  band (b) {i k t} : i ≤ t2.m → k < reel.m → t ∈ reel.band k →
    d₂ b i t = knot b k ∨ d₂ b i t = knot b (k+1)
  reach {i} : i ≤ t2.m → ∀ d ∈ Icc 1 (R₂ i), ∃ t, d₂ true i t ∈ Icc d (buckle*d)
  visits₁ {i} : i ≤ t1.m → DepthVisits (d₁ i)
  visits₂ (b) {i} : i ≤ t2.m → DepthVisits (d₂ b i)

end PressureFeedback.Cadence

end

end OAI.MathematicalPhysics.NavierStokes
