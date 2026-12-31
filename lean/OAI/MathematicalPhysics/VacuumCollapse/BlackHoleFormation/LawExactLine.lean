module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution.PhysicalSolution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSignal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Comparison
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceMarket

/-!
# One measuring line, exact visibility threshold and calibration
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

noncomputable section
open SmoothBranching

section
namespace Solution

variable (s : Solution)

/-- Marked, future timelike free-fall clock, parametrized by proper time with
the marked point at time zero. We use its maximal geodesic in the development.
Topology: initial data on the unit tangent bundle. -/
abbrev Clock := {p : Tangent s.M // p.base ∈ s.R ∧ s.g.UnitTime p}

/-- The clock's worldline crosses into the black region at reading `τ`. -/
structure Crosses (p : s.Clock) (τ : ℝ) : Prop where
  pos : 0 < τ
  live : s.g.Lives s.R p τ
  earlier_visible {t} : s.g.Lives s.R p t → t < τ → s.g.pos s.R p t ∈ s.sky.visible
  center_horizon : s.g.pos s.R p τ ∈ s.sky.horizon s.R
  later_black {t} : s.g.Lives s.R p t → τ < t → s.g.pos s.R p t ∈ interior (s.sky.black s.R)

/-- Clock reading `t` and event `x` match by first arrival to a given
generator of future null infinity. -/
def Matches (p : s.Clock) (x : s.M) (θ : sph 2) (t : ℝ) : Prop :=
  s.g.Lives s.R p t ∧
    ∃ u, s.sky.first x θ u ∧ s.sky.first (s.g.pos s.R p t) θ u

/-- Logarithmic visible curvature, used when curvature is bounded on the visible set. -/
def logPeak : ℝ :=
  sSup ((fun p => Real.log (1 + |s.g.kretsch p|)) '' s.sky.visible)

end Solution
end

namespace Law

open SmoothBranching.ADS.Star (Core)
open Set SmoothBranching.World Filter

/-- A single segment of experiments, with contact at parameter zero. -/
structure Line where
  /-- Solutions; for the measurement we use only values on the segment
  at and just above contact. -/
  s : ℝ → Solution
  /-- Bondi time to optical calibration parameter in the late exterior. -/
  depth : ℝ → sph 2 → ℝ → ℝ
  /-- Final surface gravity. -/
  kappa : ℝ → ℝ

  /-- Chamber metric and periods. -/
  c : Core
  /-- Embeddings of the common interior. -/
  place : (h : ℝ) → V 4 → (s h).M
  /-- Calendar speed (log scale per coordinate time in the interior). -/
  ρ : ℝ
  /-- Address on seam zero of chamber E. -/
  z : V 3
  /-- Chamber emitters. -/
  beacon : Beacon

namespace Line

/-- Open interior cylinder. -/
def chamber : Set (V 4) := interior iCoords

def late (T : ℝ) : Set (V 4) := {p ∈ chamber | T < p 0}

variable (l : Line)

def L := l.ρ * l.c.T

def γ := 4 * l.ρ / l.c.decay

abbrev g := Lor.ofSlice l.c.gi
abbrev B := bill l.c l.z

def peak (d : ℝ) := (l.s (Real.exp (-d))).logPeak

def Bounded (h : ℝ) : Prop :=
  ∃ K, ∀ x ∈ (l.s h).sky.visible, |(l.s h).g.kretsch x| ≤ K

/-- Visibility suppresses as the pulse increment exceeds the inverse cost. -/
def Band : Prop :=
  ∃ C T, ∀ᶠ d in atTop, ∀ p ∈ late T,
    let h := Real.exp (-d)
    let x := l.place h p
    let price := l.B ⌊p 0 / l.c.T⌋₊
    (price + C ≤ d → x ∈ (l.s h).sky.visible) ∧
      (d ≤ price - C → x ∉ (l.s h).sky.visible)

structure Embedded (h : ℝ) : Prop where
  iso : l.g.IsoEmb (l.s h).g 2 chamber (l.s h).R (l.place h)
  start : (l.s h).a = l.beacon.a
  emit {i t} : t ∈ (l.s h).I i →
    (l.s h).emit i t = l.place h (l.beacon.emit i t)
  signal : (l.s h).sky.Signal (l.s h).g (l.s h).R

structure Ready (h : ℝ) : Prop extends l.Embedded h where
  complete : (l.s h).sky.dom = univ
  depth (n) : StrictMono (l.depth h n) ∧ Function.Surjective (l.depth h n)
  kappa_pos : 0 < l.kappa h
  round : ∀ ε > (0 : ℝ), ∀ᶠ d in atTop, ∀ n,
    |l.depth h n (d / l.kappa h) / d - 1| ≤ ε
  bounded : 0 < h → l.Bounded h

structure Base : Prop where
  smooth : l.g.Regular 2 chamber
  rate : 0 < l.ρ
  period : 0 < l.c.T
  decay : 0 < l.c.decay
  steps : PositiveSteps l.B
  valuable : l.beacon.Valuable l.c l.ρ
  market : Market l.ρ l.c
  premium : Premium l.c l.z
  range : RangeBound l.c l.ρ

structure Regular : Prop extends l.Base where
  peak : PeakScale (4 * l.L) l.B l.peak

/-- Proposition "Threshold for one emission". The arrival bound is stated
in calibration units: equivalent, since the function giving optical time from
the calibration parameter is uniformly bi-Lipschitz. In particular it does not
just say that the arrival is asymptotic to a multiple of minus log gap. -/
structure Exact (h₀ T : ℝ) (threshold : V 4 → ℝ) : Prop where
  positive : 0 < h₀
  ready : ∀ h ∈ Icc 0 h₀, l.Ready h
  bounds : MapsTo threshold (late T) (Ioo 0 h₀)
  scale : ∃ C, ∀ p ∈ late T,
    |Real.log (threshold p) + l.B ⌊p 0 / l.c.T⌋₊| ≤ C
  visible {p h} : p ∈ late T → h ∈ Icc 0 h₀ →
    (l.place h p ∈ (l.s h).sky.visible ↔ h < threshold p)
  first : ∃ C, ∀ p ∈ late T, ∀ h ∈ Ico 0 (threshold p), ∀ n,
    ∃ u, (l.s h).sky.first (l.place h p) n u ∧
      |l.depth h n u + Real.log (threshold p - h)| ≤ C
  continuous : ContinuousOn threshold (late T)
  decreases {p q} : p ∈ late T → q ∈ late T →
    l.g.Chron chamber p q → threshold q < threshold p
  horizon {p h} : p ∈ late T → h ∈ Icc 0 h₀ →
    (l.place h p ∈ (l.s h).sky.horizon (l.s h).R ↔ threshold p = h)

/-- Clock patch at contact. -/
structure Patch where
  set : Set (l.s 0).Clock
  /-- Crossing time. -/
  τ : (l.s 0).Clock → ℝ

namespace Patch
variable {l} (p : l.Patch)

/-- `t` is relative to crossing time. -/
def First (x : (l.s 0).Clock) (t : ℝ) (n : sph 2) (u : ℝ) : Prop :=
  (l.s 0).g.Lives (l.s 0).R x.val (p.τ x + t) ∧
    (l.s 0).sky.first ((l.s 0).g.pos (l.s 0).R x.val (p.τ x + t)) n u

structure Valid : Prop where
  isOpen : IsOpen p.set
  nonempty : p.set.Nonempty
  crosses : ∀ x ∈ p.set, (l.s 0).Crosses x (p.τ x)
  forward : ∃ C, ∀ᶠ d in atTop, ∀ x ∈ p.set, ∀ n,
    ∃ u, p.First x (-Real.exp (-d)) n u ∧ |l.depth 0 n u - d| ≤ C
  backward : ∃ C D, ∀ x ∈ p.set, ∀ n u, D ≤ l.depth 0 n u →
    ∃ t, (∀ t', p.First x t' n u ↔ t' = t) ∧
      t < 0 ∧ |l.depth 0 n u + Real.log (-t)| ≤ C

end Patch
end Line
end Law

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
