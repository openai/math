module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Stages
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.EstimateThroughOneTiltedStroke
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stamp


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp

open Analysis.AsymptoticField MovingDomain ApertureScript Orr StressInverse Cadence PortEnvironment
open ClockAgreement Set
open BufferedCylinder (Day Hall Signal Appointment)
open Material (Farm)
open scoped FastCol

variable [Scale] [Params]

/-- By sale type (tier) and cargo (free parameters of the desk).
A pair of deep and shallow launches (long/short screens) with
their depth-price functions and the temporal width profile used
for wide tests. -/
structure Almanac where
  d : ProbeBudget
  pair : PathPair
  /-- Depth R of the long launch. -/
  deep : 𝓡 → ℝ
  /-- Depth R of the short launch. -/
  shallow : 𝓡 → ℝ
  /-- Wide temporal widths. -/
  wide : 𝓡 → Set 𝓡

namespace Almanac

variable (a : Almanac)

abbrev tier := a.d.tier
/-- Tilt scale. -/
abbrev b := a.tier.which (price 360) (price 360) (ki 0.41)
/-- Vertical loss (below b² for K). -/
abbrev h := a.tier.which (a.b ^ 2) (a.b ^ 2) (ki 0.75)

/-- Depth cap — long launch. -/
abbrev top := a.tier.fee 420.1 450.1 811.1
/-- Depth cap — short launch. -/
abbrev short := a.tier.which (price 403.1) (price 437.1) (ki 0.56)
/-- Depth cap — active times. -/
abbrev late := a.tier.fee 300 335.2 510.2

/-- Active times for all sales in this configuration. -/
abbrev active := a.tier.which scan a.d.days a.d.days

/-- Full fee in the scalar envelopes. -/
abbrev loss := a.tier.fee 306.7 331.1 351.3

/-- A price used to specify temporal widths relative to reach. -/
abbrev tag := a.tier.fee 306.6 330.2 351

/-- Smallness of the widths available in the wide test. -/
abbrev ink := (a.tier.fee 327 352.9 352.9)⁻¹

abbrev c := a.pair.comparison

abbrev slow := a.tier.which (scrollO a.d) (scrollO a.d) (flowQ a.d.act endDay)

structure Span (g : 𝓡 → ℝ) (D : Set 𝓡) (top : ℝ) : Prop where
  op : IsOpen D
  ord : D.OrdConnected
  hours : D ⊆ Ports.hours
  range {t} : t ∈ D → g t ∈ Icc 1 top

/-- The conditions of the slow sale about time only. -/
structure Slow : Prop where
  good (land) : (lot a.d land).OK → (slowRun a.d land).Good
  start : a.slow.a ∈ a.d.days
  tail : ∀ t ∈ a.d.U, a.slow.a ≤ t → t ∈ a.d.days
  widths : ∀ t ∈ a.d.days, ∀ v ∈ a.d.clock.width t, ‖v‖ * rateH a.d < ‖a.slow.delay‖
  rest : ∀ t ∈ a.d.U, a.slow.b ≤ t → ‖t - a.slow.b‖ * rateH a.d < ‖a.slow.delay‖

def scanRad := (rateH a.d)⁻¹

/-- If still very deep at t, all the way from launch was at least as deep. -/
def Down (g : 𝓡 → ℝ) (launch : 𝓡) : Prop :=
  ∀ t, a.b ^ 5 < g t ^ 4 → ∀ s ∈ uIcc launch t, g t ≤ g s

/-- Timing and price commitments for individual screens. -/
structure Timed : Prop where
  -- Prices at the two launches (long and short).
  deep : a.Down a.deep a.d.launch
  deepShort : a.Down a.shallow a.c.a'
  window {t} : t ∈ a.d.dial.window → a.tier.fee 303 336 400 ≤ a.deep t
  exposed : Ports.exposure ⊆ a.d.days
  -- Identification with the E/P/K pair.
  same : a.d.U = a.c.U
  launch : a.d.launch = a.c.a
  era : a.c.OK
  span : Span a.deep a.d.U a.top
  part : Span a.shallow a.c.U' a.short
  -- Desk times.
  runway : Runway a.d
  slow : a.tier ≠ .E → a.Slow
  fast_ok (land) : (lot a.d land).OK → (fastRun a.d land).Good
  -- On common part.
  opened : IsOpen a.active
  scan_active : scan ⊆ a.active
  suffix : a.active ⊆ a.c.S
  in_long : a.active ⊆ a.d.U
  late {t} : t ∈ a.active → a.deep t ≤ a.late
  scan_depth {t} : t ∈ scan → a.deep t = 1
  same_price : EqOn a.deep a.shallow a.active
  -- Widths.
  wide_zero {t} : t ∈ a.d.U → 0 ∈ a.wide t
  has_width {t} : t ∈ a.d.U → a.d.clock.width t ⊆ a.wide t
  day : ∀ t ∈ a.d.U, ∀ w ∈ a.wide t, ∀ z ∈ MovingDomain.slit,
    t + z * w ∈ a.d.U ∧ a.deep (t + z * w) = a.deep t
  ink : ∀ t ∈ a.d.U, ∀ w ∈ a.wide t, ‖w‖ ≤ a.ink
  reach : ∀ t ∈ a.d.U, ∀ w ∈ a.wide t, ‖w‖ ≤ Ports.reach t / a.tag
  for_scan : ∀ t ∈ scan, a.scanRad ≤ Ports.reach t / a.tag
  for_scan_K : a.tier = .K → ∀ t ∈ scan, ∀ w : 𝓡, ‖w‖ ≤ a.scanRad → w ∈ a.wide t

/-! ## Shape hypotheses -/

abbrev Y (t : 𝓡) := rise a.h (a.deep t)
abbrev m (t : 𝓡) := M a.b (a.deep t)

def ScaleOf (C u size : ℝ) : Prop := size ≤ C * u ∧ u ≤ C * size

/-- Scalar envelopes taken as input to the real price argument. -/
structure Envelope (s : Seat) (C : ℝ) (t : 𝓡) : Prop where
  speed : ScaleOf C ((a.deep t / a.m t) ^ 2) ‖(s.shape t).Q‖
  gap : ScaleOf C (a.deep t ^ 3 / (a.m t) ^ 2) ‖(s.shape t).r‖
  eta : ‖(s.shape t).η‖ ≤ C * (a.Y t / a.m t)
  huge : a.b ≤ a.deep t → a.b ^ 3 ≤ C * max ‖(s.shape t).η‖ ‖(s.shape t).r‖
  drift : ‖deriv (fun u => (s.shape u).η) t‖ ≤ C * ‖(s.shape t).r‖

structure Measured (s : Seat) : Prop where
  launch : s.launch = a.d.launch
  good : s.Good a.d.U
  estimate : ∀ t ∈ a.d.U, a.Envelope s a.loss t

/-- In K: cheaper envelopes in a deep regime. -/
def Cooled (s : Seat) : Prop :=
  ∀ t ∈ a.d.U, price 500 ≤ a.deep t → a.Envelope s (small 207.9) t

/-- Beacon rapidity calibration on watch. -/
def Calibrated (s : Seat) (len : 𝓡) : Prop :=
  ∀ t ∈ watch, ‖(s.shape t).D / len - 1‖ < 1

/-! ## P scalar output -/

structure RealI (s : Seat) : Prop where
  stamp (x) : Calibrated s bulbI →
    ((chirpI a.d).atLabel x).Stamp a.d.U s meshP (price 354) (rateH a.d)
  reaches (x) : ∀ i ∈ irange 0 2,
    ∀ p ∈ ((chirpI a.d).atLabel x).licenses s i, |p / widthP| ≤ 1 / 4

/-- Mesh clearance test for beacon bias. -/
def CellarI [Badge] (s : Seat) : Prop :=
  ∀ x, ∀ b ∈ irange 0 2,
    Vintage.Stamp s ((scoreI.lane 0).rate b x) 0 widthP meshP a.d.U

structure RealO (s : Seat) : Prop where
  stamp : (scrollO a.d).Stamp a.d.U s meshP (price 354)
  reaches : ∀ b ∈ (scrollO a.d).beats.keys, ∀ p ∈ (scrollO a.d).licenses s b, |p / widthP| ≤ 1 / 4

/-! ## Q scalar output -/

/-- Size unit at the current depth, from the slope window width,
peak displacement (from anchor d) and gap. -/
def addr (s : Seat) (L d t : 𝓡) :=
  max ‖widthQ L‖ (max ‖s.peak L t - s.peak L d‖ ‖(s.shape t).r‖)

abbrev fee := price 351.4

/-- Two ways of paying for η displacement costs: integrating
the drift through the lower-depth regime, or the η bounds alone. -/
def Pays (s : Seat) (d t : 𝓡) (x : ℝ) : Prop :=
  (∀ u ∈ uIcc d t, a.deep u < a.b ∧ ‖(s.shape u).r‖ ≤ x) ∨
    (max (a.Y t / a.m t) (a.Y d / a.m d) ≤ x)

/-- Comparing to that size unit, through the long launch. -/
structure Peak (s : Seat) (L d t : 𝓡) : Prop where
  clock : ‖L * (s.time t - s.time d)‖ ≤ fee * addr s L d t
  speed : ‖L * (s.shape t).Q‖ ≤ fee * addr s L d t
  budget : a.Pays s d t (fee * addr s L d t)

/-- At high depth in the cooled regime: tighter comparison, even
accounting for any allowed shift within the slope window. -/
def Low (s : Seat) (L d t : 𝓡) : Prop :=
  ∀ p : 𝓡, ‖p - s.peak L d‖ ≤ ‖widthQ L‖ →
    ‖L * (s.shape t).Q‖ ≤ small 207 * max ‖s.peak L t - p‖ ‖(s.shape t).r‖

/-- Tests for one Q lane/beat. -/
structure Gauge (s : Seat) (L d : 𝓡) : Prop where
  through : ∀ t ∈ a.d.U, a.Peak s L d t
  cheap : a.Cooled s → ∀ t ∈ a.d.U, price 519 ≤ a.deep t → Low s L d t
  stamp : Vintage.Stamp s L (s.peak L d) (widthQ L) meshQ a.d.U

abbrev sheetQ := flowQ a.d.act endDay

variable [Material.Farm]

/-- Within one quarter width of window center. -/
def fits (s : Seat) (x : AsymptoticVector3) (i : Fin 6) (b p : 𝓡) : Prop :=
  let L := rateQ i b x
  |(p - s.peak L (anchorQ a.d.act i)) / widthQ L| ≤ 1 / 4

structure RealQ (s : Seat) (x : AsymptoticVector3) : Prop where
  slow : a.sheetQ.Stamp a.d.U s meshQ (speeds 2)
  fast (i) : Calibrated s (bulbQ (cyan i) x) →
    ((airQ (cyan i)).atLabel x).Stamp a.d.U s meshQ (speeds 2) (rateH a.d)
  reaches (i) : ∀ b ∈ a.sheetQ.beats.keys, ∀ p ∈ a.sheetQ.licenses s b, a.fits s x (ord i) b p
  reaches_fast (i) : ∀ b ∈ irange 0 2, ∀ p ∈ ((airQ (cyan i)).atLabel x).licenses s b,
    a.fits s x (cyan i) b p
  wide (i) : ∀ b ∈ irange 0 (topQ i), a.Gauge s (rateQ i b x) (anchorQ a.d.act i)

end Almanac

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [WindingPlacement.Interlude] [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
variable [LaunchLabels.Address] [Material.Farm]

def bookE (c : Cargo) : Almanac :=
  ⟨Launch.Duo.desk c, pairE, d₁ nodeN, d₁ shortE, Launch.Proto.clock.width⟩

def bookP (c : Cargo) : Almanac :=
  ⟨Launch.Strip.desk c, pairP, d₁ nodeStar, d₁ shortP, Launch.Strip.clock.width⟩

def bookK (c : Cargo) : Almanac :=
  ⟨Launch.K.desk c, pairK, d₂ false nodeV, d₂ false t2.m, Launch.Strip.clock.width⟩

class TimeStamps [Badge] : Prop where
  e {c} : (bookE c).Timed
  p {c} : (bookP c).Timed
  k {c} : (bookK c).Timed
  watched : watch ⊆ Ports.exposure
  rise {t} : t ∈ (LaunchDepth.Track.screen t2) nodeV → t ≤ Era.rise → price 519 ≤ d₂ false nodeV t
  duo {c s} : (bookE c).Measured s → (bookE c).RealI s ∧ (bookE c).CellarI s
  strip {c s} : (bookP c).Measured s → (bookP c).RealI s ∧ (bookP c).RealO s
  q {c s} : (bookK c).Measured s → ∀ x ∈ yard 8, (bookK c).RealQ s x

end PressureFeedback.LeadingFrame.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
