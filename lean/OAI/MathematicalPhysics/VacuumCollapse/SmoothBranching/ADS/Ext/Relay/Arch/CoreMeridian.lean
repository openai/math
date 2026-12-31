module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coin

/-!
# Meridian problem given ray estimates

In the arch calculation, separate out the analysis purely in the
meridian. Start with estimates on paths and their dependence on
launch data. Find the dial, exhibit three thin families and the
hook graph, and work out the geometry of their separation and
transverse crossings (assuming the exact reversibility on ascent).
This file states which estimates suffice for that analysis. They
are extracted from the round-ray approximation separately; they
include coarse derivative estimates on a broad window, not requiring
the sharp angular accuracy needed in e.g. the torque calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Geod ZoomCalc AxK Set
open ZoomCalc.Cart (size)
open scoped Matrix

open Ultra

abbrev ShotPt (A : Type) := Turn A × A

variable [Request] [Design] [Block]

namespace Forge

variable [Zoom] (f : Forge K)

/-- Window in the turn parameters. -/
def turns : Set (Turn K) :=
  {p | |p.1 - crown| ≤ f.m^994 ∧
       |p.2.1 - 0.05010973885| ≤ 1e-5 ∧ |p.2.2| ≤ 1e-5}

/-- Window in the turn parameters and time. -/
def window : Set (ShotPt K) :=
  f.turns ×ˢ {t | |t| ≤ 1.6}

/-- Neighborhood of the window. -/
def room (dw : ℝ) : Set (ShotPt K) :=
  {y | ∃ x ∈ f.window, y ∈ disc (fee dw 604) x}

def cap : K := (f.d ^ s 601)⁻¹

/-- Coarse regularity. -/
structure Smooth (dw : ℝ) (F : ShotPt K → Spot K) : Prop where
  lifts : LiftsOn F (f.room dw)
  hol {x} : x ∈ f.window → Hol F (disc (fee dw 604) x)
  coin {x} : x ∈ f.window → Coin F x f.cap f.cap f.cap

/-- Uncurried meridian position. -/
def pointAt : ShotPt K → Spot K := Function.uncurry f.spot

/-- Velocity. -/
def vectorAt : ShotPt K → Spot K := Function.uncurry f.vector

/-- Velocity per unit scaled time. -/
def headingAt : ShotPt K → Spot K := Function.uncurry f.heading

/-- Partial derivative with respect to affine time. -/
def along (F : ShotPt K → Spot K) (x : ShotPt K) : Spot K :=
  difZ F x (0,1)

/-- Partial derivative in a turn parameter direction. -/
def pulse (F : ShotPt K → Spot K) (h : Turn K) (x : ShotPt K) : Spot K :=
  difZ F x (h,0)

/-- Admissible variation; only a small change in Y. -/
def steps : Set (Turn K) := {h | size h ≤ 2 ∧ |h.1| ≤ 2*f.μ}

/-- First variation estimates. -/
structure Ruffle (p h : Turn K) (t : K) : Prop where
  mixed : along (pulse f.pointAt h) (p,t) = pulse f.vectorAt h (p,t)
  y : |(pulse f.pointAt h (p,t)).1 - h.1*K.cos t| ≤ f.m^980
  vy : |(pulse f.vectorAt h (p,t)).1 + h.1*K.sin t| ≤ f.m^980
  hy : |(pulse f.headingAt h (p,t)).1 + h.1*K.sin t| ≤ f.m^980
  r : |(pulse f.pointAt h (p,t)).2 -
    (h.2.1 * Round.cosh t + h.2.2 * Round.sinh t)| ≤ 1e-15
  vr : |(pulse f.vectorAt h (p,t)).2 -
    (h.2.1 * Round.sinh t + h.2.2 * Round.cosh t)| ≤ 1e-15
  hr : |(pulse f.headingAt h (p,t)).2 -
    (h.2.1 * Round.sinh t + h.2.2 * Round.cosh t)| ≤ 1e-15

/-- Path estimates. -/
structure Shape (p : Turn K) (t : K) : Prop where
  reaches : Reaches f.g (f.seed p) t
  frame : Round.Frame f.S f.g (f.ray p t)
  hol_pos : HolAt (f.pos p) t
  deriv : difZ (f.pos p) t 1 = Geod.vel f.g (f.ray p t)
  speed : along f.pointAt (p,t) = f.vectorAt (p,t)

  y : |f.Y p t - crown*K.cos t| ≤ f.m^980
  vy : |f.Y' p t + crown*K.sin t| ≤ f.m^980
  ay : |(along f.vectorAt (p,t)).1 + crown*K.cos t| ≤ f.m^980
  ahy : |(along f.headingAt (p,t)).1 + crown*K.cos t| ≤ f.m^980

  r : |f.R p t - (0.08 + (p.2.1-0.08)*Round.cosh t + p.2.2*Round.sinh t)| ≤ f.m^980
  vr : |f.R' p t - ((p.2.1-0.08)*Round.sinh t + p.2.2*Round.cosh t)| ≤ f.m^980
  ar : |(along f.vectorAt (p,t)).2| ≤ (f.m^6)⁻¹
  ahr : |(along f.headingAt (p,t)).2| ≤ (f.m^6)⁻¹
  polar : |t| ≤ 1.4 → |(along f.vectorAt (p,t)).2 - (f.R p t - 0.08)| ≤ f.m^980
  jerk : |t| ≤ 1.4 → size (along (along f.vectorAt) (p,t)) ≤ f.m⁻¹
  shift {h} : h ∈ f.steps → f.Ruffle p h t

/-- Initial data. -/
structure Origin (p : Turn K) : Prop where
  seed : Round.Seed f.S f.g (f.seed p)
  west : f.amount p ∈ Icc 2.99 3.01
  launch : Geod.vel f.g (f.seed p) = f.aim p
  point : f.pointAt (p,0) = (p.1,p.2.1)
  vector : f.vectorAt (p,0) = (0,p.2.2)
  point_shift (h) : pulse f.pointAt h (p,0) = (h.1,h.2.1)

/-- Input, with estimates extracted from the round-ray approximation. -/
structure Estimate (dw : ℝ) : Prop extends Targets f, Tiny f dw where
  point : f.Smooth dw f.pointAt
  vector : f.Smooth dw f.vectorAt
  heading : f.Smooth dw f.headingAt
  origin {p} : p ∈ f.turns → f.Origin p
  shape {p t} : (p,t) ∈ f.window → f.Shape p t

/-- Output of the contraction. -/
structure Solved : Prop extends Drawn f where
  tilt : |f.tilt| ≤ 1

/-- Geometry after use of reversibility on ascent. -/
structure Spread (dw : ℝ) : Prop where
  velocity : f.d^s 610.2 ≤ f.core.2.2
  needle {k x t} : |x| ≤ f.breadth → t ∈ f.span → f.Needle k x t
  skew {k j x y t u} : |x| ≤ f.breadth → t ∈ f.span →
    |y| ≤ f.breadth → u ∈ f.span →
    size (f.lineSpot k x t - f.lineSpot j y u) ≤ f.d^s 623 →
    f.Skew k j x y t u
  /-- Inverse Lipschitz in a single copy. -/
  close {k x y t u} : |x| ≤ f.breadth → t ∈ f.span →
    |y| ≤ f.breadth → u ∈ f.span →
    |x-y| + |t-u| ≤ size (f.lineSpot k x t - f.lineSpot k y u) / f.d^s 614
  hook : f.Hook dw
  area {k x t} : |x| ≤ f.breadth → t ∈ f.span →
    f.d^s 610.9 ≤ cross (f.lineVel k x t) (f.lineDir k x t)
  /-- Toward either endpoint, remaining time is controlled by Y. -/
  left {k x t u} : |x| ≤ f.breadth → t ∈ f.span → u ∈ uIcc 0 t →
    |t-u| ≤ 100 * f.Y (f.bend k x) u

end Forge

/-- Renderer taking the targets and a model for meridian position. -/
def Etches
    (q : Spot ℝ → Spot ℝ → (ShotPt ℝ → Spot ℝ) → Dial ℝ × (ℝ → ℝ)) : Prop :=
  ∀ [Zoom] {f : Forge K} {dw}
    {x y : Hy (Spot ℝ)} {g : Hy (ShotPt ℝ → Spot ℝ)},
  f.Estimate dw → Reads f.up x → Reads f.down y →
  ModelsOn f.pointAt g f.window →
  Reads f.dial (q x y g).1 ∧ ModelsOn f.hook (q x y g).2 (Icc 0.30 0.98)

/-- Meridian part of the arch construction. -/
class MeridianTheory : Prop where
  solve : ∀ [Request] [Design] [Block] [Zoom] {f : Forge K} {dw},
    f.Estimate dw → f.Solved
  spread : ∀ [Request] [Design] [Block] [Zoom] {f : Forge K} {dw},
    f.Estimate dw → f.Mirror → f.Spread dw
  etcher : ∀ [Request] [Design] [Block], ∃ q, Etches q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
