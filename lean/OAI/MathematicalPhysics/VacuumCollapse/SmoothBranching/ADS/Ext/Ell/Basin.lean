module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometry for routing stresses

A basin is a waste region with paths reaching a terminal region.
At the terminal region we can move vertically along meridians
through the equator. We take advantage of symmetry under reversal there.

The path condition has two quantitative aspects:

* clearance (`θ`), allowing translations of a path by nearby starting points
  and linearly increasing clearance around the path;
* a speed bound to facilitate ODE estimates, including when entering
  a high-curvature region near the equatorial circle r=3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell

set_option autoImplicit false

@[expose] public section

open scoped Real ContDiff
open Ax

structure Region (W : Set (V 4)) : Prop where
  radial : ∀ x ∈ W, srad x ∈ Set.Icc 2.6 4
  time : ∀ t, Set.MapsTo (shiftT t) W W
  axial : ∀ z, Set.MapsTo (rot z) W W
  rev : Set.MapsTo Ax.rev W W

/-- A vertically filled region near the equator. -/
structure Terminal (D : Set (V 4)) : Prop extends Region D where
  low : ∀ x ∈ D, |x 3| ≤ 1/2
  filled : ∀ x ∈ D, ∀ y : V 4, srad y = srad x → |y 3| ≤ |x 3| → y ∈ D

structure Route (h θ : ℝ) (W D : Set (V 4)) (x : V 4) (ζ : ℝ → V 4) : Prop where
  cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 1 ζ t
  start : ζ 0 = 0
  speed : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv ζ t‖ ≤ |Real.log h| ^ (0.1 : ℝ)
  slow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |srad (x + ζ t) - 3| + |(x + ζ t) 3| ≤ √h →
    ‖deriv ζ t‖ ≤ h ^ (0.2 : ℝ)
  through : ∀ y ∈ W, dist y x ≤ θ →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.closedBall (y + ζ t) (t*θ) ⊆ W
  finish : Metric.closedBall (x + ζ 1) θ ⊆ D

structure Basin (h θ : ℝ) (W D : Set (V 4)) : Prop extends Region W where
  clearance : 0 < θ
  small : θ ≤ h ^ 10
  terminal : Terminal D
  sub : D ⊆ W
  route : ∀ x ∈ W, ∃ ζ, Route h θ W D x ζ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell
