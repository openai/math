module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Core

/-!
# Weathering the slab estimates: absolute geometry

For ADM energy/soft work, we will not only control nondegeneracy
and the start-of-stage pencils. We will have certain absolute
estimates with two derivatives on the real fields. In particular,
on top of smallness versus a spherical compactified model, we
give more precise estimates versus an AF stationary pilot — here
it matters to use a suitable choice of body coordinates after the
tide calibration.

This file describes those bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ax
open scoped Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Real annulus bounds -/

def probeR (x : V 4) (i : Fin 4) : V 4 :=
  Pi.single i (bif i == 0 then 1 else srad x)

/-- Derivatives with a radius factor per spatial derivative. -/
def AnnBoundR (C : ℝ) (l : ℕ) (f : V 4 → Sq 4 ℝ) (x : V 4) : Prop :=
  ∀ n ≤ l, ∀ v : Fin n → Fin 4,
    ∀ i j, |iteratedFDeriv ℝ n f x (probeR x ∘ v) i j| ≤ C

/-- Spherical reference for the *compactified* metric. -/
def Ticks.schR (b : Ticks ℝ) (x : V 4) : Sq 4 ℝ :=
  let tt := Matrix.vecMulVec dt dt
  let rr := Matrix.vecMulVec (dr x) (dr x)
  let lapse := 1 - 2 * b.m / srad x
  (-lapse) • tt + lapse⁻¹ • rr +
    (Real.sin (srad x) / srad x)^2 • (1 - tt - rr)

/-- Area Schwarzschild (AF comparison). -/
def schwarzR (mass : ℝ) (x : V 4) : Sq 4 ℝ :=
  let tt := Matrix.vecMulVec dt dt
  let rr := Matrix.vecMulVec (dr x) (dr x)
  let lapse := 1 - 2 * mass / srad x
  (-lapse) • tt + lapse⁻¹ • rr + (1 - tt - rr)

namespace Seed

/-- Comparison with an AF stationary pilot, Schwarzschild at infinity
(here through a sufficient radial range). -/
structure Air (s : Seed ℝ) (C η : ℝ) (pilot : V 4 → Sq 4 ℝ) : Prop where
  smooth : ContDiff ℝ ∞ pilot
  stationary (x : V 4) : StationaryAt pilot x
  symm (x : V 4) : (pilot x).IsSymm
  mass : |s.mass - 1| ≤ η
  close (x : V 4) : srad x ∈ Set.Icc 3 (2/s.m) →
    AnnBoundR (η / srad x ^ 2) 2 (pilot - schwarzR s.mass) x
  ricci (x : V 4) : srad x ∈ Set.Icc 3 (2/s.m) →
    AnnBoundR (s.m ^ 100) 1 (EE.Spot.ricci pilot) x
  gap : ∀ x ∈ s.DomR (-1/4), AnnBoundR (C * srad x ^ 2) 2
    (fun y => s.g y - pilot (s.m⁻¹ • y)) x
  ann : ∀ x ∈ s.DomR (-1/4), AnnBoundR η 2 (s.g - s.schR) x

def air (s : Seed ℝ) (C η : ℝ) : Prop :=
  ∃ pilot, s.Air C η pilot

end Seed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
