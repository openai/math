module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.RaysZ

/-!
# Shell patches in the escape argument

For the packet estimates used in ADS `yescape`, and the actual
construction of the escape function, we work on spacetime patches on
the shell scale. Here we call these cabins.

* The center can be on either side of the wall.
* The radius is the width, floored at roughly `N/P`.
* `spot` would cover the support of a partition bump.
* We use **unwrapped** time.

The core case is when `R * P` is not too big; this happens only very
near a mark. For this case we set up normalized coordinates and some
facts about their geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open RM Ultra Years
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

structure Cabin where
  /-- Center. -/
  c : ESU
  /-- Chart. -/
  s : Patch
  /-- Radius. -/
  R : ℝ

namespace Cabin
variable (C : Cabin)

def seat : V 4 := C.s.loc C.c

def spot : Set ESU := Metric.closedBall C.c (0.0000015 * C.R)

/-- The chart input. -/
def coord (y : V 4) : V 4 := C.seat + C.R • ((C.s.freq C.seat)ᵀ *ᵥ y)

/-- Normalized plot. -/
def plot (y : V 4) : ESU := C.s.pt (C.coord y)

/-- Spatial part. -/
def scatter (x : V 3) : S3 := (C.plot (vecT 0 x)).2

/-- Scaled Jacobian in the frame. -/
def J (y : V 4) : Mat 4 4 := (C.s.cot (C.coord y))ᵀ * (C.s.freq C.seat)ᵀ

/-- Geometry of the normalized plot in the core case. -/
structure Precise : Prop where
  coord (y : V 4) : ‖y‖ ≤ 1 → ‖C.coord y‖ ≤ 1/8
  chord (x x' : V 3) : ‖x‖ ≤ 1 → ‖x'‖ ≤ 1 →
    rad ((C.scatter x).1 - (C.scatter x').1) ≤ C.R * (1 + √(C.R)) * rad (x - x')
  dist (y : V 4) : ‖y‖ ≤ 1 → dist (C.plot y) C.c ≤ 1.8 * C.R * ‖y‖
  spot (p) : p ∈ C.spot → ∃ y : V 4, ‖y‖ ≤ 0.000004 ∧ C.plot y = p
  pole (p : ESU) : p ∈ Metric.closedBall C.c C.R → 0.9 < |ESU.z p|

variable [Request] [Design]

section
variable [Moment] [Horizon]

structure Shape : Prop where
  time : C.c.1 ∈ Set.Icc (-0.72 * L) (tT - 0.04 * L)
  pos : 0 < C.R
  le : C.R ≤ 1
  width : Leak.width C.c ≤ 4 * C.R
  chart : C.s.valid C.c
  seat : ‖C.seat‖ ≤ 0.1

variable [Tempo]

def Λ : ℝ := C.R * P C.c.1

def Core : Prop := C.Λ ≤ N ^ (Null.Bcore + 1)

end

end Cabin

structure Valid [Request] [Design] [Scene] [Pace] [Span] (C : Hy Cabin) : Prop where
  shape : Ev C.Shape
  floor : N ≲[faint] C.Λ
  annulus : C.Λ ≲[faint] N ∨ Ev (C.R ≤ 10 * Leak.width C.c)

class CabinAPI [Request] [Design] [Scene] [Pace] : Prop where
  cd_plot (C : Cabin) : Cd (flat 4) ESU ∞ C.plot
  jac_plot (C : Cabin) (y : V 4) :
    ESU.coframe (C.plot y) * jac (flat 4) ESU C.plot y = C.R • C.J y
  det (C : Cabin) (y : V 4) : (C.J y).det ≠ 0
  smooth (C : Cabin) : ContDiff ℝ ∞ C.J
  plot_eq (C : Cabin) (y : V 4) :
    C.plot y = (C.c.1 + C.R * y 0, C.scatter (space y))
  plot_zero (C : Cabin) (hc : C.s.valid C.c) : C.plot 0 = C.c
  scatter_eq (C : Cabin) (x : V 3) :
    C.scatter x = C.s.sp.pt (space C.seat + C.R • ((C.s.sp.freq (space C.seat))ᵀ *ᵥ x))
  small [Span] [GoodSpan] {C : Hy Cabin} (h : Valid C) (hc : Ev C.Core) :
    Ev (C.R ≤ m ^ (gam / 2))
  precise [Span] [GoodSpan] {C : Hy Cabin} (h : Valid C) (hc : Ev C.Core) :
    Ev C.Precise
  jet [Span] [GoodSpan] {C : Hy Cabin} (h : Valid C) (hc : Ev C.Core)
      (y : Hy (V 4)) (hy : Ev (‖y‖ ≤ 1)) :
    AllJetAt .base C.R (fun z => C.J z - 1) y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
