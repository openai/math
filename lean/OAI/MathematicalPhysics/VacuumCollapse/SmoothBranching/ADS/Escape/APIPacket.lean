module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APICabin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPhase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISpine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry

/-!
# Packet estimates on the actual spacetime

Input to the weight construction of ADS `yescape`. Here we describe
the estimates we need.

* Everywhere on useful patches we recover an improvement of the
  bootstrap pointwise bound.
* In the exterior case (shell scale large compared to the wavelength),
  stripe estimates: if the gradient of the solder is not paid for by
  a time error, we're close to a cone sheet, and have an estimate for
  the gradient of the metric contracted against the null direction there.
* In the core case, we have either the exact background solder or
  the hypotheses to build the momentum correction, in normalized
  coordinates; see `Phase`.

We use the singular metric for the last purpose only. In particular
`dgGap` uses the compact metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open MeasureTheory Ultra Action Years Leak.Rays
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Closed side (we request both estimates at the wall). -/
def side (b : Bool) (p : ESU) : Prop :=
  if b then 0 ≤ ESU.z p else ESU.z p ≤ 0

variable [Dial] [Fleet] [Vessel]

section Internal
variable [StagePt] [Voyage] [Aim] [UIdx]

def trueLeg (b : Bool) : ESU → Mat 4 4 :=
  if b then fun p => (actual p).solder else otherSolder actual

def trueG (b : Bool) (p : ESU) : Mat 4 4 :=
  (trueLeg b p)ᵀ * ESU.eta * trueLeg b p

def legGap (b : Bool) := trueLeg b - splitSolder b

def dGap (b : Bool) (p : ESU) (i : Fin 4) := Ederiv i (legGap b) p

def dgGap (b : Bool) (p : ESU) (i : Fin 4) := Ederiv i (trueG b - splitMetric b) p

namespace Cabin
variable (C : Cabin)

def metric (y : V 4) : Mat 4 4 :=
  (ESU.z (C.plot y) ^ 2)⁻¹ •
    ((C.J y)ᵀ * trueG (face C.c) (C.plot y) * C.J y)

def Quiet : Prop :=
  ∀ p ∈ C.spot, legGap (face C.c) p = 0

variable [Request] [Design] [Moment] [Tempo] [Horizon]

def Gain : Prop :=
  ∀ p ∈ C.spot, 0 ≤ ESU.z p →
    ‖(phV p).vals.a‖ + ‖phV p‖ / P p.1 ≤ 1/2 * N ^ (-kap)

def Sheet (b : Bool) (p : ESU) (r : ℝ) : Prop :=
  ∃ a : Sense, Polar C.c C.R ∧ |su a p| ≤ C.R * C.Λ ^ (-0.10 : ℝ) ∧
    ∀ i : Fin 4,
      C.R * ‖dgGap b p i *ᵥ rootRay (bothMetric p) .pos (nun a p)‖ ≤
        r + C.Λ ^ (-0.05 : ℝ)

/-- The exterior estimates. -/
structure EdgeControl : Prop where
  gap : ∀ p ∈ C.spot, ∀ b, side b p → ‖legGap b p‖ ≤ C.Λ ^ (-0.10 : ℝ)
  grad : ∀ p ∈ C.spot, ∀ b, side b p → C.R * ‖dGap b p‖ ≤ C.Λ ^ (0.012 : ℝ)
  error : ∃ e : ℝ → ℝ, MemLp e 2 volume ∧
    lpNorm e 2 volume ≤ √(C.R) * C.Λ ^ (-0.01 : ℝ) ∧
    ∀ᵐ t : ℝ, ∀ p ∈ C.spot, p.1 = t → ∀ b, side b p →
      C.R * ‖dGap b p‖ ≤ e t ∨ C.Sheet b p (e t)

end Cabin
end Internal

variable [Request] [Design] [Scene] [Pace] [Stage]

structure Packed [Voyage] [Shot] [Span] (C : Hy Cabin) : Prop where
  gain : Ev C.Gain
  edge : Ev (¬C.Core) → Ev C.EdgeControl
  core : Ev C.Core → Ev (¬C.Quiet) → FL.Licensed C.Λ C.metric

class PacketAPI [Bench] : Prop where
  ready [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero]
    {C : Hy Cabin} : Valid C → Packed C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
