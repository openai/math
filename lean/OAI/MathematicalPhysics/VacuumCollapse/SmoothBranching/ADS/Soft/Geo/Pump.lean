module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard

/-!
# Geometry of the pump phase

We use the yard circle **smooth extension** for the phase metric.
Reflecting it gives exactly `Yard.dome`. On the active interval with
margin, the phase is the canonical lift of `Yard.g` (equivalently
of the circle metric there); further out a taper allows a global
phase satisfying the algebraic requirements. Compare ADS xlocal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open Ultra WGeo
open scoped Real

/-- Extent of exact canonical lift, beyond the run and within Yard.span. -/
def margin [Request] [Design] [Moment] : ℝ := M ^ (-1.003 : ℝ)

/-- In addition we have StageOK, StageSmall, StageActive. -/
class Match [Request] [Design] [Scene] [Yard] [Stage] : Prop where
  metric : Ev (∀ p, (pump p).metric = framed Yard.circle p)
  both : Ev (∀ p, pull ESU.eta (bothSolder pump p) = Yard.dome p)
  canonical : Ev (∀ x : V 4, |x 0| ≤ margin →
    pump (ESU.stereo.symm x) = Skin.disk.rep Yard.g (ESU.stereo.symm x))
  polar : Ev (∀ x : V 4, x ∈ Skin.polar.dom → |x 0| ≤ margin →
    pump (ESU.exp x) = Skin.polar.rep (Yard.polar Yard.g) (ESU.exp x))
  fits : Ev (∀ x : V 4, |x 0| ≤ margin → 0 ≤ defZ x →
    Skin.disk.Fits Yard.g Yard.resid x)
  fits_polar : Ev (∀ x : V 4, x ∈ Skin.polar.dom → |x 0| ≤ margin →
    ∃ r, Skin.polar.Fits (Yard.polar Yard.g) r x)
  rate (w : List (Fin 4)) :
    ∃ c : ℝ, Ev (∀ p, ‖Ederivs w pump p‖ ≤ √M * d ^ (-c))
  rate_polar (j : ℕ) :
    ∃ c : ℝ, Ev (∀ x : V 4, rad (sp x) ≤ π / 2 →
      jnorm j (Yard.polar Yard.g - Canvas.emptyMetric) x ≤ √M * d ^ (-c))
  step (w : List (Fin 4)) :
    Ev (∀ p : ESU, |p.1| ≤ margin →
      ‖Ederivs w (fun q => pump (q.1 + 2 * π, q.2) - pump q) p‖ ≤ M ^ (1.24 : ℝ))
  wall : Ev (∀ p : ESU, |p.1| ≤ margin → ESU.z p = 0 → BackgroundWall pump p)
  error (w : List (Fin 4)) (j : ℕ) :
    Ev (∀ p ∈ ESU.half, |p.1| ≤ margin → ‖Ederivs w (residual pump) p‖ ≤ m ^ j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
