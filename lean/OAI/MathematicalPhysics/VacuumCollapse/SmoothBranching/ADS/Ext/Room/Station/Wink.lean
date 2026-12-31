module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station.Session

/-!
# At the end of the run: limiting stationary source

This is after solving with the *main* log. As well as pointwise convergence
to the associated response through the belt of interest, we include
guarantees useful in particular for the lower (horizon) extension.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc
open Stage Silo Ell Filter Topology

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Request] [Design] [Forecast] [Block] [Backdrop] [Vista] [Respond]

/-- Response from a limiting source `S`. -/
def finalMetric [UIdx] (S : Cloth ℝ) : Cloth ℝ :=
  dawnGround.cr (-3 * m ^ 2) S

variable [Script] [Play] [MainEnv] [MainLog] [DawnStock] [Aperture]

def logBase (i : ℤ) : Hy (Cloth ℝ) :=
  (Play.main i).baseMist (MainLog.data.state i)

def logTwin (i : ℤ) : Hy (Cloth ℝ) :=
  (Play.main i).twinMist (MainLog.data.state i)

structure AfterRun [UIdx] (S : Cloth ℝ) : Prop where
  safe : Safe h holeSpin (-3 * m ^ 2) S Backdrop.H
  div : EE.Spot.divDen (finalMetric S) S = 0
  source_inner : ∀ x, Ax.srad x ≤ 2.88 → S x = 0
  gauge_inner : ∀ x, Ax.srad x ≤ 2.8 → Backdrop.H x = 0
  base : ∀ x ∈ rawShell 0.36,
    Tendsto (fun i : ℕ => logBase i x) atTop (𝓝 (finalMetric S x))
  twin : ∀ x ∈ rawShell 0.36,
    Tendsto (fun i : ℕ => logTwin i x) atTop (𝓝 (finalMetric S x))
  drift : ∀ j : ℕ, j ≤ s 220 → ∀ x ∈ rawShell 0.36,
    ‖iteratedFDeriv ℝ j (finalMetric S) x - iteratedFDeriv ℝ j dawnVenue x‖ ≤ d ^ s 799

class Wink where
  S : Hy (Cloth ℝ)
  afterRun : Ev (AfterRun S)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Station
