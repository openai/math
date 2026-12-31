module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.Map

/-!
# Geometry of the torus chart

Low-level rules on the thin tube in the block zoom.

Coordinate changes need only be holomorphic on the discs of positive-valuation
increments: trigonometric compositions need not be holomorphic on the whole
domain since that would test large increments in longitude. Reversal includes
latitude reversal. Deck transformations use arbitrary zoom-field parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc hiding thin
open AxK Ell.Mer
open scoped Matrix

variable [Request] [Design] [Block]

/-- The change in fiber coordinates. -/
def step (t z : K) : KV 4 := stack2 (frame⁻¹ *ᵥ vec2 t z) 0

class Geometry : Prop where
  polarDomain_subset : polarDomain ⊆ polarDom
  domain_open {p} (hp : p ∈ domain) : disc 0 p ⊆ domain
  thin_open {x} (hx : x ∈ thin) : disc 0 x ⊆ thin
  tube_open {y} (hy : y ∈ tube) : disc 0 y ⊆ tube
  project_maps : Set.MapsTo project tube thin

  chart_maps : Set.MapsTo chart domain tube
  chart_surj : Set.SurjOn chart domain tube
  chart_lifts : LiftsOn chart domain
  chart_hol {p} (hp : p ∈ domain) : Hol chart (disc 0 p)
  chart_disc {a : ℝ} (ha : 0 ≤ a) {p} (hp : p ∈ domain) :
    Set.BijOn chart (disc a p) (disc a (chart p))
  chart_hasDifZ {p} (hp : p ∈ domain) (v) :
    HasDifZ chart p v (chartJac p *ᵥ v)

  chartJac_limited {p} (hp : p ∈ domain) : Limited (chartJac p)
  chartJac_lifts : LiftsOn chartJac domain
  chartJac_hol {p} (hp : p ∈ domain) : Hol chartJac (disc 0 p)
  chartJac_det_exact {p} (hp : p ∈ domain) : ExactPrice 0 (chartJac p).det
  metric_chart {p} (hp : p ∈ domain) :
    (chartJac p)ᵀ * KerrK.bl spin (chart p) * chartJac p = metric p

  chart_eq {p p'} (hp : p ∈ domain) (hp' : p' ∈ domain) :
    chart p' = chart p ↔ ∃ k : K, IntK k ∧ p' = p + step 0 (2 * K.pi * k)
  chart_step (p t z) : chart (p + step t z) = rot z (shiftT t (chart p))
  chartJac_step (p t z) : chartJac (p + step t z) = rotM z * chartJac p
  chart_flip (p) : chart (flipMat *ᵥ p) = rev (chart p)
  chartJac_flip (p) : chartJac (flipMat *ᵥ p) = revM * chartJac p * flipMat

  project_chart {p} (hp : p ∈ domain) : project (chart p) = bot2 p
  jacAt_chart {p} (hp : p ∈ domain) : jacAt (chart p) = chartJac p

  project_lifts : LiftsOn project tube
  project_hol {y} (hy : y ∈ tube) : Hol project (disc 0 y)
  jacAt_lifts : LiftsOn jacAt tube
  jacAt_hol {y} (hy : y ∈ tube) : Hol jacAt (disc 0 y)

  tube_rot (z) : Set.MapsTo (rot z) tube tube
  tube_shiftT (t) : Set.MapsTo (shiftT t) tube tube
  tube_rev : Set.MapsTo rev tube tube
  project_rot {y} (hy : y ∈ tube) (z) : project (rot z y) = project y
  project_shiftT {y} (hy : y ∈ tube) (t) : project (shiftT t y) = project y
  project_rev {y} (hy : y ∈ tube) : project (rev y) = swap (project y)
  jacAt_rot {y} (hy : y ∈ tube) (z) : jacAt (rot z y) = rotM z * jacAt y
  jacAt_shiftT {y} (hy : y ∈ tube) (t) : jacAt (shiftT t y) = jacAt y
  jacAt_rev {y} (hy : y ∈ tube) : jacAt (rev y) = revM * jacAt y * flipMat

  scaleR_hol : Hol scaleR {x | Shadows x 0}
  scaleR_lifts : LiftsOn scaleR {x | Shadows x 0}
  merJac_hol : Hol merJac thin
  merJac_lifts : LiftsOn merJac thin
  merJac_det_exact {x} (hx : x ∈ thin) : ExactPrice 0 (merJac x).det
  mer_disc {a : ℝ} (ha : 0 ≤ a) {x} (hx : x ∈ thin) :
    Set.BijOn mer (disc a x) (disc a (mer x))

  fiber_hol : Hol fiber thin
  fiber_lifts : LiftsOn fiber thin
  factor_hol : Hol factor thin
  factor_lifts : LiftsOn factor thin

  fiber_tilt {x : KV 2} (hx : Price DVal x) (i) :
    Price (2*DVal) (fiber x i i - 2*sZ*K.real (tilt i)*x 0)
  fiber_pair {x : KV 2} (hx : Price DVal x) :
    Price (2*hVal) (fiber x 0 1 - (1 + K.real (2*√3/9)*x 0))
  factor_affine {x : KV 2} (hx : Price DVal x) :
    Price (2*hVal) (factor x - (1 + K.real (2*√3/9)*x 0))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas
