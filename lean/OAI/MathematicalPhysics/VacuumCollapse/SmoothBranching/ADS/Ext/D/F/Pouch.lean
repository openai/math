module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# The pocket chart and Einstein-density covariance

When using the chamber profiles (e.g. ADS demit) it is convenient to solve
certain equations in pocket coordinates, though the equations themselves
may be posed in Cartesian coordinates on a larger domain. Here we record
how the relevant expressions transform. A factor of the pocket length scale
rescales the metric; so this also changes the cosmological constant.

This interface includes metric fields, linearized fields and arbitrary
symmetric contravariant densities. The equations we use are also required
in truncated polynomial algebras; see the WKB calculation for that variant.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Ultra Cal Filter
open scoped Matrix

namespace Pouch

variable [Zoom] (b : Ann K)

/-- Absolute Jacobian of the pocket chart (from pocket coords to Cartesian). -/
def volJac (u : K4) : KC := ↑(|(T.Glide.jac b.pocketChart u).det| : K)

/-- Derivative of the chart. -/
def matrix (u : K4) : KM := (T.Glide.jac b.pocketChart u).map (fun r : K => (r : KC))

/-- Convert the value of a covariant tensor at the chart image of u.
Includes dividing out pocket length squared. -/
def cov (u : K4) (m : KM) : KM :=
  ((b.pocketUnit : KC)^2)⁻¹ • ((matrix b u)ᵀ * m * matrix b u)

/-- Convert a contravariant density. -/
def den (u : K4) (m : KM) : KM :=
  volJac b u • ((matrix b u)⁻¹ * m * ((matrix b u)⁻¹)ᵀ)

def pull (g : MF) : MF := fun u => cov b u (g (b.pocketChart u))
def pullDen (f : MF) : MF := fun u => den b u (f (b.pocketChart u))

def cosm (Λ : KC) : KC := (b.pocketUnit : KC)^2 * Λ

/-- Identities at a point u of the pocket band. -/
structure Sound (u : K4) : Prop where
  det_ne : (matrix b u).det ≠ 0
  volJac_ne : volJac b u ≠ 0
  pull_cart :
    pull b (fun X => (b.gCart X).map fun r : K => (r : KC)) u =
      (b.gPocket u).map (fun r : K => (r : KC))
  pull_metric {g : MF} :
    EE.Spot.IsMetricAt g (b.pocketChart u) → EE.Spot.IsMetricAt (pull b g) u
  pull_det {g : MF} :
    (g (b.pocketChart u)).det.re < 0 → (pull b g u).det.re < 0
  pull_vol {g : MF} : (g (b.pocketChart u)).det.re < 0 →
    Raw.vol (pull b g) u =
      ((b.pocketUnit : KC)^4)⁻¹ * volJac b u * Raw.vol g (b.pocketChart u)
  pull_E (Λ : KC) {g : MF} :
    EE.Spot.IsMetricAt g (b.pocketChart u) → (g (b.pocketChart u)).det.re < 0 →
    Raw.E (cosm b Λ) (pull b g) u = pullDen b (Raw.E Λ g) u
  pull_L (Λ : KC) {g h : MF} :
    EE.Spot.IsMetricAt g (b.pocketChart u) → (g (b.pocketChart u)).det.re < 0 →
    niceM h (b.pocketChart u) →
    (∀ᶠ X in hood (b.pocketChart u), (h X).IsSymm) →
    Raw.L (cosm b Λ) (pull b g) (pull b h) u = pullDen b (Raw.L Λ g h) u
  pull_div {g f : MF} :
    EE.Spot.IsMetricAt g (b.pocketChart u) →
    niceM f (b.pocketChart u) →
    (∀ᶠ X in hood (b.pocketChart u), (f X).IsSymm) →
    Raw.div (pull b g) (pullDen b f) u =
      volJac b u • ((matrix b u)⁻¹ *ᵥ Raw.div g f (b.pocketChart u))

/-- Slightly pulled-in band for quantitative data. -/
def domain : Set K4 := {u | b.Near (b.atDepth (u 2))}

/-- Width and costs of conversion. -/
structure Rates (w : ℝ) : Prop where
  chart : ShiftRate (1e3 * w) (domain b) b.pocketChart
  unit : Pos (1e3 * w) b.pocketUnit
  matrix_rate : Rate (1e3 * w) (domain b) (matrix b)
  minv_rate : Rate (1e3 * w) (domain b) (fun u => (matrix b u)⁻¹)
  volJac_rate : Rate (1e3 * w) (domain b) (volJac b)
  vinv_rate : Rate (1e3 * w) (domain b) (fun u => (volJac b u)⁻¹)

end Pouch

class PouchTheory : Prop where
  sound [Zoom] {b : Ann K} {w : ℝ} {u : K4} :
    b.Regular w → u ∈ b.pocketBand → Pouch.Sound b u
  rates [Zoom] {b : Ann K} {w : ℝ} :
    b.Regular w → Pouch.Rates b w

namespace Pouch
export PouchTheory (sound rates)
end Pouch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
