module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Centering by a framed exponential map

A tool for the exit comparisons (ADS SB ADc2)
and returning fronts. We use the exponential of an appropriate **compact**
metric representative, based at a fixed event (called zero here), in a frame
chosen smoothly from the metric at the event. The resulting coordinates have an
exact Gauss identity. In particular this sends all radial Minkowski
null segments to null geodesics. This lets us align a whole front at once,
without introducing position errors on glancing rays by small metric errors.

`normal g` is map *from* the new coordinates *to* the original coordinates.
`NormalAPI` (contract) gives properties for metrics which are regular and
close to the reference `Canvas.emptyMetric` on a fixed box:

* exact geometric and symmetry properties;
* smallness of `normal g - id` on smaller boxes, and pairwise comparison.
  Two such inputs differing at rate A in all jets give coordinates
  differing at the **same rate** in all jets (for any loss budget b).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map

set_option autoImplicit false

public section
noncomputable section

open Canvas Ultra Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

/-- Fixed closed box (AdS units). -/
@[expose] def box (R : ℝ) : Set (V 4) :=
  {p | rad (sp p) ≤ R ∧ |p 0| ≤ R}

/-! ## Choice of frame and normal map -/

local notation "J" => -eta 4 -- spatial reflection

/-- Specification for a smooth choice of orthonormal frame near the standard
Minkowski matrix. The choice respects spatial reflection. -/
structure FrameSpec (B : Mat 4 4 → Mat 4 4) : Prop where
  center : B (eta 4) = 1
  smooth : ∀ᶠ g in 𝓝 (eta 4), ContDiffAt ℝ ∞ B g
  ortho : ∀ᶠ g in 𝓝 (eta 4), g.IsSymm → pull g (B g) = eta 4
  parity : ∀ᶠ g in 𝓝 (eta 4), B (pull g J) = J * B g * J

/-- The choice of frame (properties in contract `NormalAPI`). -/
def frame : Mat 4 4 → Mat 4 4 :=
  Classical.epsilon FrameSpec

theorem frame_spec (h : ∃ B, FrameSpec B) : FrameSpec frame :=
  Classical.epsilon_spec h

/-- Coordinate spray (with time parameter). -/
@[expose] def spray (g : V 4 → Mat 4 4) (z : ℝ × V 4 × V 4) : V 4 × V 4 :=
  (z.2.2, -Coord.christApply g z.2.1 z.2.2 z.2.2)

/-- Framed exponential map at the origin for metric `g`.
We don't use its values outside a suitable regular region. -/
def normal (g : V 4 → Mat 4 4) (p : V 4) : V 4 :=
  ((odeC (spray g)).flow 0 (0, frame (g 0) *ᵥ p) 1).1

theorem normal_apply (g : V 4 → Mat 4 4) (p : V 4) :
    normal g p = ((odeC (spray g)).flow 0 (0, frame (g 0) *ᵥ p) 1).1 := by
  unfold normal
  exact Eq.refl _

/-! ## Contract -/

/-- Metric data close to empty through all jets on a fixed box. -/
structure NormalInput (R : ℝ) (b : Budget) (A : Hy ℝ)
    (g : Hy (V 4 → Mat 4 4)) : Prop where
  pos : 0 < R
  le_one : R ≤ 1
  reg : Ev (∀ p ∈ box R, ContDiffAt ℝ ∞ g p ∧ (g p).IsSymm)
  tiny : A ≺[b] 1
  small (p : Hy (V 4)) : Ev (p ∈ box R) → AllJetAt b A (g - emptyMetric) p

/-- Exact properties on a smaller box. -/
structure NormalSpec (R r : ℝ) (g : V 4 → Mat 4 4) : Prop where
  smooth : ∀ p ∈ box r, ContDiffAt ℝ ∞ (normal g) p
  maps : MapsTo (normal g) (box r) (interior (box R))
  center : normal g 0 = 0
  jac_center : jacmat (normal g) 0 = frame (g 0)
  ortho : Coord.pullback (normal g) g 0 = eta 4
  gauss : ∀ p ∈ box r, Coord.pullback (normal g) g p *ᵥ p = eta 4 *ᵥ p
  parity (hg : ∀ p ∈ box R, pull (g (J *ᵥ p)) J = g p) :
    ∀ p ∈ box r, normal g (J *ᵥ p) = J *ᵥ normal g p
  congr {g' : V 4 → Mat 4 4} (he : EqOn g' g (box R)) :
    EqOn (normal g') (normal g) (box r)

class NormalAPI : Prop where
  frame_ok : FrameSpec frame
  exact_spec {R r : ℝ} {b : Budget} {A : Hy ℝ} {g : Hy (V 4 → Mat 4 4)}
    (hg : NormalInput R b A g) (hr : r < R) :
    Ev (NormalSpec R r g)
  small {R r : ℝ} {b : Budget} {A : Hy ℝ} {g : Hy (V 4 → Mat 4 4)}
    (hg : NormalInput R b A g) (hr : r < R)
    {p : Hy (V 4)} (hp : Ev (p ∈ box r)) :
    AllJetAt b A (normal g - id) p
  diff {R r : ℝ} {b b₁ b₂ : Budget} {A A₁ A₂ : Hy ℝ}
    {g₁ g₂ : Hy (V 4 → Mat 4 4)}
    (hg₁ : NormalInput R b₁ A₁ g₁) (hg₂ : NormalInput R b₂ A₂ g₂) (hr : r < R)
    (hd : ∀ p : Hy (V 4), Ev (p ∈ box R) → AllJetAt b A (g₁ - g₂) p)
    {p : Hy (V 4)} (hp : Ev (p ∈ box r)) :
    AllJetAt b A (normal g₁ - normal g₂) p

  -- General consequences of the Gauss identity
  gauss_center {g : V 4 → Mat 4 4} (hd : DifferentiableAt ℝ g 0)
    (hs : ∀ᶠ p in 𝓝 0, (g p).IsSymm)
    (he : ∀ᶠ p in 𝓝 0, g p *ᵥ p = eta 4 *ᵥ p) :
    g 0 = eta 4 ∧ fderiv ℝ g 0 = 0
  gauss_radial {g : V 4 → Mat 4 4} {p : V 4} (hd : DifferentiableAt ℝ g p)
    (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (he : ∀ᶠ q in 𝓝 p, g q *ᵥ q = eta 4 *ᵥ q) :
    Coord.christApply g p p p = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map
