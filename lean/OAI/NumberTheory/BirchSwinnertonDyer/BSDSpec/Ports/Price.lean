module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Board
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The determinant potential: ingredients

Capacity determinant of a single operator via cost averages,
and scalar conventions. See Potential for the prescription.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSDSpec.Ports

open MeasureTheory

/-! ### Conventions for functions on the plane -/

/-- Planar density limit at `z`. -/
def Near (z : ℂ) (f : ℂ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun r => volume (Metric.ball z r ∩ {w | ε < |f w - c|}) / volume (Metric.ball z r))
    (𝓝[>] 0) (𝓝 0)

/-- Local integrability with polynomial growth of absolute disk
integrals and decay in mean on certain disks along the positive real
axis. -/
structure Normalized (f : ℂ → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrable f
  growth : ∃ n : ℕ, (fun R => ∫ z in Metric.closedBall 0 R, |f z|) =O[atTop] fun R => R ^ n
  decay : ∃ θ : ℝ, 0 < θ ∧
    (fun R : ℝ => ∫ z in Metric.closedBall (R:ℂ) (θ * R), |f z|) =o[atTop] fun R => R ^ 2

open scoped Real in
def circle (z : ℂ) (r : ℝ) : Measure ℂ :=
  (ENNReal.ofReal (2*π))⁻¹ •
    (volume.restrict (Set.Ioc 0 (2*π))).map (circleMap z r)

/-- Subharmonic, allowing the function identically `⊥`. -/
structure Subharmonic (f : ℂ → EReal) : Prop where
  ne_top (z) : f z ≠ ⊤
  usc : UpperSemicontinuous f
  le_mean (z) (hz : f z ≠ ⊥) (r) (hr : 0 < r) :
    (∀ᵐ w ∂(circle z r), f w ≠ ⊥) ∧
    Integrable (fun w => (f w).toReal) (circle z r) ∧
    (f z).toReal ≤ ∫ w, (f w).toReal ∂(circle z r)

/-- Off a polar set. -/
def Copolar (p : ℂ → Prop) : Prop :=
  ∃ u, Subharmonic u ∧ (∀ᵐ z ∂volume, u z ≠ ⊥) ∧ ∀ z, u z ≠ ⊥ → p z

/-! ### Capacity determinant -/

variable {𝕜 : Type} [RCLike 𝕜]
variable {S : Plaza} {L : Alphabet S}

namespace Board

variable (B : Board L 𝕜) {X : B.C}

/-- Polynomial growth of operator cost in negative log radius. -/
def Nuclear (f : X ⟶ X) : Prop :=
  ∃ n : ℕ, ∀ t : ℝ, 0 ≤ t → B.cost f (-t) ≤ ENNReal.ofReal ((2+t)^n)

/-- Cost average, log radius `-log v` with `v` from `R` to `2R`. -/
def costAvg (f : X ⟶ X) (R : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..2, (B.cost f (-Real.log (R * x))).toReal

/-- Radius-average expression for log determinant. -/
def shift (f : X ⟶ X) [IsIso f] (R : ℝ) : ℝ :=
  B.costAvg (f - 𝟙 _) R - B.costAvg (inv f - 𝟙 _) R


open Classical in
/-- Log determinant, for nuclear perturbations of identity.

Technically this is made a total function of `f`; validity of the
limit prescription asserted separately. -/
def logDet (f : X ⟶ X) : EReal :=
  if _ : IsIso f then ↑(limUnder atTop (B.shift f)) else ⊥

/-- Validity of the log determinant prescription. Nuclearity
implies finite costs throughout `costAvg` (cost is antitone), and
hence also integrability there when `R > 0`. We include the
finiteness explicitly. -/
structure Priceable (f : X ⟶ X) : Prop where
  perturbation : B.Nuclear (f - 𝟙 _)
  finite (t) : B.cost (f - 𝟙 _) t < ∞
  finite_inv [IsIso f] (t) : B.cost (inv f - 𝟙 _) t < ∞
  limit [IsIso f] : Tendsto (B.shift f) atTop (𝓝 (B.logDet f).toReal)

end Board

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
