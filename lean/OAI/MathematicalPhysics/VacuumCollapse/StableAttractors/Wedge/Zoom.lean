module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow

/-!
# Zoom labels

Definitions for [V] F1.4–5. Launch from an arbitrary time slice at full
(not normalized) momentum. On its basin, past label will behave
homogeneously under positive momentum rescaling (degree 0 in the
position output, 1 in the momentum output); see ZoomAPI.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl Filter Topology Set
open Ray (Phase)

/-- Alignment data. Dilation center is `focus` in aligned, 0 in comoving. -/
structure Zoom where
  g : GField
  /-- Aligned → Eulerian. -/
  chart : X 4 → X 4
  /-- Eulerian → aligned. -/
  unchart : X 4 → X 4
  b : Rates

/-- Action of spatial dilation on phase. -/
def dilPhase (b : Rates) (d : ℝ) (p : Phase 3) : Phase 3 :=
  (dil b d p.1, dil b d⁻¹ p.2)

/-- Comoving → aligned on phase. -/
def comPhase (o : X 3) (b : Rates) (τc t : ℝ) (p : Phase 3) : Phase 3 :=
  (o, 0) + dilPhase b (depth b τc t) p

/-- Aligned → comoving on phase. -/
def uncomPhase (o : X 3) (b : Rates) (τc t : ℝ) (p : Phase 3) : Phase 3 :=
  dilPhase b (depth b τc t)⁻¹ (p - (o, 0))

/-- Cotangent phase lift of slice transition. -/
def sliceLift (φ : X 4 → X 4) (t : ℝ) (p : Phase 3) : Phase 3 :=
  let f (x : X 3) := X.tail (φ (X.cons t x))
  (f p.1, (jac f p.1).inv.tp.mv p.2)

namespace Zoom
variable (Z : Zoom)

/-- Metric in aligned chart. -/
def metric : GField := pullMetric Z.chart Z.g

/-- Metric in comoving chart. -/
def moving (τc : ℝ) : GField := pullMetric (com focus Z.b τc) Z.metric

/-- Aligned-only data. -/
def align : Zoom := ⟨Z.metric, id, id, Z.b⟩

/-- Comoving → Eulerian on phase. -/
def emit (τc t : ℝ) (q : Phase 3) : Phase 3 :=
  sliceLift Z.chart t (comPhase focus Z.b τc t q)

/-- Eulerian → comoving on phase. -/
def read (τc t : ℝ) (p : Phase 3) : Phase 3 :=
  uncomPhase focus Z.b τc t (sliceLift Z.unchart t p)

/-- Launch from Eulerian phase `p` at time `t`, read at time `u` in comoving.
Reference time for all dilations: `τc`. -/
def sample (τc t : ℝ) (p : Phase 3) (u : ℝ) : Phase 3 :=
  Z.read τc u (Ray.flow Z.g 0 t u p)

/-- Label, read in the past limit. -/
def label (τc t : ℝ) (p : Phase 3) : Phase 3 :=
  Classical.epsilon fun q => Tendsto (Z.sample τc t p) atBot (𝓝 q)

/-- Basin for label: past evolution, convergence, incoming axial momentum. -/
structure Basin (t : ℝ) (p : Phase 3) : Prop where
  flows : ∀ u ≤ t, Ray.Flows Z.g 0 t u p
  limit : Tendsto (Z.sample 0 t p) atBot (𝓝 (Z.label 0 t p))
  neg : (Z.label 0 t p).2 0 < 0

end Zoom

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
