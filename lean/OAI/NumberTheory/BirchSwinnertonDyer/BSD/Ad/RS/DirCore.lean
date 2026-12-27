module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeCore
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Metric Dirichlet charge (core)

On any surface, for a locally Lipschitz map into a CAT(0) space,
take half the sum of squared speeds in directions 1, i and integrate
against area in each chart. We generalize to arbitrary metric spaces
(taking supremum over rotation of axes).
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]

/-- Speed, specified when the directional limit exists. -/
def speed (f : E → M) (x v : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun t ↦ dist (f (x + t • v)) (f x) / t)

/-- Metric differentiability at x. Used with locally Lipschitz maps, a.e. -/
def HasSpeed (f : E → M) (x : E) : Prop :=
  ∀ u v : E, Tendsto (fun p : ℝ × E × E ↦
    dist (f (x + p.1 • p.2.1)) (f (x + p.1 • p.2.2)) / p.1)
    ((𝓝[>] 0) ×ˢ (𝓝 u ×ˢ 𝓝 v)) (𝓝 (speed f x (u - v)))

def dirDensity (f : ℂ → M) (z : ℂ) : ℝ :=
  ⨆ v : {v : ℂ // ‖v‖ = 1}, (speed f z v ^ 2 + speed f z (Complex.I * v) ^ 2) / 2

def dirLaw (c : Charge M) : Prop :=
  ∀ f : ℂ → M, c.mass f =
    (volume.restrict {x | LipAt f x}).withDensity (fun z ↦ ENNReal.ofReal (dirDensity f z))

variable (M) in
/-- Dirichlet charge. `dir_law` proves existence and `dir_mass` gives the
density formula on measurable subsets of the locally Lipschitz locus. -/
def dir : Charge M := Classical.epsilon dirLaw

/-- Finite density at a point. -/
structure HasDensityAt (μ : Measure ℂ) (z : ℂ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  tendsto : Tendsto (fun r ↦ μ (closedBall z r) / volume (closedBall z r))
    (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal a))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
