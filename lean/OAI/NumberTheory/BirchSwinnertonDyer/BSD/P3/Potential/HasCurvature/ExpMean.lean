module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Density
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.ExpKernel


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Real Metric
open scoped Topology

namespace BSD.P3.Potential

/-- A finite approximate limit forces zero curvature atom and convergence
of exponential means. -/
theorem HasCurvature.exp_mean {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ}
    (hf : HasCurvature f μ s) {p : ℂ} (hp : p ∈ s) {L : ℝ}
    (ha : Tendsto f (ap p) (𝓝 L)) :
    μ.eval {p} = 0 ∧ ∀ q : ℝ, 0 < q →
      (∀ᶠ r in 𝓝[>] 0, IntegrableOn (fun z ↦ exp (q * |f z - L|) - 1) (ball p r)) ∧
      Tendsto (fun r ↦ (∫ z in ball p r, exp (q * |f z - L|) - 1) / (π * r ^ 2))
        (𝓝[>] 0) (𝓝 0) := by
  exact exp_mean_proof hf hp ha

end BSD.P3.Potential

end OAI.NumberTheory.BirchSwinnertonDyer
