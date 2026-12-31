module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Recovering the end model in a suitable gauge

In a wedge about a spatial plane we have AF decay of a metric and
much better curvature decay relative to a model. By an exterior Korn
estimate we recover the metric itself to high accuracy relative to
the model, up to a controlled coordinate change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

set_option autoImplicit false

@[expose] public section

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Ultra

namespace Gauge

/-- Rough AF decay of G and good curvature decay relative to the model H. -/
def Rough (G H : V 4 → Mat 4 4) : Prop :=
  ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ (d : Hy ℝ) (z : Hy (V 4)) (z₀ : V 4),
    Ev (0 < d) → d ≺ 1 → Near (𝓝 z₀) z → |z₀ 0| < s * rad (sp z₀) →
    Ev (Coord.IsMetricAt ∞ G (d⁻¹ • z)) ∧
    AllJetAt .base (d ^ (0.62 : ℝ)) (fun v => G (d⁻¹ • v) - eta 4) z ∧
    AllJetAt .base (d ^ (1.605 : ℝ))
      (fun v => d⁻¹ ^ 2 • Coord.riemann G (d⁻¹ • v) - d • linR H v) z

/-- Accurate model after a gauge adjustment. -/
def Accurate (G H : V 4 → Mat 4 4) (Y : V 4 → V 4) : Prop :=
  ∀ (d : Hy ℝ) (z : Hy (V 4)) (z₀ : V 4),
    Ev (0 < d) → d ≺ 1 → Near (𝓝 z₀) z → z₀ 0 = 0 → sp z₀ ≠ 0 →
    AllJetAt .base (d ^ (0.62 : ℝ)) (fun v => d • (Y (d⁻¹ • v) - d⁻¹ • v)) z ∧
    AllJetAt .base (d ^ (1.6 : ℝ)) (fun v => Coord.pullback Y G (d⁻¹ • v) - eta 4 - d • H v) z ∧
    Ev (ContDiffAt ℝ ∞ Y (d⁻¹ • z))

end Gauge

class GaugeAPI : Prop where
  adjust : ∀ {G H}, RestModel H → Gauge.Rough G H → ∃ Y, Gauge.Accurate G H Y

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
