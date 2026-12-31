module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelGaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelInvert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase

/-!
# Spatial-end model: physical-space estimates

In the incoming radiation upgrade, we need decay on the physical
metric and a refined model remainder estimate for its curvature,
in a spacelike exterior wedge, in preparation for gauge adjustment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open Cartan Ultra

namespace Pipe

/-- Physical exterior to compact z. -/
def transition (r : Rig) (B : Mat 4 4) := r.YZ ∘ invert B

/-- Metric in these possibly boosted coordinates. -/
def metric (r : Rig) (B : Mat 4 4) (A : Conn) (I : V 4 → V 6) :=
  Coord.pullback (transition r B) (fun z => (I z 0)⁻¹ ^ 2 • Cartan.metric (A z))

end Pipe

class PipeAPI : Prop where
  /-- Estimates before gauge adjustment. -/
  rough {r : Rig} {k : Reference} {o : Rose} (lat : Latitude r k o) :
    ∀ᶠ B : Mat 4 4 in 𝓝 1, ∀ {b : Blueprint} {A I f c},
      b.B = B → Tint f c → Seal r k f A I → b.Valid o c →
      Gauge.Rough (Pipe.metric r b.B A I) b.H
  /-- The rougher, metric estimate holds also uniformly in
  perturbative families of solutions. Unboosted coordinates. -/
  uniform {r : Rig} {A : Hy Conn} {ε : Hy ℝ} {I : Hy (V 4 → V 6)}
      (h : Perturb r A ε I) {d : Hy ℝ} {z : Hy (V 4)} {z₀ : V 4} :
    Ev (0 < d) → d ≺ 1 → Near (𝓝 z₀) z → |z₀ 0| < r.wall * rad (sp z₀) →
    AllJetAt .base (d ^ (0.62 : ℝ)) (fun v => Pipe.metric r 1 A I (d⁻¹ • v) - eta 4) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
