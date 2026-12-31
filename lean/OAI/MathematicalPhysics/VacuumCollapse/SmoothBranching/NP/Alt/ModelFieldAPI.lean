module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Matching a divided Weyl field to a homogeneous model

API for obtaining high-order scaled curvature estimates by a weighted
Maxwell energy argument (part of the model-asymptotics upgrade of incoming
radiation realization).

Input agrees with the model, through good order, on the cone slots needed
for Maxwell flux (`Etched`). Also, in the interior, we start with rough
all-order control. Propagate an improved error estimate for comparison to
the model, with good exponent also avoiding the borderline for subsequent
metric estimates. No uniformity of constants across news samples is needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Ultra
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

namespace EM

structure Input (w cap : ℝ) (g : V 4 → Mat 4 4) (D : V 4 → T4 4) : Prop where
  wall : w ∈ Ioo 0 0.1
  pos : 0 < cap
  metric : ∀ y ∈ sector w cap, Coord.IsMetricAt ∞ g y
  maxwell : ∀ y ∈ sector w cap, MaxwellAt g D y
  ruled : ∀ y ∈ sector w cap, y 0 = -rad (sp y) →
    ∃ s : ℝ, g y *ᵥ y = s • (eta 4 *ᵥ y)
  flat : ∀ (d : Hy ℝ) (z : V 4) (x : Hy (V 4)), Ev (0 < d) → d ≺ 1 → z ∈ zone w →
    Near (𝓝 z) x → Ev (x ∈ zone w) →
    JetAt .base 1 (d ^ (0.62 : ℝ)) (fun y => g (d • y) - eta 4) x
  tame : ∀ (d : Hy ℝ) (z : V 4) (x : Hy (V 4)), Ev (0 < d) → d ≺ 1 →
    |z 0| < w * rad (sp z) → Near (𝓝 z) x →
    AllJetAt .base 1 (fun y => d ^ 4 • D (d • y)) x

def Gain (w : ℝ) (D L : V 4 → T4 4) : Prop :=
  ∀ (d : Hy ℝ) (z : V 4) (x : Hy (V 4)), Ev (0 < d) → d ≺ 1 →
    |z 0| < w * rad (sp z) → Near (𝓝 z) x →
    AllJetAt .base (d ^ (1.605 : ℝ)) (fun y => d ^ 4 • D (d • y) - d • L y) x

end EM

class FieldAPI : Prop where
  gain {w cap g D L o c} : Rose.Valid o → EM.Input w cap g D → Etched o c D →
    Leading o c L → EM.Gain w D L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
