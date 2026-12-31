module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene.Scene
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryRamp

/-!
# Aj contract: tangent station gauge, past barriers, gate

The neutral tangent station admits

* a gauge for normalized rates and one-sided strict outflow (used in
  the ancient graph construction);
* a smooth strictly spacelike gate about the pin as in Aj1; a whole
  causal line staying below this gate plus a small buffer must actually
  stay below the null sheet;
* a uniform past-barrier or clamping property on the strict-pre side.
  We also use this *upstream*, to help prove the finite-past property
  for a station; thus our hypotheses there are just `Scene.Local`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene

set_option autoImplicit false

@[expose] public section

open Set World

structure Gate (s : Scene) (inner u : ℝ) (G : RadGraph) : Prop
    extends SmoothBranching.Gate.Auxiliary.GateFit s.P s.g s.Γ s.pinPt G u where
  below : ∀ t z, rad z = 1 → G.r (t, z) < stop
  excludes (t : ℝ) : 0 < G.gap (s.sinkPt t)
  escape : ∃ a > 0, ∀ p : ℝ → V 4, (Lor.ofSlice s.g).CausalOn p univ →
    (∀ t, p t 0 = t) → (∀ t, inner ≤ rad (sp (p t)) ∧ G.gap (p t) ≤ a) →
    ∀ t, s.Γ.gap (p t) ≤ 0

class AjAPI : Prop where
  gauge {s : Scene} {k : ℕ} : s.Local k →
    ∃ L D, Aj.Gauge (k + 5) s.P (speed s.g) s.Γ.r s.B s.a s.pin L D
  gate {s : Scene} {k : ℕ} {inner : ℝ} : s.Valid k inner →
    ∀ u > 0, ∃ G, s.Gate inner u G
  clamp {s : Scene} {k : ℕ} : s.Local k →
    ∀ ε > 0, ∃ δ > 0, ∀ x y, (Lor.ofSlice s.g).Causal univ x y →
      s.Γ.gap y ≤ -ε → s.Γ.gap x ≤ -δ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.Scene
