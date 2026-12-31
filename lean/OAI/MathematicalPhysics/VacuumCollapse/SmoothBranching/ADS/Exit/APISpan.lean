module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIPier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBridge

/-!
# From panel estimates to long-range bounds and signal

The metric estimates read in panel coordinates, with special
treatment of the shear term, will suffice to extract the gauge and
radiation properties needed for continuing from exit (ADd–e; ADS
exit). This contract expresses such a conversion pointwise at a
lane point, so can be used with pieces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Filter Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable [Request] [Design]

/-- At a lane point: metric and harmonic gauge bounds; radiation
agreement through cheap times; and (in the firm regime)
smooth convergence in the radiation. -/
structure Spans [Scene] (m : Model) (k j : ℕ∞ω) (ρ : ℝ) (z : Depth)
    (f : Hy Rig) (g : Hy Rep) (p : Hy (V 4)) (b : Band) : Prop where
  bounds : ExitBounds j b z.R g p
  signal (hu : slip p ≲[z.cheap] 1) :
    ‖screenSignal g p - (2 : ℝ) • (f.cal m.sl).P f (m.sl.view p)‖ ≺[z.cheap] 1
  clear (strong : Firm m k ρ f) (hu : slip p ≲ 1)
      (news : V 4 → Mat 3 3)
      (same : Ev (∀ᶠ q in 𝓝 p, news (tx (slip q) (angle q)) =
        (2 : ℝ) • m.line.P m.f (m.sl.view q))) :
    ClearSignal j b g news p

class SpanAPI [Scene] : Prop where
  point {m : Model} {k j : ℕ∞ω} {ρ : ℝ} {z : Depth} {f : Hy Rig} {g : Hy Rep}
    {δ} {p : Hy (V 4)} :
    Blend m k ρ z f → m.Pad k ρ δ → j + 100 ≤ k → 32 ≤ j →
      Ev (z.h = h) →
      Ev (p ∈ m.Lane (padding δ) z.R) →
      Ev (∀ᶠ q in 𝓝 p, (g q).IsSymm) →
      Panel.Score m.sl j z f g p →
      ∀ b : Band, Spans m k j ρ z f g p b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
