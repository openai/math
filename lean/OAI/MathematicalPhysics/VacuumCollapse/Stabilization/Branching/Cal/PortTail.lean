module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# The early tail of a beam

In the deep past such a ray approaches the red ray, and its displacement
is dominantly angular (along the sheet to leading order).
-/

set_option autoImplicit false
public section

open SmoothBranching

open SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Ultra Filter
open scoped Topology

class PortTailAPI [SiteCore] : Prop where
  beam_tail {φ : Farm} {r : ℝ} {s : Hy Shell} {s₀ : Shell} {c ci : Hy Corr}
    (h : HeaderLimit φ r s c ci s₀)
    {z₀ : V 4} {p₀ : V 3} (hz₀ : Beam φ s₀ z₀ p₀)
    {z : Hy (V 4)} {p : Hy (V 3)} (hz : Near (𝓝 z₀) z) (hp : Near (𝓝 p₀) p)
    (hb : Ev (Sight φ s z p))
    {y : Hy (V 4)} (hy : Ev (ReachI s z p y)) (ht : Near atBot (y 0)) :
    Near (𝓝 0) (sp y - (s.red (y 0)).1) ∧
      Near (𝓝 0) (angle (sp y) - s.src (y 0)) ∧
      ∀ ε : ℝ, 0 < ε → Ev (|s.sheet.gap y| < ε * ‖sp y - (s.red (y 0)).1‖ ∧
        |s.sheet.gap y| < ε * ‖angle (sp y) - s.src (y 0)‖)

namespace HeaderLimit

export PortTailAPI (beam_tail)
end HeaderLimit

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
