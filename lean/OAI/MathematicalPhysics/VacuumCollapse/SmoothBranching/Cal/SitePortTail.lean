module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBeams

/-!
# The early tail of a beam

In the deep past such a ray approaches the red ray, and its displacement
is dominantly angular (along the sheet to leading order).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
public section

open Geometry Bichar Ultra Filter
open scoped Topology

class PortTailAPI [SiteCore] : Prop where
  beam_tail {φ : Farm} {r : ℝ} {s : Hy Shell} {s₀ : Shell} {c ci ce : Hy Corr}
    (h : HeaderLimit φ r s c ci ce s₀)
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

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
