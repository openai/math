module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.HaCure

/-!
# Pose for rendering

Going from a high regularity geometric site to a station outline with
reduced equations and stability gear, including smooth-enough constraint
solvability. We can work with feedback in both chambers at the original
period. Cf. Xm, Af1, Ha2–5.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

public section

open Cal

class PoseAPI [SiteCore] [SiteData] [Cusp.Engine] : Prop where
  pose {e : Env} {s : Site} :
    Legit e → SiteGood e false s → Cyl.IsCd (97 * e.θ.S / 100 : ℕ) s.g →
    ∃ t : Show e.θ, t.site = s ∧ Outline e false t ∧
      Ha.Cured t.cap t.u t.v t.P (e.θ.S * 85 / 100) (e.θ.S * 82 / 100)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
