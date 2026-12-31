module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.HaCure
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Pose for rendering

Going from a high regularity geometric site to a station outline with
reduced equations and stability gear, including smooth-enough constraint
solvability. We can work with feedback in both chambers at the original
period. Cf. Xm, Af1, Ha2–5.
-/

set_option autoImplicit false

public section

open SmoothBranching SmoothBranching.Stab

open Cal

class PoseAPI [SiteCore] [SiteData] [Cusp.Engine] : Prop where
  pose {e : Env} {s : Site} :
    Legit e → SiteGood e false s → Cyl.IsCd (92 * e.θ.S / 100 : ℕ) s.g →
    ∃ t : Show e.θ, t.site = s ∧ Outline e false t ∧
      Ha.Cured t.cap t.u t.v t.P (e.θ.S * 85 / 100) (e.θ.S * 82 / 100)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
