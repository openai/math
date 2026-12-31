module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CorePrep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMSpacesDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build

/-!
# Capped weak-placement focusing packet

This is the probe for the focus reading (Ap).
The amplitude factor for inserting it, ramp times r^1.468, is not included here.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Cyl Bench SmoothBranching.Rig.Zoom SmoothBranching.Ultra

/-- Estimates through standard orders at one lot point. -/
structure Focused [Zoom] [Depth] [Bench] (d : Hy Kit) (u : Hy Fabric) : Prop where
  echo : Ev (Echo period u)
  zero : Ev (u 0 = 0)
  cost (n : ℕ) : u ≲g[poly, Spaces.X (met d.g) (Spaces.tw r n)] r ^ (0.997 : ℝ)
  tiny (j : ℕ) {x : Hy (V 4)} : Ev (x ∈ Render.region protect) →
    Optic.RawJet poly (r ^ j) 1 (Render.gravLin d.g u) x
  read (z : Hy (V 4)) : ‖z‖ ≲[mac] 1 →
    AllJetAt poly (r ^ (0.00005 : ℝ))
      (Optic.inFrame r d.red u - (d.flash1.wave + d.flash2.wave)) z

class FocusAPI : Prop where
  focus [Zoom] [Depth] [Bench] [Early] [Slow] [Deep] [Brief] {a : Hy Lot} :
    weak = true → Ev (cap < 1) → Sweep a →
      ∃ u : Hy (Param → Fabric), (∀ n : ℕ, Ev (Tracks n a.K u)) ∧
        ∀ t : Hy Param, Ev (t ∈ a.K) → Focused (a.d t) (u t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Build
