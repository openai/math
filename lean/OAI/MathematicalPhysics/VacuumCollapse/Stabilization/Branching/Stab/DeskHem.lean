module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Passing clearances

Helpers for the laser step Xm. The frame location bound is open.
So is hem clearance, given the weak header comparison and uniform
bridge convergence.
-/

set_option autoImplicit false

public section

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra Cal SmoothBranching.Geometry SmoothBranching.Bichar

class HemAPI [SiteCore] [SiteData] [Stage] : Prop where
  tips {e : Env} {laser : Bool} {s : Show e.θ} {t : Hy (Show e.θ)}
      (hs : Story e laser s)
      (hf : ∀ b : Hy ℝ, ‖(t.slots b).1 - (s.slots b).1‖ ≺₀ 1) :
    Ev t.Tip
  laser {e : Env} {s : Show e.θ} {t : Hy (Show e.θ)} {r : ℝ} {c ci : Hy Corr}
      (hs : Bare e false s)
      (hl : HeaderLimit e.farm r t.site.shell c ci s.site.shell)
      (hd : Ev (t.setup = s.setup ∧ t.east = s.east ∧ t.cut = s.cut))
      (hf : ∀ b : Hy ℝ, ‖(t.slots b).1 - (s.slots b).1‖ ≺₀ 1)
      (hb : ∀ n ∈ e.circuit.nodes, ∀ b : Hy ℝ,
        ‖(pRay t.site.i 0 (t.site.program.bridge n) b).1 -
            (pRay s.site.i 0 (s.site.program.bridge n) b).1‖ ≺₀ 1) :
    Ev (Hem e true t)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
