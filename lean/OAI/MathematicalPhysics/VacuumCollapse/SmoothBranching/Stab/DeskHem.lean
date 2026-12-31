module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound

/-!
# Passing clearances

Helpers for the laser step Xm. The frame location bound is open.
So is hem clearance, given the weak header comparison and uniform
bridge convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

public section

open Ultra Cal Geometry Bichar

class HemAPI [SiteCore] [SiteData] [Stage] : Prop where
  tips {e : Env} {laser : Bool} {s : Show e.θ} {t : Hy (Show e.θ)}
      (hs : Story e laser s)
      (hf : ∀ b : Hy ℝ, ‖(t.slots b).1 - (s.slots b).1‖ ≺₀ 1) :
    Ev t.Tip
  laser {e : Env} {s : Show e.θ} {t : Hy (Show e.θ)} {c ci ce : Hy Corr}
      (hs : Bare e false s)
      (hl : HeaderLimit e.farm (cap true) t.site.shell c ci ce s.site.shell)
      (hd : Ev (t.setup = s.setup ∧ t.east = s.east ∧ t.cut = s.cut))
      (hf : ∀ b : Hy ℝ, ‖(t.slots b).1 - (s.slots b).1‖ ≺₀ 1)
      (hb : ∀ n ∈ e.circuit.nodes, ∀ b : Hy ℝ,
        ‖(pRay t.site.i 0 (t.site.program.bridge n) b).1 -
            (pRay s.site.i 0 (s.site.program.bridge n) b).1‖ ≺₀ 1)
      (he : e.crease = false → EdgeTracking t.site.e ce s.site.e s.site.P World.rim World.stop) :
    Ev (Hem e true t)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
