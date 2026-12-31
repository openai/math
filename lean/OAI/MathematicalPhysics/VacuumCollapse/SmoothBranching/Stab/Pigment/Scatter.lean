module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.RigMCoreZoom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.CoreFlight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Scatter

open Stabilization

/-!
# Cross-clearance to run the WKB test

The list of packets is indexed first by leg in `Fin 4`, second by quartet.
When testing rectangular interactions we never use two copies of the
same leg. Thus self-clearance isn't required; the clearance predicate here
only concerns different legs.

Center paths X are parametrized by physical time. q gives the quartet
meeting times. The requirement says a near meeting of centers up to echoes
can only occur near the designed meeting. The nearness trigger `r ^ 0.2` is
in units of current physical scale; it is taken rather coarse so it covers
WKB tubes with room. Then the linear estimate in terms of absolute distance
should hold just by angular separation at the designed event.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Stabilization.Branching

open Set Ultra SmoothBranching.Rig Stabilization.Branching.Rig Rig.Zoom

def Clear [Zoom] [Depth] {ι : Type} (p : Hy ℕ)
    (X : Fin 4 → ι → Hy (ℝ → V 4)) (q : ι → Hy ℝ) : Prop :=
  ∀ (i j : Fin 4), i ≠ j →
    ∀ (a b : ι) (n : Hy ℤ) (t u : Hy ℝ),
    Ev (|t| ≤ Real.exp (10*T) ∧ |u| ≤ Real.exp (10*T)) →
    let d : Hy ℝ := dist (X i a t) (Cyl.dy (n * p) (X j b u))
    (d ≲[subp] r ^ (0.2:ℝ) * rad (X i a t)) →
    a = b ∧ Ev (n = 0) ∧ (t - q a ≲[subp] d) ∧ (u - q b ≲[subp] d)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Scatter
