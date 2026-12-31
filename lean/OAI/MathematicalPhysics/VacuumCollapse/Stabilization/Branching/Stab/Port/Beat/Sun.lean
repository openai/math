module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Day
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat

/-!
# Recovery off tents (Hj2–4)

A dark field continuing under probe deformations is, off tents,
pure gauge up to trace. This is in distributions; regularity,
rigidity of the trace, etc., come later.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port SmoothBranching.Stab.Port.Beat

open Filter Set Topology
open SmoothBranching.Ultra SmoothBranching.Generic SmoothBranching.Distr Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {e : Cal.Env} {n : ℕ}

/-- Off tents, with an extra assertion on optical tails in the receive case. -/
structure Sunlight (b : Scope e n) (side : Side) (a : Shade)
    (X : Sq (V 4 → V 4)) (f : Sq (V 4 → ℝ)) : Prop where
  trace {x} : x ∈ b.area side → x ∉ e.safety.tent →
    Weak X x ∧ Weak f x ∧ a.w =ᵈ[x] (fun z => Beat.gauge b.g X z + f z • ten (b.g z))
  exterior : side = .send → ∀ x ∈ b.heart, x ∉ e.safety.tent →
    ∀ᶠ z in 𝓝 x, z ∉ b.closedInside → X =ᵈ[z] 0
  tail : side = .receive → ∀ z ∈ b.O, ∀ t, t < z.t →
    (z.atTime b.g t).1 ∉ e.safety.tent → a.y =ᵈ[z.atTime b.g t] qdot b.g X

class SunAPI [Tracks] [Stage] : Prop where
  recover {e : Cal.Env} {n : ℕ} {b : Scope e n} {side} {a} : Day b side a →
    ∃ X : Sq (V 4 → V 4), ∃ f : Sq (V 4 → ℝ), Sunlight b side a X f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat
