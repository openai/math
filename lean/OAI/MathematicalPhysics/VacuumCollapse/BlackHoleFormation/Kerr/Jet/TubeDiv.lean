module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetCalculus

/-! # Divergence -/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false
noncomputable section

open SmoothBranching

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {z : Zone} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Packaging first partials. -/
def parts (f : Jet z E) : Jet z (Fin 4 → E) := pi (fun i => P i f)

@[simp] lemma run_parts [UIdx] (f : Jet z E) (p : z.Loc) (i : Fin 4) :
    f.parts p i = P i f p := rfl

/-- Coordinate divergence. -/
def div (J : Jet z (Fin 4 → E)) : Jet z E :=
  ∑ i, (P i J).get i

lemma run_div [UIdx] (J : Jet z (Fin 4 → E)) (p : z.Loc) :
    J.div p = ∑ i, P i J p i :=
  run_sum p _ _

lemma run_div_rep [UIdx] (J : Jet z (Fin 4 → E)) (p : z.Loc) :
    J.div p = ∑ i, pd i J.rep p.val i :=
  run_div J p

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
