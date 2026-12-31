module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.TubeDiv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Comm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Deriv

/-!
# Divergence rules on vector currents
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

open SmoothBranching
open scoped Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {z : Zone}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma div_add (J K : Jet z (Fin 4 → E)) :
    (J + K).div = J.div + K.div := by
  refine Jet.ext fun p => ?_
  simp only [run_add, run_div, P, D_add, Pi.add_apply, Finset.sum_add_distrib]

lemma div_sub (J K : Jet z (Fin 4 → E)) :
    (J - K).div = J.div - K.div := by
  refine Jet.ext fun p => ?_
  simp only [run_sub, run_div, P, D_sub, Pi.sub_apply, Finset.sum_sub_distrib]

end

lemma div_smul (f : Jet z ℝ) (J : Jet z (V 4)) :
    (f • J).div = D J f + f * J.div := by
  rw [D_eq_sum_P]
  refine Jet.ext fun p => ?_
  simp only [run_div, P, D_smul, run_add, run_smul, run_mul, run_sum, run_get,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
