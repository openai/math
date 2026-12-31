module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeSpeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Schwarzschild cones on either side of the horizon
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
public section

open SmoothBranching
open scoped SmoothBranching.RealArith

variable {z : V 4}

private lemma small : ‖(0 : V 4)‖ < 1/100 := by rw [norm_zero]; rarith

lemma schwarz_temporal (hz : x z ∈ band) (hi : 1/2 < x z) :
    (Cone.ofSlice (g 0 z)).temporal (covX z) := by
  have neg : P 0 (x z) < 0 := by
    rw [P_zero]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (by rarith [hi])) (by rarith [hi])
  rw [Cone.ofSlice_eq, (sliced_g small hz).speedMetric.temporal_iff,
    g_xx small hz, g_tx small hz, q_zero, A_zero, s_inner _ (by rarith [hi])]
  exact ⟨by rarith [neg], by rarith [neg]⟩

lemma schwarz_static (hl : 0 < x z) (hu : x z < 1/2) :
    (Cone.ofSlice (g 0 z)).time (tx 1 0) := by
  have hz : x z < 2 := by rarith [hu]
  refine ⟨?_, zero_lt_one⟩
  rw [bil_g_zero, tx_zero, P_zero, fderiv_x hz, fderiv_ang hz, sp_tx,
    dotProduct_zero, zero_smul, sub_zero, smul_zero, dotProduct_zero]
  rarith [hl * hl * hu]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
