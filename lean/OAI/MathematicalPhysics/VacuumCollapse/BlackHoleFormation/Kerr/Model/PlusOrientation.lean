module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Model time orientation

Our slices are spacelike by the inverse metric calculation. A single
explicit test vector verifies the orientation of the Cartan frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
public section

open SmoothBranching
open scoped SmoothBranching.RealArith

open SmoothBranching.CEFE
open scoped Matrix

lemma timeFrame_raw {p z : V 4} (hp : ‖p‖ < 1/100) (hz : x z ∈ band) :
    TimeFrame (raw p z).cof := by
  have hs := shiftOK hp hz
  let u := frameTime p z (s p (x z)) (b p (x z))
  have hmet : pull (eta 4) (raw p z).cof = g p z := metric_raw hp hz
  have cof : (raw p z).cof *ᵥ u = E p z u := cof_raw_mulVec ..
  have ht : (Cone.ofSlice (g p z)).time u := ⟨hs.frameTime_neg, hs.frameTime_pos⟩
  refine timeFrame_of_time (sliced_g hp hz) hmet ht (timelike_iff_time.mpr ⟨?_, ?_⟩)
  · rw [← bil_pull, hmet]
    exact ht.1
  have e : θ p z u = b p (x z) * q p z := θ_frameVec hs.hx (dotProduct_zero _) ..
  have d : fderiv ℝ x z u = -s p (x z) := dx_frameVec hs.hx (dotProduct_zero _) ..
  have ha : α p z u = q p z := by
    rw [α, e, d, f, ← mul_assoc, div_mul_cancel₀ _ hs.Bpos.ne']
    rarith
  have hb : β p z u = b p (x z) / 2 := by
    rw [β, e, d, k, ← div_div, mul_comm (b p (x z)) (q p z), ← mul_assoc,
      div_mul_cancel₀ _ (q_pos ..).ne']
    rarith
  rw [cof, E, ha, hb, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, N, L,
    Pi.smul_apply, tx_zero, tx_zero, tx_zero]
  simp only [smul_eq_mul, mul_one, add_zero]
  exact add_pos (mul_pos (q_pos ..) (inv_pos.mpr zero_lt_two)) (half_pos hs.Bpos)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
