module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp

/-!
# Bianchi gauge via a trace
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced

set_option autoImplicit false

noncomputable section

open scoped PlainSimp TensorRing.Gen

open Filter Cal
open EE (half)
open EE.Spot
open DeT
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Streets F] [Spots F F] [City F]
variable [Field E] [Algebra ℚ E] [Algebra F E] [Spots F E] [Laws F E]
variable {g h : (ι → F) → Matrix ι ι E} {x : ι → F}

public theorem bForm_trace (hg : IsMetricAt g x) (hh : IsSymmAt h x) :
    bForm (ms g x) (ms h x) = g x *ᵥ trace (g x)⁻¹ (linChrist g h x) := by
  funext i
  plain simp only [bForm, ms, gauge, gamma, Matrix.mulVec, dotProduct, trace, linChrist,
    EE.linChrist, Pi.add_apply, EE.christ, EE.linInv, EE.raise, Matrix.neg_apply,
    Matrix.mul_apply, half]
  tensor_ring! over ℚ [hg.isMetric.mul_inv', hg.isMetric.inv_isSymm.apply,
    hh.jet.isSymm.apply]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced
