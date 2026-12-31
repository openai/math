module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

-- internal

/-!
# Smooth tensor transformation

For a field on spacetime one sometimes needs the transformation as
a matrix-valued function, e.g. for multiplying estimates. Ordinary
smoothness on matrix space suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open ER

theorem ER.smooth_pullSym :
    ContDiff ℝ (⊤ : ℕ∞) (fun A => (pullSym A).toContinuousLinearMap) := /-impl-/ by
  refine contDiff_clm_apply_iff.mpr fun t => contDiff_iff_contDiffAt.mpr fun B => ?_
  change CAt ⊤ (fun A => pullSym A t) B
  simp only [pullSym_apply]
  exact (CAt.pull contDiffAt_const contDiffAt_id).pack

theorem CAt.pullSym {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {A : E → Mat 4} {x} (h : CAt k A x) :
    CAt k (fun y => (pullSym (A y)).toContinuousLinearMap) x := /-impl-/
  (smooth_pullSym.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.comp x h

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
