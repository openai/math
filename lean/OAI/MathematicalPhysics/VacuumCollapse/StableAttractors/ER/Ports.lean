module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- internal

/-!
# Regularity of base frozen data
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports

set_option autoImplicit false

public section

variable {k : ℕ∞} {s : Settings} {D : Set (X 4)} {x : X 4}

theorem base_a (h : s.RegBase k D) (hx : x ∈ D) : CAt k s.base.a x := /-impl-/ by
  refine CAt.pi_iff.mpr ?_
  rintro (_ | _ | _ | _)
  · exact CAt.pi_iff.mp (grad4_cAt (h.ell x hx)) _
  · exact CAt.pi_iff.mp (CAt.pi_iff.mp (h.conn x hx) _) _
  · exact CAt.pi_iff.mp (h.T x hx) _
  · exact CAt.pi_iff.mp (h.b x hx) _

theorem base_lam (h : s.RegBase k D) (hx : x ∈ D) : CAt k s.base.lam x := /-impl-/
  contDiffAt_const.mul (contDiffAt_const.mul ((h.ell x hx).lower le_self_add)).exp

/-- The data inputs from the base settings are regular one order lower than those settings
(hence two orders lower than `ell`); they include gradients of `s.base.a`. -/
theorem base_data (h : s.RegBase (k+1) D) (hx : x ∈ D) : CAt k s.base.data x := /-impl-/
  Frozen.data_cAt (base_a h hx) ((base_lam h hx).lower le_self_add)
    ((h.f x hx).lower le_self_add)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
