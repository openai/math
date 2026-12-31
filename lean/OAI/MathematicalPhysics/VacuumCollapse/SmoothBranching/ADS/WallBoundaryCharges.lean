module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryStress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Conserved charges

Charge integrals on a full sphere at time t. Initial-data charges, computed
in any representative germ. See also `Boundary.Stress`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Q(Y) on a constant-time cut. -/
def charge (τ : cyl → Mat 3 3) (t : ℝ) (Y : cyl → V 3) : ℝ :=
  ∫ n : sph 2, bil (τ (t, n)) (Pi.single 0 1) (Y (t, n)) ∂area2

/-- Charges in coordinate order (`ChargeVec`). -/
def charges (τ : cyl → Mat 3 3) (t : ℝ) : ChargeVec :=
  let f := fun x => charge τ t (ckv x)
  (f (.time 1),
   fun i => f (.rot (Pi.single i 1)),
   fun i => f (.boost (Pi.single i 1) 0),
   fun i => f (.boost 0 (Pi.single i 1)))

/-- Initial charges from any representative. -/
def IData.charges (d : IData) : ChargeVec := by
  classical
  exact if h : ∃ a : Rep, a.Germ ∧ a.data = d then
    ADS.charges h.choose.stress 0
  else 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
