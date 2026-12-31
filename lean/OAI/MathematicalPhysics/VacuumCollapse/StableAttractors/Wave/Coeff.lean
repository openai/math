module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher

/-!
# Locality and superposition for the classical wave residual

For the full left-hand side of the equation.
As for `acc` itself, value at a point only requires the corresponding `Coeff`;
we state it that way for flexibility. Thus with coefficient field `A` the
operator on a field `u` is `fun x => (A x).lhs u x`; many modules have their
own notation for this expression.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology
open scoped Accelerate FastAdditive

variable {ι E F : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (a : Coeff ι) {x : X 4} {u v : X 4 → ι → E}

def lhs (u : X 4 → ι → E) (x : X 4) :=
  pds [0, 0] u x - a.acc u x

theorem lhs_congr (h : u =ᶠ[𝓝 x] v) :
    a.lhs u x = a.lhs v x :=
  congrArg₂ (· - ·) (pds_congr _ h) (a.acc_congr h)

theorem lhs_zero (x : X 4) : a.lhs (0 : X 4 → ι → E) x = 0 := by
  rw [lhs, acc_zero, sub_zero]
  exact pds_zero _

theorem lhs_eq_zero (h : u =ᶠ[𝓝 x] 0) : a.lhs u x = 0 :=
  (a.lhs_congr h).trans (a.lhs_zero _)

theorem lhs_neg (u : X 4 → ι → E) (x : X 4) :
    a.lhs (-u) x = -a.lhs u x := by
  unfold lhs
  rw [acc_neg, Pi.neg_def, pds_neg, neg_sub']

theorem lhs_add (hu : CAt 2 u x) (hv : CAt 2 v x) :
    a.lhs (u + v) x = a.lhs u x + a.lhs v x :=
  (congrArg₂ (· - ·) (pds_add [0, 0] hu hv) (a.acc_add hu hv)).trans (add_sub_add_comm ..)

theorem lhs_sub (hu : CAt 2 u x) (hv : CAt 2 v x) :
    a.lhs (u - v) x = a.lhs u x - a.lhs v x :=
  (congrArg₂ (· - ·) (pds_sub [0, 0] hu hv) (a.acc_sub hu hv)).trans (sub_sub_sub_comm ..)

theorem lhs_clm (L : E →L[ℝ] F) (hu : CAt 2 u x) :
    a.lhs (fun y i => L (u y i)) x = fun i => L (a.lhs u x i) :=
  let M : (ι → E) →L[ℝ] (ι → F) := .pi fun i => L.comp (.proj i)
  (congrArg₂ (· - ·) (pds_clm M [0, 0] hu) (a.acc_clm L hu)).trans (map_sub M ..).symm

theorem lhs_smul {R : Type} [NormedRing R] [NormedAlgebra ℝ R]
    [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    (r : R) (hu : CAt 2 u x) :
    a.lhs (r • u) x = r • a.lhs u x :=
  a.lhs_clm (ContinuousLinearMap.lsmul ℝ R r) hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff
