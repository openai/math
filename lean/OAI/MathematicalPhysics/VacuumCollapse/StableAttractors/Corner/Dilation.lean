module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Expansion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes

/-!
# Linear geometry of dilation

Common identities for `Corner.dilate`: spatial scaling in axis coordinates.
Here we view dilation as a CLM and read off the factors contributed
by partial differentiation. See also `Planet` for basic dilation calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Dilation

set_option autoImplicit false

@[expose] public section
noncomputable section

def factor (r : ℝ) (i : Fin 4) : ℝ := if i = 0 then 1 else r

theorem dilate_factor (r : ℝ) (y : Pt) (i : Fin 4) :
    dilate r y i = factor r i * y i := by
  cases i using Fin.cases
  · rw [factor, ite_eq_left rfl, one_mul]
    rfl
  · rw [factor, ite_eq_right (Fin.succ_ne_zero _)]
    rfl

/-- Dilation as a continuous linear map. -/
def dil (r : ℝ) : Pt →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap {
    toFun := dilate r
    map_add' y z := by ext; simp [dilate_factor, mul_add]
    map_smul' c y := by ext; simp [dilate_factor, mul_left_comm] }

theorem dil_axis (r : ℝ) (i : Fin 4) :
    dil r (axis Pt i) = factor r i • axis Pt i := by
  change dilate r _ = _
  ext j
  rw [dilate_factor]
  by_cases j = i <;> simp [*]

/-- No regularity on u needed for invertible spatial scaling. -/
theorem pd_dilate {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Pt → F} {r : ℝ} {y : Pt} (hr : r ≠ 0) (i : Fin 4) :
    pd i (u ∘ dilate r) y = factor r i • pd i u (dilate r y) := by
  have inv {a b : ℝ} (h : b * a = 1) : Function.LeftInverse (dil b) (dil a) := by
    intro x
    change dilate b (dilate a x) = x
    ext j
    by_cases hj : j = 0 <;> simp [dilate_factor, factor, hj, ← mul_assoc, h]
  let e := ContinuousLinearEquiv.equivOfInverse (dil r) (dil r⁻¹)
    (inv (inv_mul_cancel₀ hr)) (inv (mul_inv_cancel₀ hr))
  change pd i (u ∘ e) y = _
  rw [pd, e.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ u _ (dil r _) = _
  rw [dil_axis, map_smul]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Dilation
