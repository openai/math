module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitLeg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinBasic

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot

/-!
# Turning a leg frame

Elementary columns and derivative for the **null rotation**, in notation
of ribbon coordinates. Used both planning and analyzing a lens.
Compare
`Third.Lens.Turn` (transverse coordinate change).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

public section

open Extensions Ribbon.Extensions

open Ribbon

lemma rotation_nose (b : X 2) :
    (Leg.rotation b).tp 0 = ixt 1 b (-(b ⬝ᵥ b) / 2) := by
  funext i; fin_cases i <;> rfl

lemma rotation_tx (b : X 2) (i) :
    (Leg.rotation b).tp (tx i) = ixt 0 (axis _ i) (-b i) := by
  funext j; fin_cases i <;> fin_cases j <;> rfl

lemma rotation_last (b : X 2) :
    (Leg.rotation b).tp 3 = axis _ 3 := by
  funext j; fin_cases j <;> rfl

attribute [local fun_prop] contDiff_ixt

lemma smooth_rotation {k : WithTop ℕ∞} : ContDiff ℝ k Leg.rotation := by
  have h i : ContDiff ℝ k (fun b => (Leg.rotation b).tp i) := by
    cases i using tx_cases <;>
      simp only [rotation_nose, rotation_tx, rotation_last, dotProduct] <;> fun_prop
  exact contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mp (h j) i

/-- Effect on a screen vector. -/
lemma rotation_screen (b v : X 2) :
    (Leg.rotation b).mv (ixt 0 v 0) = ixt 0 v (-(b ⬝ᵥ v)) := by
  funext j
  change (∑ i, (Leg.rotation b).tp i j * _) = _
  rw [sum_tx, ixt_zero, ixt_last, mul_zero, mul_zero, zero_add, add_zero]
  have basis i j : axis (X 2) i j = if j = i then 1 else 0 := Pi.single_apply ..
  cases j using tx_cases <;>
    simp [rotation_tx, ixt_zero, ixt_tx, ixt_last, basis, ite_mul, dotProduct,
      -Fin.sum_univ_two]

/-- Differential of the turned nose: the turned screen. -/
lemma rotation_rate {b : ℝ → X 2} {θ : ℝ} {v : X 2} (h : HasDerivAt b v θ) :
    HasDerivAt (fun s => (Leg.rotation (b s)).tp 0)
      ((Leg.rotation (b θ)).mv (ixt 0 v 0)) θ := by
  simp only [rotation_nose, rotation_screen]
  refine (hasDerivAt_const _ _).ixt h ?_
  have hd := (h.dotProd h).neg.div_const 2
  rw [dotProduct_comm v, neg_div, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at hd
  exact hd

lemma rotation_deriv (b : X 2) (θ : ℝ) :
    HasDerivAt (fun s => (Leg.rotation (s • b)).tp 0)
      ((Leg.rotation (θ • b)).mv (ixt 0 b 0)) θ :=
  rotation_rate (by simpa only [one_smul] using (hasDerivAt_id' θ).smul_const b)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
