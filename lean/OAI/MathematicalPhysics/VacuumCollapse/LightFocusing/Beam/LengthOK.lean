module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOLength
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.SysAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Regularity of a frequency length
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.LengthOK

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open SmoothBranching.Micro SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Stat SmoothBranching.Stat.Rf Set
open scoped ContDiff

open SmoothBranching

variable {Y : Mfd 3} [Pack Y] {ℓ : PS 3 → ℝ}

theorem rpow_good (h : LengthOK Y ℓ) (p : ℝ) :
    HomGood p (fun (_ : ℝ) z => ℓ z ^ p) :=
  RF.homGood_of_fixed
    (fun z hz => ((Real.contDiffAt_rpow_const_of_ne (h.pos z.2 hz).ne').comp _ (h.smooth z.2 hz)).comp
      z contDiffAt_snd)
    (fun _ ξ hξ x i => congrArg (fun a => a ^ p) (h.per ξ hξ x i))
    (fun _ x ξ hξ t ht => by rw [h.hom x ξ hξ t ht,
      Real.mul_rpow ht.le (h.pos (x, ξ) hξ).le, smul_eq_mul])
    0 (by intros; rfl)

theorem good (h : LengthOK Y ℓ) :
    HomGood 1 (fun _ : ℝ => ℓ) := by
  simpa only [Real.rpow_one] using h.rpow_good 1

theorem inv_good (h : LengthOK Y ℓ) :
    HomGood (-1) (fun (_ : ℝ) z => (ℓ z)⁻¹) := by
  simpa only [Real.rpow_neg_one] using h.rpow_good (-1)

variable (I : Type) [Fintype I] [DecidableEq I]

theorem one_good (h : LengthOK Y ℓ) :
    HomGood 1 (fun (_ : ℝ) z => ℓ z • (1 : Matrix I I ℂ)) :=
  h.good.map (ContinuousLinearMap.toSpanSingleton ℝ 1)

theorem inv_one_good (h : LengthOK Y ℓ) :
    HomGood (-1) (fun (_ : ℝ) z => (ℓ z)⁻¹ • (1 : Matrix I I ℂ)) :=
  h.inv_good.map (ContinuousLinearMap.toSpanSingleton ℝ 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.LengthOK
