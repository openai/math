module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc

-- internal

/-!
# Acceleration normalization as a smoothly varying operator
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

def accelOp (g : Ten ℝ) : Ten ℝ →L[ℝ] Ten ℝ :=
  (accel_linear g).mk'.toContinuousLinearMap

def unaccelOp (g : Ten ℝ) : Ten ℝ →L[ℝ] Ten ℝ :=
  (unaccel_linear g).mk'.toContinuousLinearMap

variable {g : Ten ℝ}

-- begin internal
-- cf. smooth_op in PairDual (use derivative in second slot)

private lemma bundle {A : Ten ℝ → Ten ℝ →L[ℝ] Ten ℝ}
    (h : CAt ⊤ (fun z : Ten ℝ × Ten ℝ => A z.1 z.2) (g, 0)) : CAt ⊤ A g := by
  simpa using ContDiffAt.fderiv (m := ↑(⊤ : ℕ∞))
    (f := fun x => ⇑(A x)) h (contDiffAt_const (c := (0 : Ten ℝ))) (by norm_cast)

-- end internal

lemma accelOp_cAt (ht : Temporal (unpack g)) : CAt ⊤ accelOp g := /-impl-/
  bundle (accel_cAt ht.lorentz.det (left_ne_zero_of_mul_eq_one (mul_normalizer ht)) 0)

lemma unaccelOp_cAt (hd : Mat.det (unpack g) ≠ 0) : CAt ⊤ unaccelOp g := /-impl-/
  bundle (unaccel_cAt hd 0)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
