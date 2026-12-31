module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveLaw
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Adapted wing frame identities

An elementary part of the pose proof (`B.Stave.Proof`), including
that the last column of the frame really is the ruling direction (at pose).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Factory

set_option autoImplicit false

public section

open DSL ZoomCalc Wing
open scoped Matrix

variable [Zoom] (f : Wing K)

lemma det_adapt (z a) : (f.adapt z a).det = f.opt z a 0 := by
  have v : (∑ i, f.opt z a i • (1 : M4) i) = f.opt z a := by
    funext j
    simp [Matrix.one_apply]
  have e : f.adapt z a = (1 : M4).updateRow 0 (f.opt z a) := by
    ext
    simp only [adapt, Matrix.of_apply, Matrix.updateRow_apply, Matrix.one_apply]
  have d := Matrix.det_updateRow_sum (1 : M4) 0 (f.opt z a)
  rwa [v, ← e, Matrix.det_one, smul_eq_mul, mul_one] at d

lemma frame_eq (z a) : f.frame 0 z a = f.jac z a * (f.adapt z a)⁻¹ := by
  rw [frame, clipMat_zero_floor]

lemma unit_last : unit 3 = (0, 1) := by
  unfold unit
  ext i
  · fin_cases i <;> rfl
  · rfl

lemma opt_last (z a) : f.opt z a 3 = 0 := by
  rw [opt, direction, unit_last]
  -- `difZ` sees constant lines twice.
  have d : difZ f.theta a.1 0 = 0 := by
    rw [← difZ_line]; simp
  change difZ _ _ (difZ _ _ 0, _) = _
  rw [d, ← difZ_line]
  simp

variable {f} {z : K} {a : Coord K}

lemma frame_inv_eq (ha : IsUnit (f.adapt z a).det) :
    (f.frame 0 z a)⁻¹ = f.adapt z a * (f.jac z a)⁻¹ := by
  rw [frame_eq, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ ha]

lemma frame_last (ha : IsUnit (f.adapt z a).det) (i) :
    f.frame 0 z a i 3 = f.jac z a i 3 := by
  have h : f.frame 0 z a * f.adapt z a = f.jac z a := by
    rw [frame_eq, Matrix.nonsing_inv_mul_cancel_right _ _ ha]
  have c (j) : f.adapt z a j 3 = if j = 3 then 1 else 0 := by
    simp only [adapt, Matrix.of_apply, opt_last]
    split
    · next e => rw [e, ite_eq_right (by decide)]
    · rfl
  rw [← h, Matrix.mul_apply]
  simp [c]

lemma pose_frame_last {r : Gear} {g : K4 → M4} (h : f.Pose r g z a) (i) :
    f.frame 0 z a i 3 = f.jac z a i 3 :=
  frame_last (by rw [det_adapt]; exact h.opt_low.ne_zero.isUnit) i

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stave.Factory
