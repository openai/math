module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Reads

/-!
# Group laws for rotations on the zoom sphere

Reflecting proof. Some elementary helpers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open scoped Matrix
open Ultra

variable [Zoom]

theorem ZoomCalc.Reads.rotationMatrix {q : KS3} {r : Hy S3} (h : Reads q r) :
    Reads (KS3.rotate q) (S3.rotate r) := fun i j => h.rotate_entry i j

namespace KS3

theorem rotate_one : rotate 1 = 1 :=
  Reads.one.rotationMatrix.eq .one (.of_forall S3.rotate_one)

variable (r s : KS3)

theorem rotate_mul : rotate (r*s) = rotate r * rotate s :=
  ((Reads.rep r).mul (.rep s)).rotationMatrix.eq
    ((Reads.rep r).rotationMatrix.matMul (Reads.rep s).rotationMatrix)
    (.of_forall (S3.rotate_mul ..))

theorem rotate_inv : rotate r⁻¹ = (rotate r)ᵀ :=
  have h : Reads ((rotate r)ᵀ) ((S3.rotate (rep r))ᵀ) := fun i j => (Reads.rep r).rotate_entry j i
  (Reads.rep r).ks3_inv.rotationMatrix.eq h (.of_forall (S3.rotate_inv _))

theorem rotate_transpose_mul : (rotate r)ᵀ * rotate r = 1 := by
  rw [← rotate_inv, ← rotate_mul, inv_mul_cancel, rotate_one]

theorem rotate_mul_transpose : rotate r * (rotate r)ᵀ = 1 := by
  rw [← rotate_inv, ← rotate_mul, mul_inv_cancel, rotate_one]

theorem rotate_det : (rotate r).det = 1 :=
  (Reads.rep r).rotationMatrix.det.eq .one (.of_forall (S3.rotate_det _))

theorem rotate_pack (s : KS3) (u : Fin 3 → K) (b : K) :
    adj s (packQ u b) = packQ (rotate s *ᵥ u) b :=
  ((Reads.rep s).adj ((Reads.rep u).packQ (.rep b))).eq
    (((Reads.rep s).rotate_mulVec (.rep u)).packQ (.rep b))
    (.of_forall (S3.adj_packQ ..))

theorem price_rotate : Price 0 (rotate r) := by
  intro i j
  let q : KS2 :=
    ⟨rotate r i, by
      have h := congrFun (congrFun (rotate_mul_transpose r) i) i
      exact h.trans (Matrix.one_apply_eq _)⟩
  exact KSph.price_zero q j

theorem lifts_rotate : Lifts rotate := ⟨S3.rotate, fun _ _ _ h => h.rotationMatrix⟩

end KS3

namespace KS2

variable (r s : KS3) (x : KS2)

theorem rotate_one : rotate 1 x = x := by
  apply Subtype.ext; simp [rotate, KS3.rotate_one]

theorem rotate_mul : rotate (r*s) x = rotate r (rotate s x) := by
  apply Subtype.ext; simp [rotate, KS3.rotate_mul]

theorem inv_rotate : rotate r⁻¹ (rotate r x) = x := by
  rw [← rotate_mul, inv_mul_cancel, rotate_one]

theorem rotate_inverse : rotate r (rotate r⁻¹ x) = x := by
  rw [← rotate_mul, mul_inv_cancel, rotate_one]

theorem lifts_rotate : Lifts (Function.uncurry rotate) :=
  ⟨Function.uncurry S2.rotate, fun _ _ _ h => h.1.ks2_rotate h.2⟩

end KS2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
