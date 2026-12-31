module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeAngleMesh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar

/-!
# Bearing of an excursion frame

Reflecting proof. The vertical row only depends on the excursion
angle, not the spin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

section
variable [Zoom]

theorem vertical_az (a : K) (q : KS3) (k) :
    KS3.rotate (KS3.az a * q) 2 k = KS3.rotate q 2 k := by
  have h := Reads.rep q
  apply ((((Reads.rep a).ks3_az).mul h).rotate_entry _ _).eq (h.rotate_entry _ _)
  exact .of_forall (by
    intro
    rw [S3.rotate_mul, S3.az_matrix, Matrix.mul_apply]
    simp [Fin.sum_univ_three])

private theorem yaw (q : KS3) {y r} (hq : q.1 = packQ (arr3 0 y 0) r) (u : Fin 3 → K) :
    imQ (KS3.adj q (packQ u 0)) = arr3
      ((r^2-y^2)*u 0 + (2*r*y)*u 2) ((r^2+y^2)*u 1) ((r^2-y^2)*u 2 - (2*r*y)*u 0) := by
  simp only [KS3.adj, KS3.val_inv, hq, kmulQ, kconjQ, imQ_packQ, reQ_packQ]
  apply ext3 <;> simp [cross3, dotProduct, Fin.sum_univ_three] <;> ring

theorem frame_matrix {s c : K} (h : s^2+c^2 = 1) (hc : 0 < 1+c) :
    KS3.rotate (frame s c) =
      Matrix.of (arr3 (arr3 c 0 (-s)) (arr3 0 1 0) (arr3 s 0 c)) := by
  let r := K.sqrt ((1+c)/2)
  have hr : r^2 = (1+c)/2 := K.sq_sqrt (by positivity)
  have nr : r ≠ 0 := fun hh => by rw [hh] at hr; linarith
  let y := -s / (2*r)
  have hy : 2*r*y = -s := mul_div_cancel₀ _ (by positivity)
  have yy : y^2 = (1-c)/2 := by
    apply mul_left_cancel₀ (show (2*r)^2 ≠ 0 by positivity)
    rw [← mul_pow, hy, mul_pow, hr]
    linear_combination h
  have hq : (packQ (arr3 0 y 0) r) ⬝ᵥ packQ (arr3 0 y 0) r = 1 := by
    simp [packQ, dotProduct, Fin.sum_univ_four]
    linarith
  have he : frame s c = ⟨_, hq⟩ := KSph.toSph_val_self ⟨_, hq⟩
  ext i j
  rw [KS3.rotate, Matrix.of_apply, yaw _ (congrArg Subtype.val he), hy,
    show r^2 - y^2 = c by linarith, show r^2 + y^2 = 1 by linarith]
  fin_cases i <;> fin_cases j <;> simp

theorem vertical_frame {s c : K} (h : s^2+c^2 = 1) (hc : 0 < 1+c) (k) :
    KS3.rotate (frame s c) 2 k = arr3 s 0 c k := by
  rw [frame_matrix h hc]
  rfl

open scoped Matrix in
theorem frame_direction {s c : K} (h : s^2+c^2 = 1) (hc : 0 < 1+c) :
    KS3.rotate (frame s c) *ᵥ arr3 0 0 1 = arr3 (-s) 0 c := by
  rw [frame_matrix h hc]
  apply ext3 <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end

variable [Request] [Design] [Block] [Loom] [Through]

theorem Dye.Run.vertical {x : Dye} {W p σ α} (h : x.Run W p σ α) (k) :
    x.stem.body k 2 = arr3 x.s 0 x.c k := by
  have hc : 0 < x.c := lt_of_lt_of_le (mon_pos _) h.cosine
  rw [Stem.body, h.frm, vertical_az]
  exact vertical_frame h.circle (by positivity) k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
