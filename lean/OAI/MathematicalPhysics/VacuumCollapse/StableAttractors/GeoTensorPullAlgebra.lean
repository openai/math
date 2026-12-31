module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

-- internal

/-!
# Pullback algebra for higher tensors

Includes invariance of contractions under change of basis:
`Mat.trace_pull`, `Mat.pair_pull`, `Mat.pair4_pull`.
Also some purely first-order facts like `pullMetric_comp`.
For higher-order transformation laws see `Naturality`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped TensRing

variable {d e f : ℕ}

theorem Mat.pull_apply (g : Mat d) (A : Mat d e) (i j : Fin e) :
    g.pull A i j = ∑ a, ∑ b, A a i * A b j * g a b := /-impl-/ by
  unfold Mat.pull Mat.mm Mat.tp
  tens_ring

theorem Mat.pull_eq_bil (g : Mat d) (A : Mat d e) (i j : Fin e) :
    g.pull A i j = g.bil (A.col i) (A.col j) := /-impl-/ by
  rw [Mat.pull_apply]
  unfold Mat.bil Mat.col
  tens_ring

theorem jac_col (F : X d → X e) (x : X d) (i : Fin d) :
    (jac F x).col i = pd i F x := rfl

theorem pullMetric_apply (F : X d → X e) (g : X e → Mat e) (x : X d) (i j : Fin d) :
    pullMetric F g x i j = (g (F x)).bil (pd i F x) (pd j F x) :=
  Mat.pull_eq_bil ..

namespace Arr3

variable (R : Arr3 d) (A : Mat d e)

theorem pull_mm (B : Mat e f) :
    R.pull (A.mm B) = (R.pull A).pull B := /-impl-/ by
  funext i j k
  unfold pull Mat.pull Mat.mm Mat.tp
  tens_ring

@[simp] theorem pull_one : R.pull (Mat.one d) = R := /-impl-/ by
  funext i j k
  unfold pull Mat.pull Mat.mm Mat.tp Mat.one
  tens_ring

end Arr3

namespace Arr4

variable (R S : Arr4 d) (A : Mat d e)

theorem pull_eval (u v w z : X e) :
    (R.pull A).eval u v w z = R.eval (A.mv u) (A.mv v) (A.mv w) (A.mv z) := /-impl-/ by
  unfold pull eval Mat.bil Mat.col Mat.mv
  tens_ring

theorem pull_mm (B : Mat e f) :
    R.pull (A.mm B) = (R.pull A).pull B := by
  funext i j k l
  exact (pull_eval R A (B.col i) (B.col j) (B.col k) (B.col l)).symm

@[simp] theorem pull_one : R.pull (Mat.one d) = R := /-impl-/ by
  funext i j k l
  unfold pull eval Mat.bil Mat.col Mat.one
  tens_ring

variable (u v w z : X d)

@[simp] theorem zero_eval : eval 0 u v w z = 0 := by
  unfold eval
  simp only [Pi.zero_apply, Mat.zero_bil, mul_zero, Finset.sum_const_zero]

theorem add_eval :
    eval (R + S) u v w z = R.eval u v w z + S.eval u v w z := by
  unfold eval
  simp only [Pi.add_apply, Mat.add_bil, mul_add, Finset.sum_add_distrib]

theorem sub_eval :
    eval (R - S) u v w z = R.eval u v w z - S.eval u v w z := by
  unfold eval
  simp only [Pi.sub_apply, Mat.sub_bil, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem neg_eval :
    eval (-R) u v w z = -R.eval u v w z := by
  unfold eval
  simp only [Pi.neg_apply, Mat.neg_bil, mul_neg, Finset.sum_neg_distrib]

@[simp] theorem smul_eval (a : ℝ) :
    eval (a • R) u v w z = a * R.eval u v w z := /-impl-/ by
  unfold eval
  simp only [Pi.smul_apply, Mat.smul_bil]
  tens_ring

@[simp] theorem zero_pull : pull 0 A = 0 := by
  funext i j k l
  exact zero_eval ..

@[simp] theorem add_pull : pull (R + S) A = R.pull A + S.pull A := by
  funext i j k l
  exact add_eval ..

@[simp] theorem sub_pull : pull (R - S) A = R.pull A - S.pull A := by
  funext i j k l
  exact sub_eval ..

@[simp] theorem neg_pull : pull (-R) A = -R.pull A := by
  funext i j k l
  exact neg_eval ..

@[simp] theorem smul_pull (a : ℝ) : pull (a • R) A = a • R.pull A := by
  funext i j k l
  exact smul_eval ..

theorem pull_inv_cancel {B : Mat d} (h : B.det ≠ 0) :
    (R.pull B).pull B.inv = R := by
  rw [← pull_mm, Mat.mm_inv h, pull_one]

theorem inv_pull_cancel {B : Mat d} (h : B.det ≠ 0) :
    (R.pull B.inv).pull B = R := by
  rw [← pull_mm, Mat.inv_mm_self h, pull_one]

theorem pull_injective {B : Mat d} (h : B.det ≠ 0) :
    Function.Injective (pull · B) :=
  Function.LeftInverse.injective (g := (pull · B.inv)) (fun R => pull_inv_cancel R h)

theorem ext_eval {R S : Arr4 d} (h : ∀ u v w z, R.eval u v w z = S.eval u v w z) :
    R = S := by
  rw [← pull_one R, ← pull_one S]
  funext i j k l
  exact h ..

end Arr4

theorem kulkarni_pull (g h : Mat d) (A : Mat d e) :
    kulkarni (g.pull A) (h.pull A) = (kulkarni g h).pull A := /-impl-/ by
  funext i j k l
  unfold kulkarni Arr4.pull Arr4.eval Mat.bil Mat.pull Mat.mm Mat.tp Mat.col
  tens_ring

namespace Mat

variable (g h k : Mat d)

@[simp] theorem trace_zero : g.trace 0 = 0 := by
  simp [trace]

theorem trace_add : g.trace (h + k) = g.trace h + g.trace k := by
  simp only [trace, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem trace_sub : g.trace (h - k) = g.trace h - g.trace k := by
  simp only [trace, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem trace_neg : g.trace (-h) = -g.trace h := by
  simp [trace]

@[simp] theorem trace_smul (a : ℝ) : g.trace (a • h) = a * g.trace h := /-impl-/ by
  simp only [trace, Pi.smul_apply, smul_eq_mul]
  tens_ring

theorem IsMetric.trace_self {g : Mat d} (hg : g.IsMetric) : g.trace g = d := /-impl-/ by
  unfold trace
  tens_ring [hg.symm, inv_mm_sum hg.det]

theorem IsMetric.pair_self_left {g : Mat d} (hg : g.IsMetric) :
    g.pair g h = g.trace h := /-impl-/ by
  unfold pair trace
  tens_ring [hg.symm, hg.inv.symm, inv_mm_sum hg.det]

theorem Symm.pair_comm {g : Mat d} (hg : g.Symm) :
    g.pair h k = g.pair k h := /-impl-/ by
  unfold pair
  tens_ring [hg.inv]

variable {A : Mat d}

theorem trace_pull (ha : A.det ≠ 0) :
    (g.pull A).trace (h.pull A) = g.trace h := /-impl-/ by
  unfold trace
  rw [inv_pull]
  unfold pull mm tp
  tens_ring [mm_inv_sum ha]

theorem pair_pull (ha : A.det ≠ 0) :
    (g.pull A).pair (h.pull A) (k.pull A) = g.pair h k := /-impl-/ by
  unfold pair
  rw [inv_pull]
  unfold pull mm tp
  tens_ring [mm_inv_sum ha]

theorem pair4_pull (R S : Arr4 d) (ha : A.det ≠ 0) :
    (g.pull A).pair4 (R.pull A) (S.pull A) = g.pair4 R S := /-impl-/ by
  unfold pair4 pair
  rw [inv_pull]
  unfold pull mm tp Arr4.pull Arr4.eval bil col
  tens_ring [mm_inv_sum ha]

end Mat

theorem pullMetric_comp {F : X d → X e} {G : X e → X f} {x : X d} (g : X f → Mat f)
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    pullMetric (G ∘ F) g x = pullMetric F (pullMetric G g) x := by
  unfold pullMetric
  rw [jac_comp hG hF, Function.comp_apply, Mat.pull_mm]

@[simp] theorem pullMetric_id (g : X d → Mat d) :
    pullMetric id g = g := by
  funext x
  simp [pullMetric]

theorem pullCovector_comp {F : X d → X e} {G : X e → X f} {x : X d} (ω : X f → X f)
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    pullCovector (G ∘ F) ω x = pullCovector F (pullCovector G ω) x := by
  unfold pullCovector
  rw [jac_comp hG hF, Function.comp_apply, Mat.tp_mm, Mat.mm_mv]

theorem pullVector_comp {F G : X d → X d} {x : X d} (V : X d → X d)
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    pullVector (G ∘ F) V x = pullVector F (pullVector G V) x := by
  unfold pullVector
  rw [jac_comp hG hF, Function.comp_apply, Mat.inv_mm, Mat.mm_mv]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
