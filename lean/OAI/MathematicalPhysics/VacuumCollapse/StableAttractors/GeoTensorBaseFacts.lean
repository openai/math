module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Algebra.Order.Star.Real

/-!
# Elementary matrix API

`Mat` operations, algebra via Mathlib matrices, correspondence with
continuous linear maps, Jacobian.

The bridge `A.toMatrix` to Mathlib's `Matrix` is definitional for a
number of operations (we start with those lemmas below); we also use
this to transfer lemmas directly.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d e f g : ℕ}

namespace Mat

theorem one_apply (i j : Fin d) :
    one d i j = if i = j then 1 else 0 := rfl

@[simp] theorem tp_apply (A : Mat d e) (i : Fin e) (j : Fin d) :
    A.tp i j = A j i := rfl

theorem mm_apply (A : Mat d e) (B : Mat e f) (i : Fin d) (j : Fin f) :
    A.mm B i j = ∑ k, A i k * B k j := rfl

theorem mv_apply (A : Mat d e) (x : X e) (i : Fin d) :
    A.mv x i = ∑ j, A i j * x j := rfl

@[simp] theorem toMatrix_apply (A : Mat d e) (i : Fin d) (j : Fin e) :
    A.toMatrix i j = A i j := rfl

theorem toMatrix_injective : Function.Injective (toMatrix (d := d) (e := e)) :=
  fun _ _ h => h

@[simp] theorem toMatrix_one : (one d).toMatrix = 1 := rfl

@[simp] theorem toMatrix_zero : (0 : Mat d e).toMatrix = 0 := rfl

@[simp] theorem toMatrix_add (A B : Mat d e) :
    toMatrix (A + B) = A.toMatrix + B.toMatrix := rfl

@[simp] theorem toMatrix_neg (A : Mat d e) :
    toMatrix (-A) = -A.toMatrix := rfl

@[simp] theorem toMatrix_sub (A B : Mat d e) :
    toMatrix (A - B) = A.toMatrix - B.toMatrix := rfl

@[simp] theorem toMatrix_smul (a : ℝ) (A : Mat d e) :
    toMatrix (a • A) = a • A.toMatrix := rfl

@[simp] theorem toMatrix_tp (A : Mat d e) :
    A.tp.toMatrix = A.toMatrix.transpose := rfl

@[simp] theorem toMatrix_mm (A : Mat d e) (B : Mat e f) :
    (A.mm B).toMatrix = A.toMatrix * B.toMatrix := rfl

@[simp] theorem toMatrix_inv (A : Mat d) :
    A.inv.toMatrix = A.toMatrix⁻¹ := rfl

theorem mv_eq_mulVec (A : Mat d e) (x : X e) :
    A.mv x = A.toMatrix.mulVec x := rfl

/-! ## Transpose, multiplication -/

@[simp] theorem tp_tp (A : Mat d e) : A.tp.tp = A := rfl

@[simp] theorem tp_add (A B : Mat d e) : tp (A + B) = A.tp + B.tp := rfl

@[simp] theorem tp_neg (A : Mat d e) : tp (-A) = -A.tp := rfl

@[simp] theorem tp_sub (A B : Mat d e) : tp (A - B) = A.tp - B.tp := rfl

@[simp] theorem tp_zero : tp (0 : Mat d e) = 0 := rfl

@[simp] theorem tp_one : (one d).tp = one d :=
  toMatrix_injective (by simp)

@[simp] theorem tp_smul (a : ℝ) (A : Mat d e) : tp (a • A) = a • A.tp := rfl

@[simp] theorem tp_mm (A : Mat d e) (B : Mat e f) :
    (A.mm B).tp = B.tp.mm A.tp :=
  Matrix.transpose_mul A.toMatrix B.toMatrix

theorem mm_assoc (A : Mat d e) (B : Mat e f) (C : Mat f g) :
    (A.mm B).mm C = A.mm (B.mm C) :=
  Matrix.mul_assoc A.toMatrix B.toMatrix C.toMatrix

@[simp] theorem one_mm (A : Mat d e) : (one d).mm A = A :=
  Matrix.one_mul A.toMatrix

@[simp] theorem mm_one (A : Mat d e) : A.mm (one e) = A :=
  Matrix.mul_one A.toMatrix

section
variable (a : ℝ) (A A' : Mat d e) (B : Mat e f)

@[simp] theorem zero_mm : mm (0 : Mat d e) B = 0 :=
  Matrix.zero_mul B.toMatrix

theorem add_mm : mm (A + A') B = mm A B + mm A' B :=
  Matrix.add_mul A.toMatrix A'.toMatrix B.toMatrix

@[simp] theorem neg_mm : mm (-A) B = -mm A B :=
  Matrix.neg_mul A.toMatrix B.toMatrix

theorem sub_mm : mm (A - A') B = mm A B - mm A' B :=
  Matrix.sub_mul A.toMatrix A'.toMatrix B.toMatrix

@[simp] theorem smul_mm : mm (a • A) B = a • mm A B :=
  Matrix.smul_mul a A.toMatrix B.toMatrix

end

section
variable (A : Mat d e) (a : ℝ) (B B' : Mat e f)

@[simp] theorem mm_zero : mm A (0 : Mat e f) = 0 :=
  Matrix.mul_zero A.toMatrix

theorem mm_add : mm A (B + B') = mm A B + mm A B' :=
  Matrix.mul_add A.toMatrix B.toMatrix B'.toMatrix

@[simp] theorem mm_neg : mm A (-B) = -mm A B :=
  Matrix.mul_neg A.toMatrix B.toMatrix

theorem mm_sub : mm A (B - B') = mm A B - mm A B' :=
  Matrix.mul_sub A.toMatrix B.toMatrix B'.toMatrix

@[simp] theorem mm_smul : mm A (a • B) = a • mm A B :=
  Matrix.mul_smul A.toMatrix a B.toMatrix

end

theorem mm_mv (A : Mat d e) (B : Mat e f) (x : X f) :
    (A.mm B).mv x = A.mv (B.mv x) :=
  (Matrix.mulVec_mulVec x A.toMatrix B.toMatrix).symm

@[simp] theorem one_mv (x : X d) : (one d).mv x = x :=
  Matrix.one_mulVec x

section
variable (a : ℝ) (A B : Mat d e) (x : X e)

@[simp] theorem zero_mv : mv (0 : Mat d e) x = 0 :=
  Matrix.zero_mulVec x

theorem add_mv : mv (A + B) x = mv A x + mv B x :=
  Matrix.add_mulVec A.toMatrix B.toMatrix x

@[simp] theorem neg_mv : mv (-A) x = -mv A x :=
  Matrix.neg_mulVec x A.toMatrix

theorem sub_mv : mv (A - B) x = mv A x - mv B x :=
  Matrix.sub_mulVec A.toMatrix B.toMatrix x

@[simp] theorem smul_mv : mv (a • A) x = a • mv A x :=
  Matrix.smul_mulVec a A.toMatrix x

end

section
variable (A : Mat d e) (a : ℝ) (x y : X e)

@[simp] theorem mv_zero : mv A (0 : X e) = 0 :=
  Matrix.mulVec_zero A.toMatrix

theorem mv_add : mv A (x + y) = mv A x + mv A y :=
  Matrix.mulVec_add A.toMatrix x y

@[simp] theorem mv_neg : mv A (-x) = -mv A x :=
  Matrix.mulVec_neg x A.toMatrix

theorem mv_sub : mv A (x - y) = mv A x - mv A y :=
  Matrix.mulVec_sub A.toMatrix x y

@[simp] theorem mv_smul : mv A (a • x) = a • mv A x :=
  Matrix.mulVec_smul A.toMatrix a x

end

/-! ## Bilinear form -/

theorem bil_eq_dot (A : Mat d e) (x : X d) (y : X e) :
    A.bil x y = x ⬝ᵥ A.mv y := by
  unfold bil dotProduct mv
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (A i j), mul_assoc]

@[simp] theorem tp_bil (A : Mat d e) (y : X e) (x : X d) :
    A.tp.bil y x = A.bil x y := by
  unfold bil tp
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    mul_right_comm _ _ _

theorem dot_tp_mv (A : Mat d e) (x : X d) (y : X e) :
    y ⬝ᵥ A.tp.mv x = x ⬝ᵥ A.mv y := by
  rw [← bil_eq_dot, tp_bil, bil_eq_dot]

@[simp] theorem one_bil (x y : X d) : (one d).bil x y = x ⬝ᵥ y := by
  rw [bil_eq_dot, one_mv]

section
variable (a : ℝ) (A B : Mat d e) (x : X d) (y : X e)

@[simp] theorem zero_bil : bil (0 : Mat d e) x y = 0 := by
  simp only [bil_eq_dot, zero_mv, dotProduct_zero]

theorem add_bil : bil (A + B) x y = bil A x y + bil B x y := by
  simp only [bil_eq_dot, add_mv, dotProduct_add]

@[simp] theorem neg_bil : bil (-A) x y = -bil A x y := by
  simp only [bil_eq_dot, neg_mv, dotProduct_neg]

theorem sub_bil : bil (A - B) x y = bil A x y - bil B x y := by
  simp only [bil_eq_dot, sub_mv, dotProduct_sub]

@[simp] theorem smul_bil : bil (a • A) x y = a • bil A x y := by
  simp only [bil_eq_dot, smul_mv, dotProduct_smul]

end

section
variable (A : Mat d e) (a : ℝ) (x x' : X d) (y : X e)

@[simp] theorem bil_zero_left : bil A (0 : X d) y = 0 := by
  simp only [bil_eq_dot, zero_dotProduct]

theorem bil_add_left : bil A (x + x') y = bil A x y + bil A x' y := by
  simp only [bil_eq_dot, add_dotProduct]

@[simp] theorem bil_neg_left : bil A (-x) y = -bil A x y := by
  simp only [bil_eq_dot, neg_dotProduct]

theorem bil_sub_left : bil A (x - x') y = bil A x y - bil A x' y := by
  simp only [bil_eq_dot, sub_dotProduct]

@[simp] theorem bil_smul_left : bil A (a • x) y = a • bil A x y := by
  simp only [bil_eq_dot, smul_dotProduct]

end

section
variable (A : Mat d e) (x : X d) (a : ℝ) (y y' : X e)

@[simp] theorem bil_zero_right : bil A x (0 : X e) = 0 := by
  simp only [bil_eq_dot, mv_zero, dotProduct_zero]

theorem bil_add_right : bil A x (y + y') = bil A x y + bil A x y' := by
  simp only [bil_eq_dot, mv_add, dotProduct_add]

@[simp] theorem bil_neg_right : bil A x (-y) = -bil A x y := by
  simp only [bil_eq_dot, mv_neg, dotProduct_neg]

theorem bil_sub_right : bil A x (y - y') = bil A x y - bil A x y' := by
  simp only [bil_eq_dot, mv_sub, dotProduct_sub]

@[simp] theorem bil_smul_right : bil A x (a • y) = a • bil A x y := by
  simp only [bil_eq_dot, mv_smul, dotProduct_smul]

end

/-! ## Coordinate basis and symmetry -/

theorem mv_axis_apply (A : Mat d e) (j : Fin e) (i : Fin d) :
    A.mv (axis (X e) j) i = A i j :=
  congrFun (Matrix.mulVec_single_one A.toMatrix j) i

theorem bil_axis_left (A : Mat d e) (i : Fin d) (y : X e) :
    A.bil (axis (X d) i) y = A.mv y i := by
  rw [bil_eq_dot]
  change Pi.single i 1 ⬝ᵥ _ = _
  rw [single_dotProduct, one_mul]

theorem bil_axis_right (A : Mat d e) (x : X d) (j : Fin e) :
    A.bil x (axis (X e) j) = A.tp.mv x j := by
  rw [← tp_bil, bil_axis_left]

@[simp] theorem bil_axis_axis (A : Mat d e) (i : Fin d) (j : Fin e) :
    A.bil (axis (X d) i) (axis (X e) j) = A i j := by
  rw [bil_axis_left, mv_axis_apply]

theorem ext_mv {A B : Mat d e} (h : ∀ x, A.mv x = B.mv x) : A = B := by
  funext i j
  rw [← mv_axis_apply A, h, mv_axis_apply]

theorem ext_bil {A B : Mat d e} (h : ∀ x y, A.bil x y = B.bil x y) : A = B := by
  funext i j
  rw [← bil_axis_axis A, h, bil_axis_axis]

theorem symm_iff_tp {A : Mat d} : A.Symm ↔ A.tp = A :=
  ⟨fun h => funext fun i => funext fun j => h j i,
    fun h i j => congrFun (congrFun h j) i⟩

namespace Symm

variable {A B : Mat d}

theorem tp_eq (h : A.Symm) : A.tp = A := symm_iff_tp.mp h

theorem bil (h : A.Symm) (x y : X d) : A.bil x y = A.bil y x := by
  rw [← tp_bil, h.tp_eq]

theorem of_bil (h : ∀ x y, A.bil x y = A.bil y x) : A.Symm :=
  symm_iff_tp.mpr (ext_bil fun x y => (tp_bil ..).trans (h y x))

@[simp] theorem one : Symm (Mat.one d) := symm_iff_tp.mpr tp_one

@[simp] theorem zero : Symm (0 : Mat d) := symm_iff_tp.mpr rfl

theorem add (h : A.Symm) (k : B.Symm) : Symm (A + B) :=
  fun i j => congrArg₂ (· + ·) (h i j) (k i j)

theorem neg (h : A.Symm) : Symm (-A) := fun i j => congrArg Neg.neg (h i j)

theorem sub (h : A.Symm) (k : B.Symm) : Symm (A - B) :=
  fun i j => congrArg₂ (· - ·) (h i j) (k i j)

theorem smul (h : A.Symm) (a : ℝ) : Symm (a • A) :=
  fun i j => congrArg (a • ·) (h i j)

end Symm

/-! ## Determinants and inverses -/

@[simp] theorem det_one : (one d).det = 1 := by
  simp only [det, toMatrix_one, Matrix.det_one]

@[simp] theorem det_tp (A : Mat d) : A.tp.det = A.det :=
  Matrix.det_transpose A.toMatrix

@[simp] theorem det_mm (A B : Mat d) : (A.mm B).det = A.det * B.det :=
  Matrix.det_mul A.toMatrix B.toMatrix

@[simp] theorem det_smul (a : ℝ) (A : Mat d) :
    det (a • A) = a ^ d * A.det := by
  simp only [det, toMatrix_smul, Matrix.det_smul, Fintype.card_fin]

@[simp] theorem det_inv (A : Mat d) : A.inv.det = A.det⁻¹ :=
  (Matrix.det_nonsing_inv A.toMatrix).trans (Ring.inverse_eq_inv _)

@[simp] theorem inv_one : (one d).inv = one d :=
  toMatrix_injective (by simp only [toMatrix_inv, toMatrix_one, _root_.inv_one])

@[simp] theorem inv_mm (A B : Mat d) : (A.mm B).inv = B.inv.mm A.inv :=
  Matrix.mul_inv_rev A.toMatrix B.toMatrix

@[simp] theorem tp_inv (A : Mat d) : A.inv.tp = A.tp.inv :=
  Matrix.transpose_nonsing_inv A.toMatrix

theorem inv_inv {A : Mat d} (h : A.det ≠ 0) : A.inv.inv = A :=
  Matrix.nonsing_inv_nonsing_inv A.toMatrix (isUnit_iff_ne_zero.mpr h)

theorem Symm.inv {A : Mat d} (h : A.Symm) : A.inv.Symm :=
  symm_iff_tp.mpr (by rw [tp_inv, h.tp_eq])

theorem mm_inv {A : Mat d} (h : A.det ≠ 0) : A.mm A.inv = one d :=
  Matrix.mul_nonsing_inv A.toMatrix (isUnit_iff_ne_zero.mpr h)

theorem inv_mm_self {A : Mat d} (h : A.det ≠ 0) : A.inv.mm A = one d :=
  Matrix.nonsing_inv_mul A.toMatrix (isUnit_iff_ne_zero.mpr h)

theorem inv_eq_left_inv {A B : Mat d} (h : B.mm A = one d) : A.inv = B :=
  Matrix.inv_eq_left_inv (A := A.toMatrix) (B := B.toMatrix) h

theorem inv_eq_right_inv {A B : Mat d} (h : A.mm B = one d) : A.inv = B :=
  Matrix.inv_eq_right_inv (A := A.toMatrix) (B := B.toMatrix) h

@[simp] theorem inv_zero : inv (0 : Mat d) = 0 :=
  toMatrix_injective (by simp)

@[simp] theorem inv_smul (a : ℝ) (A : Mat d) :
    inv (a • A) = a⁻¹ • A.inv := by
  by_cases h : a = 0
  · simp only [h, zero_smul, inv_zero, _root_.inv_zero]
  have hx : inv (a • one d) = a⁻¹ • one d :=
    inv_eq_left_inv (by rw [smul_mm, mm_smul, smul_smul, inv_mul_cancel₀ h, one_smul, one_mm])
  have hy : a • A = mm (a • one d) A := by rw [smul_mm, one_mm]
  rw [hy, inv_mm, hx, mm_smul, mm_one]

theorem mm_inv_sum {A : Mat d} (h : A.det ≠ 0) (i j : Fin d) :
    ∑ k, A i k * A.inv k j = if i = j then 1 else 0 :=
  congrFun (congrFun (mm_inv h) i) j

theorem inv_mm_sum {A : Mat d} (h : A.det ≠ 0) (i j : Fin d) :
    ∑ k, A.inv i k * A k j = if i = j then 1 else 0 :=
  congrFun (congrFun (inv_mm_self h) i) j

theorem mv_inv_mv {A : Mat d} (h : A.det ≠ 0) (x : X d) :
    A.mv (A.inv.mv x) = x := by
  rw [← mm_mv, mm_inv h, one_mv]

theorem inv_mv_mv {A : Mat d} (h : A.det ≠ 0) (x : X d) :
    A.inv.mv (A.mv x) = x := by
  rw [← mm_mv, inv_mm_self h, one_mv]

theorem det_ne_iff {A : Mat d} : A.det ≠ 0 ↔ Function.Injective A.mv := by
  change A.toMatrix.det ≠ 0 ↔ Function.Injective (A.toMatrix.mulVec)
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem mv_injective {A : Mat d} (h : A.det ≠ 0) : Function.Injective A.mv :=
  det_ne_iff.mp h

theorem mv_surjective {A : Mat d} (h : A.det ≠ 0) : Function.Surjective A.mv :=
  fun x => ⟨_, mv_inv_mv h x⟩

theorem det_ne_of_ker {A : Mat d} (h : ∀ x, A.mv x = 0 → x = 0) : A.det ≠ 0 :=
  det_ne_iff.mpr (fun x y hxy => sub_eq_zero.mp (h (x - y) (by rw [mv_sub, hxy, sub_self])))

theorem det_ne_of_left_inv {A B : Mat d} (h : B.mm A = one d) : A.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (A := A.toMatrix) (B := B.toMatrix) h

theorem det_ne_of_right_inv {A B : Mat d} (h : A.mm B = one d) : A.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse (A := A.toMatrix) (B := B.toMatrix) h

/-! ## Pullbacks -/

theorem pull_mm (g : Mat d) (A : Mat d e) (B : Mat e f) :
    g.pull (A.mm B) = (g.pull A).pull B := by
  simp only [pull, tp_mm, mm_assoc]

@[simp] theorem pull_one (g : Mat d) : g.pull (one d) = g := by
  rw [pull, tp_one, one_mm, mm_one]

theorem pull_inv_cancel (g : Mat d) {A : Mat d} (h : A.det ≠ 0) :
    (g.pull A).pull A.inv = g := by
  rw [← pull_mm, mm_inv h, pull_one]

theorem inv_pull_cancel (g : Mat d) {A : Mat d} (h : A.det ≠ 0) :
    (g.pull A.inv).pull A = g := by
  rw [← pull_mm, inv_mm_self h, pull_one]

theorem pull_injective {A : Mat d} (h : A.det ≠ 0) :
    Function.Injective (fun g : Mat d => g.pull A) :=
  Function.LeftInverse.injective (g := fun g => g.pull A.inv) (fun _ => pull_inv_cancel _ h)

@[simp] theorem pull_bil (g : Mat d) (A : Mat d e) (x y : X e) :
    (g.pull A).bil x y = g.bil (A.mv x) (A.mv y) := by
  rw [pull, bil_eq_dot, mm_mv, mm_mv, dot_tp_mv, dotProduct_comm, bil_eq_dot]

@[simp] theorem tp_pull (g : Mat d) (A : Mat d e) :
    (g.pull A).tp = g.tp.pull A := by
  simp only [pull, tp_mm, tp_tp, mm_assoc]

theorem Symm.pull {g : Mat d} (h : g.Symm) (A : Mat d e) : (g.pull A).Symm :=
  symm_iff_tp.mpr (by rw [tp_pull, h.tp_eq])

@[simp] theorem inv_pull (g A : Mat d) :
    (g.pull A).inv = g.inv.pull A.inv.tp := by
  simp only [pull, inv_mm, mm_assoc, tp_tp, tp_inv]

/-- Raising a pulled-back covector. -/
theorem inv_pull_mv (g : Mat d) {A : Mat d} (h : A.det ≠ 0) (p : X d) :
    (g.pull A).inv.mv (A.tp.mv p) = A.inv.mv (g.inv.mv p) := by
  have ht : A.tp.det ≠ 0 := by rwa [det_tp]
  rw [inv_pull, pull, tp_tp, mm_mv, mm_mv, tp_inv, inv_mv_mv ht]

theorem mv_inv_pull_mv (g : Mat d) {A : Mat d} (h : A.det ≠ 0) (p : X d) :
    A.mv ((g.pull A).inv.mv (A.tp.mv p)) = g.inv.mv p := by
  rw [inv_pull_mv _ h, mv_inv_mv h]

theorem inv_pull_bil (g : Mat d) {A : Mat d} (h : A.det ≠ 0) (p q : X d) :
    (g.pull A).inv.bil (A.tp.mv p) (A.tp.mv q) = g.inv.bil p q := by
  rw [bil_eq_dot, dotProduct_comm, dot_tp_mv, mv_inv_pull_mv _ h, bil_eq_dot]

@[simp] theorem det_pull (g A : Mat d) :
    (g.pull A).det = g.det * A.det ^ 2 := by
  rw [pull, det_mm, det_tp, det_mm, mul_left_comm, sq]

@[simp] theorem zero_pull (A : Mat d e) :
    pull 0 A = 0 := by
  simp only [pull, zero_mm, mm_zero]

@[simp] theorem add_pull (g h : Mat d) (A : Mat d e) :
    pull (g + h) A = g.pull A + h.pull A := by
  simp only [pull, add_mm, mm_add]

@[simp] theorem sub_pull (g h : Mat d) (A : Mat d e) :
    pull (g - h) A = g.pull A - h.pull A := by
  simp only [pull, sub_mm, mm_sub]

@[simp] theorem neg_pull (g : Mat d) (A : Mat d e) :
    pull (-g) A = -g.pull A := by
  simp only [pull, neg_mm, mm_neg]

@[simp] theorem smul_pull (a : ℝ) (g : Mat d) (A : Mat d e) :
    pull (a • g) A = a • g.pull A := by
  simp only [pull, smul_mm, mm_smul]

/-! ## Nondegenerate symmetric forms -/

namespace IsMetric

variable {g A : Mat d}

@[simp] theorem one : IsMetric (Mat.one d) :=
  ⟨Symm.one, by rw [det_one]; exact one_ne_zero⟩

theorem inv (h : g.IsMetric) : g.inv.IsMetric :=
  ⟨h.symm.inv, by rw [det_inv]; exact inv_ne_zero h.det⟩

theorem smul (h : g.IsMetric) {a : ℝ} (ha : a ≠ 0) : IsMetric (a • g) :=
  ⟨h.symm.smul _, by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ ha) h.det⟩

theorem pull (h : g.IsMetric) (ha : A.det ≠ 0) : (g.pull A).IsMetric :=
  ⟨h.symm.pull _, by rw [det_pull]; exact mul_ne_zero h.det (pow_ne_zero _ ha)⟩

theorem bil_inv_mv_right (h : g.IsMetric) (x y : X d) :
    g.bil x (g.inv.mv y) = x ⬝ᵥ y := by
  rw [bil_eq_dot, mv_inv_mv h.det]

theorem bil_inv_mv_left (h : g.IsMetric) (x y : X d) :
    g.bil (g.inv.mv x) y = x ⬝ᵥ y := by
  rw [h.symm.bil, h.bil_inv_mv_right, dotProduct_comm]

theorem bil_inv_mv (h : g.IsMetric) (x y : X d) :
    g.bil (g.inv.mv x) (g.inv.mv y) = g.inv.bil x y := by
  rw [h.bil_inv_mv_left, bil_eq_dot]

end IsMetric

/-! ## Positivity -/

variable {A B : Mat d}

theorem symm_iff_hermitian : A.Symm ↔ A.toMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, symm_iff_tp]
  exact Iff.rfl

theorem posDef_iff : A.PosDef ↔ A.toMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, ← symm_iff_hermitian]
  simp only [star_trivial, ← mv_eq_mulVec, ← bil_eq_dot]
  exact ⟨fun h => ⟨h.symm, fun x => h.pos x⟩, fun h => ⟨h.1, fun _ hx => h.2 hx⟩⟩

namespace PosDef

theorem toMatrix (h : A.PosDef) : A.toMatrix.PosDef := posDef_iff.mp h

theorem det_pos (h : A.PosDef) : 0 < A.det := h.toMatrix.det_pos

theorem det (h : A.PosDef) : A.det ≠ 0 := h.det_pos.ne'

theorem isMetric (h : A.PosDef) : A.IsMetric := ⟨h.symm, h.det⟩

@[simp] theorem one : (Mat.one d).PosDef := posDef_iff.mpr Matrix.PosDef.one

theorem nonneg (h : A.PosDef) (x : X d) : 0 ≤ A.bil x x := by
  by_cases hx : x = 0
  · rw [hx, bil_zero_left]
  · exact (h.pos x hx).le

theorem eq_zero (h : A.PosDef) {x : X d} (hx : A.bil x x ≤ 0) : x = 0 :=
  by_contra fun hn => (h.pos x hn).not_ge hx

theorem add (h : A.PosDef) (k : B.PosDef) : PosDef (A + B) :=
  posDef_iff.mpr (h.toMatrix.add k.toMatrix)

theorem inv (h : A.PosDef) : A.inv.PosDef := posDef_iff.mpr h.toMatrix.inv

theorem smul (h : A.PosDef) {a : ℝ} (ha : 0 < a) : PosDef (a • A) :=
  ⟨h.symm.smul _, fun x hx => by rw [smul_bil]; exact mul_pos ha (h.pos x hx)⟩

theorem pull_of_injective (h : A.PosDef) {M : Mat d e} (hm : Function.Injective M.mv) :
    (A.pull M).PosDef :=
  ⟨h.symm.pull _, fun x hx => by
    rw [pull_bil]; apply h.pos; rw [← mv_zero M]; exact hm.ne hx⟩

theorem pull (h : A.PosDef) (hb : B.det ≠ 0) : (A.pull B).PosDef :=
  h.pull_of_injective (mv_injective hb)

end PosDef

end Mat

/-! ## Linear maps and the Jacobian -/

namespace Mat

/-- The linear map corresponding to a matrix. -/
def clm (A : Mat d e) : X e →L[ℝ] X d :=
  LinearMap.toContinuousLinearMap {
    toFun := A.mv
    map_add' := A.mv_add
    map_smul' := A.mv_smul
  }

@[simp] theorem clm_apply (A : Mat d e) (x : X e) : A.clm x = A.mv x := rfl

/-- The matrix of a continuous linear map. -/
def ofCLM (L : X e →L[ℝ] X d) : Mat d e :=
  fun i j => L (axis (X e) j) i

@[simp] theorem ofCLM_clm (A : Mat d e) : ofCLM A.clm = A :=
  funext fun i => funext fun j => mv_axis_apply A j i

@[simp] theorem mv_ofCLM (L : X e →L[ℝ] X d) (x : X e) : (ofCLM L).mv x = L x :=
  LinearMap.toMatrix'_mulVec L.toLinearMap x

@[simp] theorem clm_ofCLM (L : X e →L[ℝ] X d) : (ofCLM L).clm = L :=
  ContinuousLinearMap.ext (mv_ofCLM L)

/-- The correspondence between matrices and continuous linear maps as
a continuous linear equivalence. -/
def clmEquiv : Mat d e ≃L[ℝ] (X e →L[ℝ] X d) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := clm, invFun := ofCLM
    left_inv := ofCLM_clm, right_inv := clm_ofCLM
    map_add' := fun A B => ContinuousLinearMap.ext (add_mv A B)
    map_smul' := fun a A => ContinuousLinearMap.ext (smul_mv a A)
  }

@[simp] theorem clmEquiv_apply (A : Mat d e) : clmEquiv A = A.clm := rfl

@[simp] theorem clmEquiv_symm_apply (L : X e →L[ℝ] X d) :
    clmEquiv.symm L = ofCLM L := rfl

/-- The linear equivalence corresponding to a nonsingular matrix. -/
def equiv (A : Mat d) (h : A.det ≠ 0) : X d ≃L[ℝ] X d where
  toLinearMap := A.clm
  invFun := A.inv.mv
  left_inv := inv_mv_mv h
  right_inv := mv_inv_mv h
  continuous_toFun := A.clm.continuous
  continuous_invFun := A.inv.clm.continuous

@[simp] theorem equiv_apply (A : Mat d) (h : A.det ≠ 0) (x : X d) :
    A.equiv h x = A.mv x := rfl

@[simp] theorem equiv_symm_apply (A : Mat d) (h : A.det ≠ 0) (x : X d) :
    (A.equiv h).symm x = A.inv.mv x := rfl

end Mat

theorem jac_apply (F : X d → X e) (x : X d) (i : Fin e) (j : Fin d) :
    jac F x i j = pd j F x i := rfl

theorem jac_eq (F : X d → X e) (x : X d) :
    jac F x = Mat.ofCLM (fderiv ℝ F x) := rfl

theorem jac_mv (F : X d → X e) (x v : X d) :
    (jac F x).mv v = fderiv ℝ F x v := Mat.mv_ofCLM _ _

theorem jac_clm (F : X d → X e) (x : X d) :
    (jac F x).clm = fderiv ℝ F x := Mat.clm_ofCLM _

theorem jac_det_ne_iff {F : X d → X d} {x : X d} :
    (jac F x).det ≠ 0 ↔ Function.Injective (fderiv ℝ F x) := by
  rw [← jac_clm]
  exact Mat.det_ne_iff

@[simp] theorem jac_id (x : X d) : jac id x = Mat.one d := by
  apply Mat.ext_mv
  intro v
  rw [jac_mv, fderiv_id, ContinuousLinearMap.id_apply, Mat.one_mv]

@[simp] theorem jac_mat (A : Mat d e) (x : X e) : jac A.mv x = A := by
  change jac A.clm x = _
  rw [jac_eq, A.clm.fderiv, Mat.ofCLM_clm]

theorem jac_comp {G : X e → X f} {F : X d → X e} {x : X d}
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x) :
    jac (G ∘ F) x = (jac G (F x)).mm (jac F x) := by
  apply Mat.ext_mv
  intro v
  rw [Mat.mm_mv, jac_mv, jac_mv, jac_mv, fderiv_comp x hG hF]
  rfl

theorem jac_congr {F G : X d → X e} {x : X d}
    (h : Filter.EventuallyEq (nhds x) F G) : jac F x = jac G x := by
  rw [jac_eq, jac_eq, h.fderiv_eq]

theorem jac_reg {k : ℕ∞} {F : X d → X e} {x : X d}
    (h : CAt (k + 1) F x) : CAt k (jac F) x :=
  Mat.clmEquiv.symm.comp_contDiffAt_iff.mpr (h.fderiv_right (by simp))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
