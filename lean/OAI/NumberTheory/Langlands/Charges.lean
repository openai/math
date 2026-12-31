module

public import OAI.NumberTheory.Langlands.CutTilt
import Mathlib.Tactic.Linarith

/-!
# Charging for the part outside a reference cut

Negative-gap convention for cut tilts, as used for the interpolation
kernels. Differs from bonus convention by a flat degree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped NNReal

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

def outsideCut (a : L) : Degree L := cut a + flat (-1)

@[simp] theorem outsideCut_apply (a x : L) :
    outsideCut a x = ↑(-gap x a) := by
  rw [outsideCut, add_apply, cut_apply, flat_apply, ← EReal.coe_add, gap]
  congr 1
  ring

def penalize (D : Degree L) (a : L) (c : ℝ≥0) : Degree L :=
  D + c • outsideCut a

theorem penalize_apply (D : Degree L) (a : L) (c : ℝ≥0) (x : L) :
    D.penalize a c x = D x + ↑(-(c * gap x a)) := by
  rw [penalize, add_apply, smul_apply, outsideCut_apply, ← EReal.coe_mul, mul_neg]

end Degree

namespace CutTilt

variable {L M : Type*} (J K : CutTilt L)

/-- Total of the tilt coefficients. -/
def weightSum : ℝ := (J.map fun p => (p.1 : ℝ)).sum

@[simp] theorem weightSum_nil : weightSum ([] : CutTilt L) = 0 := rfl
@[simp] theorem weightSum_cons (p : ℝ≥0 × L) :
    weightSum (p :: J) = p.1 + J.weightSum := by simp [weightSum]
@[simp] theorem weightSum_append :
    weightSum (J ++ K) = J.weightSum + K.weightSum := by simp [weightSum]

@[simp] theorem weightSum_refMap (f : L → M) :
    (J.refMap f).weightSum = J.weightSum := by
  induction J <;> simp [*]

theorem weightSum_nonneg : 0 ≤ J.weightSum := by
  induction J with
  | nil => exact le_rfl
  | cons p _ ih =>
    rw [weightSum_cons]
    exact add_nonneg p.1.2 ih

section

variable [Lattice L] [Ranked L]

/-- Amount charged, nonnegative. -/
def charge (x : L) : ℝ :=
  (J.map fun p => p.1 * gap x p.2).sum

@[simp] theorem charge_nil (x : L) : charge [] x = 0 := rfl
@[simp] theorem charge_cons (p : ℝ≥0 × L) (x : L) :
    charge (p :: J) x = p.1 * gap x p.2 + J.charge x := by simp [charge]
@[simp] theorem charge_append (x : L) :
    charge (J ++ K) x = J.charge x + K.charge x := by simp [charge]

theorem charge_eq (x : L) : J.charge x = J.weightSum * rk x - J.bonus x := by
  induction J with
  | nil => simp
  | cons _ _ ih =>
    rw [charge_cons, bonus_cons, weightSum_cons, ih, gap]
    ring

theorem charge_nonneg (x : L) : 0 ≤ J.charge x := by
  induction J with
  | nil => exact le_rfl
  | cons p _ ih =>
    rw [charge_cons]
    exact add_nonneg (mul_nonneg p.1.2 (gap_nonneg ..)) ih

theorem charge_sub_le (x y : L) :
    J.charge x - J.charge y ≤ J.weightSum * gap x y := by
  induction J with
  | nil => simp
  | cons p _ ih =>
    rw [charge_cons, charge_cons, weightSum_cons]
    linarith only [ih, mul_le_mul_of_nonneg_left (gap_triangle x y p.2) (NNReal.coe_nonneg p.1)]
end

variable [CompleteLattice L] [Ranked L] [CutOK L]

/-- Negative total charge as a degree. -/
def charges : Degree L := J.degree + Degree.flat (-J.weightSum)

theorem charges_apply (x : L) :
    J.charges x = ↑(-J.charge x) := by
  rw [charges, Degree.add_apply, degree_apply, Degree.flat_apply,
    ← EReal.coe_add, charge_eq]
  congr 1
  ring

@[simp] theorem charges_nil : charges ([] : CutTilt L) = 0 := by
  ext
  simp [charges_apply]

@[simp] theorem charges_cons (p : ℝ≥0 × L) :
    charges (p :: J) = p.1 • Degree.outsideCut p.2 + J.charges := by
  ext
  rw [Degree.add_apply, Degree.smul_apply, Degree.outsideCut_apply, charges_apply,
    charges_apply, ← EReal.coe_mul, ← EReal.coe_add, charge_cons, neg_add, mul_neg]

@[simp] theorem charges_append :
    charges (J ++ K) = J.charges + K.charges := by
  ext
  rw [Degree.add_apply, charges_apply, charges_apply, charges_apply,
    ← EReal.coe_add, charge_append, neg_add]

end CutTilt
namespace CutTilt

variable {L M : Type*} (J K : CutTilt L)

def rescale (c : ℝ≥0) : CutTilt L :=
  J.map fun p => (c * p.1, p.2)

@[simp] theorem rescale_nil (c : ℝ≥0) :
    rescale ([] : CutTilt L) c = [] := rfl
@[simp] theorem rescale_cons (p : ℝ≥0 × L) (c : ℝ≥0) :
    rescale (p :: J) c = (c*p.1,p.2) :: J.rescale c := rfl
@[simp] theorem rescale_append (c : ℝ≥0) :
    rescale (J ++ K) c = J.rescale c ++ K.rescale c := List.map_append

theorem refMap_rescale (c : ℝ≥0) (f : L → M) :
    (J.rescale c).refMap f = (J.refMap f).rescale c := by
  induction J <;> simp [*]

@[simp] theorem uses_rescale (c : ℝ≥0) (p : L → Prop) :
    (J.rescale c).Uses p ↔ J.Uses p := by
  induction J <;> simp [*]

@[simp] theorem weightSum_rescale (c : ℝ≥0) :
    (J.rescale c).weightSum = c * J.weightSum := by
  induction J <;> simp [*, mul_add]

@[simp] theorem charge_rescale [Lattice L] [Ranked L] (c : ℝ≥0) (x : L) :
    (J.rescale c).charge x = c * J.charge x := by
  induction J <;> simp [*, mul_assoc, mul_add]

variable [CompleteLattice L] [Ranked L] [CutOK L]

@[simp] theorem charges_rescale (c : ℝ≥0) :
    (J.rescale c).charges = c • J.charges := by
  induction J <;> simp [*, mul_smul, smul_add]

@[simp] theorem degree_rescale (c : ℝ≥0) :
    (J.rescale c).degree = c • J.degree := by
  induction J <;> simp [*, mul_smul, smul_add]

end CutTilt
end OAI.NumberTheory.Langlands
