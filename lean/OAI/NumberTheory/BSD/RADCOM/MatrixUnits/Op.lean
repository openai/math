module

public import OAI.NumberTheory.BSD.RADCOM.MatrixUnits
public import Mathlib.Data.Matrix.Basis

/-!
# The matrix-ring action

`MatrixUnits.act` extends the action of matrix units to square matrices with entries
in a commuting algebra.
-/

@[expose] public section

open Matrix

namespace OAI.NumberTheory.BSD.RADCOM.MatrixUnits

variable (I R : Type*) [Fintype I] [Semiring R]

@[simps]
def std [DecidableEq I] : MatrixUnits I (Matrix I I R) where
  e i j := Matrix.single i j 1
  mul_same i j k := by rw [single_mul_single_same, one_mul]
  mul_ne _ _ _ _ h := single_mul_single_of_ne _ _ _ _ h _
  sum := sum_single_one

variable {I R}
variable (m : MatrixUnits I R)

/-- The basic additive operation. -/
def op : Matrix I I R →+ R where
  toFun A := ∑ i, ∑ j, A i j * m.e i j
  map_zero' := by simp
  map_add' A B := by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma op_apply (A : Matrix I I R) : m.op A = ∑ i, ∑ j, A i j * m.e i j := rfl

lemma op_mul_e (A : Matrix I I R) (i j : I) :
    m.op A * m.e i j = ∑ k, A k i * m.e k j := by
  classical
  simp [op_apply, Finset.sum_mul, mul_assoc, m.mul, mul_ite]

lemma e_mul_op (A : Matrix I I R) (hc : ∀ i j k l, Commute (m.e i j) (A k l)) (i j : I) :
    m.e i j * m.op A = ∑ k, A j k * m.e i k := by
  classical
  rw [op_apply, Finset.sum_comm]
  simp [Finset.mul_sum, fun k l => (hc i j k l).left_comm, m.mul, mul_ite]

lemma e_mul_op_mul_e (A : Matrix I I R)
    (hc : ∀ i j k l, Commute (m.e i j) (A k l)) (i j k l : I) :
    m.e i j * m.op A * m.e k l = A j k * m.e i l := by
  classical
  rw [m.e_mul_op A hc]
  simp [Finset.sum_mul, mul_assoc, m.mul, mul_ite]

lemma entry_from_op (A : Matrix I I R)
    (hc : ∀ i j k l, Commute (m.e i j) (A k l)) (j k : I) :
    ∑ i, m.e i j * m.op A * m.e k i = A j k := by
  simp only [m.e_mul_op_mul_e A hc, ← Finset.mul_sum, m.sum, mul_one]

lemma op_mul (A B : Matrix I I R) (hc : ∀ i j k l, Commute (m.e i j) (B k l)) :
    m.op (A * B) = m.op A * m.op B := by
  rw [m.op_apply (A * B), m.op_apply A]
  simp only [Finset.sum_mul, Matrix.mul_apply, mul_assoc, m.e_mul_op B hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma commute_op (A : Matrix I I R) {x : R} (he : ∀ i j, Commute x (m.e i j))
    (hc : ∀ i j, Commute x (A i j)) : Commute x (m.op A) := by
  refine Commute.sum_right _ _ _ ?_
  intro i _
  refine Commute.sum_right _ _ _ ?_
  exact fun j _ => (hc i j).mul_right (he i j)

variable [DecidableEq I]

@[simp]
lemma op_single (i j : I) (x : R) :
    m.op (Matrix.single i j x) = x * m.e i j := by
  rw [op_apply, Finset.sum_eq_single i]
  · simp [single_apply, ite_mul]
  · intro k _ h
    simp [Ne.symm h]
  · simp

lemma op_diagonal (f : I → R) :
    m.op (diagonal f) = ∑ i, f i * m.e i i := by
  simp [op_apply, diagonal_apply, ite_mul]

@[simp]
lemma op_scalar (x : R) :
    m.op (scalar I x) = x := by
  rw [scalar_apply, op_diagonal, ← Finset.mul_sum, m.sum, mul_one]

@[simp]
lemma op_one : m.op 1 = 1 := by simpa only [map_one] using m.op_scalar 1

variable {k S : Type*} [CommSemiring k] [Semiring S] [Algebra k R] [Algebra k S]
variable (B : S →ₐ[k] R)

def act (hc : ∀ i j s, Commute (m.e i j) (B s)) :
    Matrix I I S →ₐ[k] R where
  toFun A := m.op (A.map B)
  map_one' := by rw [Matrix.map_one, m.op_one] <;> simp
  map_zero' := by rw [Matrix.map_zero, map_zero]; exact map_zero B
  map_add' _ _ := by rw [Matrix.map_add, map_add]; exact map_add B
  map_mul' _ _ := by rw [Matrix.map_mul]; exact m.op_mul _ _ (fun _ _ _ _ => hc ..)
  commutes' x := by
    have e : (algebraMap k (Matrix I I S) x).map B = scalar I (algebraMap k R x) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, scalar_apply, diagonal_apply, apply_ite B]
    rw [e, m.op_scalar]

variable (hc : ∀ i j s, Commute (m.e i j) (B s))

lemma act_apply (A : Matrix I I S) :
    m.act B hc A = ∑ i, ∑ j, B (A i j) * m.e i j := rfl

lemma act_eq (A : Matrix I I S) :
    m.act B hc A = m.op (A.map B) := rfl

@[simp]
lemma act_single (i j : I) (x : S) :
    m.act B hc (Matrix.single i j x) = B x * m.e i j := by
  have h : (Matrix.single i j x).map B = Matrix.single i j (B x) := by
    ext
    simp [single_apply, apply_ite B]
  rw [m.act_eq, h, m.op_single]

lemma act_diagonal (f : I → S) :
    m.act B hc (diagonal f) = ∑ i, B (f i) * m.e i i := by
  simp [act_apply, diagonal_apply, apply_ite B, ite_mul]

@[simp]
lemma act_scalar (x : S) :
    m.act B hc (scalar I x) = B x := by
  rw [scalar_apply, act_diagonal, ← Finset.mul_sum, m.sum, mul_one]

lemma act_mul_e (A : Matrix I I S) (i j : I) :
    m.act B hc A * m.e i j = ∑ k, B (A k i) * m.e k j :=
  m.op_mul_e (A.map B) i j

lemma e_mul_act (A : Matrix I I S) (i j : I) :
    m.e i j * m.act B hc A = ∑ k, B (A j k) * m.e i k :=
  m.e_mul_op (A.map B) (fun _ _ _ _ => hc ..) i j

lemma e_mul_act_mul_e (A : Matrix I I S) (i j k l : I) :
    m.e i j * m.act B hc A * m.e k l = B (A j k) * m.e i l :=
  m.e_mul_op_mul_e (A.map B) (fun _ _ _ _ => hc ..) i j k l

lemma entry_from_act (A : Matrix I I S) (j k : I) :
    ∑ i, m.e i j * m.act B hc A * m.e k i = B (A j k) :=
  m.entry_from_op (A.map B) (fun _ _ _ _ => hc ..) j k

lemma act_injective (hb : Function.Injective B) :
    Function.Injective (m.act B hc) := by
  intro A D h
  ext i j
  apply hb
  rw [← m.entry_from_act B hc A, ← m.entry_from_act B hc D, h]

lemma commute_act (A : Matrix I I S) {x : R} (he : ∀ i j, Commute x (m.e i j))
    (h : ∀ i j, Commute x (B (A i j))) : Commute x (m.act B hc A) :=
  m.commute_op (A.map B) he h

end OAI.NumberTheory.BSD.RADCOM.MatrixUnits
