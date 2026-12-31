module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block

/-!
# Matrices in a pair of ports

`send s t A` writes a rectangular matrix in rows `t` and columns `s`. As
a displacement from identity for a pair of disjoint ports this gives a shear.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

namespace port
open Matrix

variable {R I J K L L' : Type}

/-- Ports (embeddings) with disjoint ranges. -/
def Apart (s : I ↪ K) (t : J ↪ K) := ∀ i j, s i ≠ t j

lemma Apart.symm {s : I ↪ K} {t : J ↪ K} (h : Apart s t) : Apart t s :=
  fun j i => (h i j).symm

/-- One-coordinate port. -/
def one (i : I) : Unit ↪ I := ⟨fun _ => i, fun {_ _} _ => rfl⟩

@[simp] lemma one_apply (i : I) (u) : one i u = i := rfl

@[simp] lemma one_trans (i : I) (s : I ↪ K) : (one i).trans s = one (s i) := rfl

@[simp] lemma apart_one_one (i j : I) : Apart (one i) (one j) ↔ i ≠ j :=
  ⟨fun h => h () (), fun h _ _ => h⟩

variable [Ring R] [DecidableEq K]

variable (R)

/-- Read from port. -/
def get (s : I ↪ K) : Matrix I K R := of fun i k => if s i = k then 1 else 0

/-- Write (pad with zeros). -/
def put (s : I ↪ K) : Matrix K I R := of fun k i => if s i = k then 1 else 0

variable {R}

@[simp] lemma get_apply (s : I ↪ K) (i k) :
    get R s i k = if s i = k then 1 else 0 := rfl

@[simp] lemma put_apply (s : I ↪ K) (k i) :
    put R s k i = if s i = k then 1 else 0 := rfl

section
variable [Fintype K]

@[simp] lemma get_mul (s : I ↪ K) (A : Matrix K J R) (i j) :
    (get R s * A) i j = A (s i) j := by simp [mul_apply]

@[simp] lemma mul_put (A : Matrix I K R) (s : J ↪ K) (i j) :
    (A * put R s) i j = A i (s j) := by simp [mul_apply]

@[simp] lemma get_mulVec (s : I ↪ K) (x : K → R) :
    get R s *ᵥ x = x ∘ s := by ext i; simp [mulVec, dotProduct]

@[simp] lemma get_trans [DecidableEq J] (s : I ↪ K) (t : K ↪ J) :
    get R (s.trans t) = get R s * get R t := by
  ext; rw [get_mul]; rfl

@[simp] lemma put_trans [DecidableEq J] (s : I ↪ K) (t : K ↪ J) :
    put R (s.trans t) = put R t * put R s := by
  ext; rw [mul_put]; rfl

@[simp] lemma get_put [DecidableEq I] (s : I ↪ K) :
    get R s * put R s = 1 := by
  ext i j; simp only [mul_put, get_apply, s.injective.eq_iff, Matrix.one_apply]

lemma Apart.get_put {s : I ↪ K} {t : J ↪ K} (h : Apart s t) :
    get R s * put R t = 0 := by
  ext; simp only [mul_put, get_apply, ite_eq_right (h _ _), zero_apply]

end

section
variable [Fintype I]

@[simp] lemma put_mulVec_at (s : I ↪ K) (x : I → R) (i) :
    (put R s *ᵥ x) (s i) = x i := by
  classical
  simp [mulVec, dotProduct]

lemma put_mulVec_off (s : I ↪ K) (x : I → R) (k) (h : ∀ i, s i ≠ k) :
    (put R s *ᵥ x) k = 0 := by simp [mulVec, dotProduct, h]

end

variable [Fintype I] [Fintype J]

/-- Matrix in port slots. -/
def send (s : I ↪ K) (t : J ↪ K) : Matrix J I R →+ Matrix K K R where
  toFun A := put R t * A * get R s
  map_zero' := by simp
  map_add' := by simp [Matrix.mul_add, Matrix.add_mul]

lemma send_eq (s : I ↪ K) (t : J ↪ K) (A : Matrix J I R) :
    send s t A = put R t * A * get R s := rfl

lemma map_send {S : Type} [Ring S] (f : R →+* S)
    (s : I ↪ K) (t : J ↪ K) (A : Matrix J I R) :
    (send s t A).map f = send s t (A.map f) := by
  have hg : (get R s).map f = get S s := by ext; simp
  have hp : (put R t).map f = put S t := by ext; simp
  rw [send_eq, send_eq, Matrix.map_mul, Matrix.map_mul, hg, hp]

lemma send_mulVec [Fintype K] (s : I ↪ K) (t : J ↪ K)
    (A : Matrix J I R) (x : K → R) :
    send s t A *ᵥ x = put R t *ᵥ (A *ᵥ (x ∘ s)) := by
  simp only [send_eq, ←mulVec_mulVec, get_mulVec]

lemma send_col [DecidableEq I] (s : I ↪ K) (t : J ↪ K)
    [Fintype L] (i : L ↪ I) (A : Matrix J L R) :
    send s t (A * get R i) = send (i.trans s) t A := by
  simp only [send_eq, get_trans, Matrix.mul_assoc]

lemma send_row [DecidableEq J] (s : I ↪ K) (t : J ↪ K)
    [Fintype L] (j : L ↪ J) (A : Matrix L I R) :
    send s t (put R j * A) = send s (j.trans t) A := by
  simp only [send_eq, put_trans, Matrix.mul_assoc]

variable [Fintype K]

lemma send_mul_send [Fintype L] (s : I ↪ K) (t : J ↪ K) (u : L ↪ K)
    (B : Matrix L J R) (A : Matrix J I R) :
    send t u B * send s t A = send s u (B * A) := by
  classical
  simp only [send_eq, Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (get R _), get_put, Matrix.one_mul]

lemma Apart.send_mul_send {s : I ↪ K} {t : J ↪ K} (h : Apart s t)
    [Fintype L] [Fintype L'] (u : L ↪ K) (v : L' ↪ K)
    (B : Matrix L I R) (A : Matrix J L' R) :
    send s u B * send v t A = 0 := by
  simp only [send_eq, Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (get R _), h.get_put]
  simp

lemma Apart.one_mul {s : I ↪ K} {t : J ↪ K} (h : Apart s t)
    (A B : Matrix J I R) :
    (1 + send s t A) * (1 + send s t B) = 1 + send s t (A+B) := by
  rw [mul_add, add_mul _ _ (send s t B), h.send_mul_send, map_add,
    mul_one, Matrix.one_mul, add_zero, add_assoc]

/-- The shear in port slots. -/
def shear {s : I ↪ K} {t : J ↪ K} (h : Apart s t) (A : Matrix J I R) :
    (Matrix K K R)ˣ where
  val := 1 + send s t A
  inv := 1 + send s t (-A)
  val_inv := by rw [h.one_mul]; simp
  inv_val := by rw [h.one_mul]; simp

variable {s : I ↪ K} {t : J ↪ K} (h : Apart s t)

lemma val_shear (A : Matrix J I R) : (shear h A).val = 1 + send s t A := rfl

lemma shear_zero : shear (R := R) h 0 = 1 := Units.ext <| by simp [val_shear]

lemma shear_add (A B : Matrix J I R) : shear h (A+B) = shear h A * shear h B :=
  Units.ext (h.one_mul A B).symm

lemma shear_neg (A : Matrix J I R) : shear h (-A) = (shear h A)⁻¹ := Units.ext rfl

lemma map_val_shear {S : Type} [Ring S] (f : R →+* S) (A : Matrix J I R) :
    (shear h A).val.map f = (shear h (A.map f)).val := by
  rw [val_shear, val_shear, Matrix.map_add, Matrix.map_one, map_send] <;> simp

lemma sum_diag_port : ∑ i : K, put R (one i) * get R (one i) = 1 := by
  ext; simp [sum_apply, mul_apply, Matrix.one_apply, eq_comm]

end port

end OAI.NumberTheory.Langlands.BlochKato.Cal
