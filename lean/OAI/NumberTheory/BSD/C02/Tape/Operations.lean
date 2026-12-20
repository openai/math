module
public import OAI.NumberTheory.BSD.C02.Tape.Table
public import OAI.NumberTheory.HeckeWeil.EN.Value
import OAI.NumberTheory.HeckeWeil.EN.Tiny
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Table operations
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Tbl

open Classical

variable {s : Scale} {X Y Z W : Coord s} {R : Type}

section
variable [Semiring R]

@[simp] lemma ident_mul (a : Tbl X Y R) : (ident X R).mul a = a := by
  funext n; simp

@[simp] lemma mul_ident (a : Tbl X Y R) : a.mul (ident Y R) = a := by
  funext n; simp

@[simp] lemma zero_mul (b : Tbl Y Z R) : (0 : Tbl X Y R).mul b = 0 := by
  funext n; simp

@[simp] lemma mul_zero (a : Tbl X Y R) : a.mul (0 : Tbl Y Z R) = 0 := by
  funext n; simp

lemma mul_assoc (a : Tbl X Y R) (b : Tbl Y Z R) (c : Tbl Z W R) :
    (a.mul b).mul c = a.mul (b.mul c) := by
  funext n; simp [Matrix.mul_assoc]

lemma add_mul (a b : Tbl X Y R) (c : Tbl Y Z R) :
    mul (a + b) c = a.mul c + b.mul c := by
  funext n; simp [Matrix.add_mul]

lemma mul_add (a : Tbl X Y R) (b c : Tbl Y Z R) :
    a.mul (b + c) = a.mul b + a.mul c := by
  funext n; simp [Matrix.mul_add]

end

section
variable [Ring R]

@[simp] lemma neg_mul (a : Tbl X Y R) (b : Tbl Y Z R) : mul (-a) b = -(a.mul b) := by
  funext n; simp

@[simp] lemma mul_neg (a : Tbl X Y R) (b : Tbl Y Z R) : a.mul (-b) = -(a.mul b) := by
  funext n; simp

lemma sub_mul (a b : Tbl X Y R) (c : Tbl Y Z R) :
    mul (a - b) c = a.mul c - b.mul c := by simp [sub_eq_add_neg, add_mul]

lemma mul_sub (a : Tbl X Y R) (b c : Tbl Y Z R) :
    a.mul (b - c) = a.mul b - a.mul c := by simp [sub_eq_add_neg, mul_add]

end

section Blocks

def fromRows (a : Tbl X Z R) (b : Tbl Y Z R) : Tbl (X.sum Y) Z R :=
  fun n => (a n).fromRows (b n)

def fromCols (a : Tbl X Y R) (b : Tbl X Z R) : Tbl X (Y.sum Z) R :=
  fun n => (a n).fromCols (b n)

def transp (a : Tbl X Y R) : Tbl Y X R :=
  fun n => (a n).transpose

def submatrix (a : Tbl X Y R) (r : ∀ n, Z n → X n) (c : ∀ n, W n → Y n) : Tbl Z W R :=
  fun n => (a n).submatrix (r n) (c n)

@[simp] lemma fromRows_apply (a : Tbl X Z R) (b : Tbl Y Z R) (n : ℕ+) :
    a.fromRows b n = (a n).fromRows (b n) := rfl

@[simp] lemma fromCols_apply (a : Tbl X Y R) (b : Tbl X Z R) (n : ℕ+) :
    a.fromCols b n = (a n).fromCols (b n) := rfl

@[simp] lemma transp_apply (a : Tbl X Y R) (n : ℕ+) : a.transp n = (a n).transpose := rfl

@[simp] lemma submatrix_apply (a : Tbl X Y R) (r : ∀ n, Z n → X n) (c : ∀ n, W n → Y n) (n : ℕ+) :
    a.submatrix r c n = (a n).submatrix (r n) (c n) := rfl

section
variable (X Y R) [Zero R] [One R]

def inl : Tbl X (X.sum Y) R := fromCols (ident X R) 0
def inr : Tbl Y (X.sum Y) R := fromCols 0 (ident Y R)
def fst : Tbl (X.sum Y) X R := fromRows (ident X R) 0
def snd : Tbl (X.sum Y) Y R := fromRows 0 (ident Y R)

lemma fromRows_ident :
    fromRows (inl X Y R) (inr X Y R) = ident (X.sum Y) R := by
  ext n i j
  cases i <;> cases j <;> simp [inl, inr, Matrix.one_apply]

lemma fromCols_ident :
    fromCols (fst X Y R) (snd X Y R) = ident (X.sum Y) R := by
  ext n i j
  cases i <;> cases j <;> simp [fst, snd, Matrix.one_apply]

end

variable [Semiring R]

lemma fromRows_mul (a : Tbl X Z R) (b : Tbl Y Z R) (c : Tbl Z W R) :
    (a.fromRows b).mul c = fromRows (a.mul c) (b.mul c) := by
  funext n
  exact Matrix.fromRows_mul _ _ _

lemma mul_fromCols (a : Tbl X Y R) (b : Tbl Y Z R) (c : Tbl Y W R) :
    a.mul (b.fromCols c) = fromCols (a.mul b) (a.mul c) := by
  funext n
  exact Matrix.mul_fromCols _ _ _

lemma fromCols_mul_fromRows (a : Tbl X Y R) (b : Tbl X Z R)
    (c : Tbl Y W R) (d : Tbl Z W R) :
    (a.fromCols b).mul (c.fromRows d) = a.mul c + b.mul d := by
  funext n
  exact Matrix.fromCols_mul_fromRows _ _ _ _

@[simp] lemma inl_mul_fromRows (a : Tbl X Z R) (b : Tbl Y Z R) :
    (inl X Y R).mul (a.fromRows b) = a := by
  simp [inl, fromCols_mul_fromRows]

@[simp] lemma inr_mul_fromRows (a : Tbl X Z R) (b : Tbl Y Z R) :
    (inr X Y R).mul (a.fromRows b) = b := by
  simp [inr, fromCols_mul_fromRows]

@[simp] lemma fromCols_mul_fst (a : Tbl X Y R) (b : Tbl X Z R) :
    (a.fromCols b).mul (fst Y Z R) = a := by
  simp [fst, fromCols_mul_fromRows]

@[simp] lemma fromCols_mul_snd (a : Tbl X Y R) (b : Tbl X Z R) :
    (a.fromCols b).mul (snd Y Z R) = b := by
  simp [snd, fromCols_mul_fromRows]

variable (X Y R)

@[simp] lemma inl_mul_fst :
    (inl X Y R).mul (fst X Y R) = ident X R :=
  inl_mul_fromRows _ _

@[simp] lemma inl_mul_snd :
    (inl X Y R).mul (snd X Y R) = 0 :=
  inl_mul_fromRows _ _

@[simp] lemma inr_mul_fst :
    (inr X Y R).mul (fst X Y R) = 0 :=
  inr_mul_fromRows _ _

@[simp] lemma inr_mul_snd :
    (inr X Y R).mul (snd X Y R) = ident Y R :=
  inr_mul_fromRows _ _

lemma fstInl_add_sndInr :
    (fst X Y R).mul (inl X Y R) + (snd X Y R).mul (inr X Y R) = ident _ R := by
  rw [← fromCols_mul_fromRows, fromCols_ident, fromRows_ident, ident_mul]

end Blocks

section
variable (R) [Ring R]

lemma over_mul (a : Tbl X Y ℤ) (b : Tbl Y Z ℤ) :
    (a.mul b).over R = (a.over R).mul (b.over R) := by
  ext
  simp [Matrix.mul_apply]

lemma over_ident (X : Coord s) :
    (ident X ℤ).over R = ident X R := by
  ext n i j
  by_cases h : i = j <;> simp [h]

lemma over_add (a b : Tbl X Y ℤ) :
    over R (a + b) = a.over R + b.over R := by
  ext
  simp

lemma over_neg (a : Tbl X Y ℤ) :
    over R (-a) = -(a.over R) := by
  ext
  simp

lemma over_zero (X Y : Coord s) :
    over R (0 : Tbl X Y ℤ) = 0 := by
  ext
  simp

lemma over_sub (a b : Tbl X Y ℤ) :
    over R (a - b) = a.over R - b.over R := by
  simp [sub_eq_add_neg, over_add, over_neg]

end

open HeckeWeil.Ent

lemma dmap_mul (a : Tbl X Y ℤ) (b : Tbl Y Z ℤ) (N : Modulus) :
    (a.mul b).dmap N = (a.dmap N) ∘ₑ (b.dmap N) := by
  funext n x
  rw [Value.comp_apply, dmap_apply, dmap_apply, dmap_apply, over_mul, mul_apply, Matrix.mulVec_mulVec]

lemma dmap_ident (X : Coord s) (N : Modulus) :
    (ident X ℤ).dmap N = Value.id _ := by
  funext n x
  rw [dmap_apply, over_ident, ident_apply, Matrix.one_mulVec]
  rfl

lemma dmap_zero (X Y : Coord s) (N : Modulus) :
    dmap (0 : Tbl X Y ℤ) N = 0 := by
  funext n x
  simp [dmap_apply, over_zero]

lemma dmap_add (a b : Tbl X Y ℤ) (N : Modulus) :
    dmap (a + b) N = a.dmap N + b.dmap N := by
  funext n x
  simp [dmap_apply, over_add, Matrix.add_mulVec]

lemma dmap_neg (a : Tbl X Y ℤ) (N : Modulus) :
    dmap (-a) N = -(a.dmap N) := by
  funext n x
  simp [dmap_apply, over_neg, Matrix.neg_mulVec]

lemma dmap_sub (a b : Tbl X Y ℤ) (N : Modulus) :
    dmap (a - b) N = a.dmap N - b.dmap N := by
  simp [sub_eq_add_neg, dmap_add, dmap_neg]

lemma dmap_apply_add (a : Tbl X Y ℤ) (N : Modulus) (n : ℕ+) (x y : Y.lab N n) :
    a.dmap N n (x + y) = a.dmap N n x + a.dmap N n y :=
  Matrix.mulVec_add _ _ _

lemma dmap_apply_sub (a : Tbl X Y ℤ) (N : Modulus) (n : ℕ+) (x y : Y.lab N n) :
    a.dmap N n (x - y) = a.dmap N n x - a.dmap N n y :=
  Matrix.mulVec_sub _ _ _

lemma quasi_dmap (a : Tbl X Y ℤ) (N : Modulus) :
    Quasi (a.dmap N) :=
  Quasi.of_add (dmap_apply_add a N)

end OAI.NumberTheory.BSD.C02.Tbl
