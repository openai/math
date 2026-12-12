module

public import OAI.LinearAlgebra.GeneralLinear.Basic
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Unipotent subgroups from root patterns (strict partial orders) -/

@[expose] public section
noncomputable section

open Matrix

namespace OAI.LinearAlgebra.GeneralLinear

@[ext] structure Pattern (n : ℕ) where
  lt : Fin n → Fin n → Prop
  irrefl (i) : ¬lt i i
  trans {i j k} : lt i j → lt j k → lt i k

namespace Pattern

variable {m n : ℕ} (r : Pattern n)

lemma ext_lt {r s : Pattern n} (h : ∀ i j, r.lt i j ↔ s.lt i j) : r = s :=
  Pattern.ext <| by ext i j; exact h _ _

lemma ne {i j} (h : r.lt i j) : i ≠ j := by rintro rfl; exact r.irrefl _ h

lemma asymm {i j} (h : r.lt i j) (h' : r.lt j i) : False :=
  r.irrefl _ (r.trans h h')

def ofLT {ι : Type*} [Preorder ι] (f : Fin n → ι) : Pattern n where
  lt i j := f i < f j
  irrefl _ := lt_irrefl _
  trans := lt_trans

@[simp] lemma ofLT_lt {ι : Type*} [Preorder ι] (f : Fin n → ι) (i j) :
    (ofLT f).lt i j ↔ f i < f j := .rfl

def full (n : ℕ) : Pattern n := ofLT id

@[simp] lemma full_lt (i j) : (full n).lt i j ↔ i < j := .rfl

def op : Pattern n where
  lt i j := r.lt j i
  irrefl := r.irrefl
  trans h h' := r.trans h' h

@[simp] lemma op_lt (i j) : r.op.lt i j ↔ r.lt j i := .rfl
@[simp] lemma op_op : r.op.op = r := rfl

def rank (i) := ({j | r.lt j i} : Set (Fin n)).ncard

lemma rank_lt {i j} (h : r.lt i j) : r.rank i < r.rank j :=
  Set.ncard_lt_ncard ⟨fun _ h' => r.trans h' h, fun e => r.irrefl _ (e h)⟩

lemma wellFounded : WellFounded r.lt :=
  Subrelation.wf (fun {_ _} => r.rank_lt) (measure r.rank).wf

open Classical in
def between (i j : Fin n) : Finset (Fin n) := Finset.univ.filter fun k => r.lt i k ∧ r.lt k j

@[simp] lemma mem_between (i j k) : k ∈ r.between i j ↔ r.lt i k ∧ r.lt k j := by simp [between]

lemma between_empty {i j} (h : ¬r.lt i j) : r.between i j = ∅ := by
  ext k; simp; exact fun x y => h (r.trans x y)

variable {R : Type} [CommRing R]

def Fits (A : Mat n n R) : Prop :=
  ∀ ⦃i j⦄, ¬r.lt i j → A i j = (1 : Mat n n R) i j

lemma fits_one : r.Fits (1 : Mat n n R) := fun _ _ _ => rfl

namespace Fits

variable {r} {A B : Mat n n R}

lemma diag (ha : r.Fits A) (i) : A i i = 1 := by rw [ha (r.irrefl i), one_apply_eq]

lemma transpose (ha : r.Fits A) : r.op.Fits Aᵀ := by
  intro i j e; rw [transpose_apply, ha e]; simp [one_apply, eq_comm]

lemma ext_mat (ha : r.Fits A) (hb : r.Fits B) (h : ∀ i j, r.lt i j → A i j = B i j) :
    A = B := by
  ext i j
  by_cases l : r.lt i j
  · exact h i j l
  · rw [ha l, hb l]

private lemma prod_aux (ha : r.Fits A) (i j)
    (hb : ∀ k, r.lt i k → ¬r.lt k j → B k j = (1 : Mat n n R) k j) :
    (A * B) i j =
    A i j + B i j - (1 : Mat n n R) i j + ∑ k ∈ r.between i j, A i k * B k j := by
  have : A * B = A + B - 1 + (A - 1) * (B - 1) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  rw [this, Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
  congr 1
  classical
  rw [between, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply]
  split
  next h => simp [r.ne h.1, r.ne h.2]
  next h =>
    by_cases l : r.lt i k
    · rw [hb k l (fun l' => h ⟨l, l'⟩), sub_self, mul_zero]
    · rw [ha l, sub_self, zero_mul]

lemma mul_apply_of_lt (ha : r.Fits A) (hb : r.Fits B) {i j} (h : r.lt i j) :
    (A * B) i j = A i j + B i j + ∑ k ∈ r.between i j, A i k * B k j := by
  rw [ha.prod_aux i j (fun _ _ l => hb l), one_apply_ne (r.ne h), sub_zero]

lemma mul (ha : r.Fits A) (hb : r.Fits B) : r.Fits (A * B) := by
  intro i j h
  rw [ha.prod_aux i j (fun _ _ l => hb l), ha h, hb h, r.between_empty h]; simp

lemma of_mul (ha : r.Fits A) (hab : r.Fits (A * B)) : r.Fits B := by
  intro i j
  induction i using r.op.wellFounded.induction with
  | h i ih =>
    intro hij
    have t := ha.prod_aux (B := B) i j ih
    rw [hab hij, ha hij, r.between_empty hij] at t
    simpa using t.symm

lemma det (ha : r.Fits A) : A.det = 1 := by
  have h : BlockTriangular A r.rank := by
    intro i j hij
    rw [ha (fun l => lt_asymm hij (r.rank_lt l))]
    exact one_apply_ne (ne_of_apply_ne _ hij.ne')
  rw [h.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : A.toSquareBlock r.rank a = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    change r.rank i = a at hi; change r.rank j = a at hj
    rw [one_apply]
    change A i j = _
    rw [ha (fun l => (r.rank_lt l).ne (hi.trans hj.symm))]
    simp [one_apply]
  rw [this, det_one]

end Fits

def grp (R : Type) [CommRing R] : Subgroup (Gn n R) where
  carrier := {g | r.Fits g.val}
  one_mem' := r.fits_one
  mul_mem' := Fits.mul
  inv_mem' {g} h := Fits.of_mul h (by rw [Units.mul_inv]; exact r.fits_one)

lemma mem_grp (g : Gn n R) : g ∈ r.grp R ↔ r.Fits g.val := .rfl

lemma fits (g : r.grp R) : r.Fits g.val.val := g.prop
end Pattern

section Conjugation

variable {m n : ℕ} {R : Type} [CommRing R]

namespace Gn
variable (w : Equiv.Perm (Fin n))

lemma perm_mul (A : Mat n m R) (i j) :
    ((perm R w).val * A) i j = A (w.symm i) j := by
  simp [Matrix.mul_apply, perm_apply, ← Equiv.symm_apply_eq]

lemma mul_perm (A : Mat m n R) (i j) :
    (A * (perm R w).val) i j = A i (w j) := by
  simp [Matrix.mul_apply, perm_apply]

lemma perm_inv_mul_mul (g : Gn n R) (i j) :
    ((perm R w)⁻¹ * g * perm R w) i j = g (w i) (w j) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, mul_perm, perm_mul]; rfl

lemma perm_mul_mul_inv (g : Gn n R) (i j) :
    (perm R w * g * (perm R w)⁻¹) i j = g (w.symm i) (w.symm j) := by
  rw [← map_inv, Units.val_mul, Units.val_mul, mul_perm, perm_mul]; rfl

lemma diag_conj (a : Fin n → Rˣ) (g : Gn n R) (i j) :
    (diag a * g * (diag a)⁻¹) i j = (a i / a j).val * g i j := by
  rw [← map_inv, Units.val_mul, Units.val_mul, val_diag, val_diag, mul_diagonal, diagonal_mul]
  rw [div_eq_mul_inv, Units.val_mul, Pi.inv_apply, mul_right_comm]

end Gn
end Conjugation

namespace Gn
variable {m n : ℕ} {R : Type} [CommRing R]

abbrev N (n : ℕ) (R : Type) [CommRing R] := (Pattern.full n).grp R

lemma mem_N (g : Gn n R) :
    g ∈ N n R ↔ ∀ ⦃i j⦄, j ≤ i → g i j = (1 : Mat n n R) i j := by
  simp [N, Pattern.mem_grp, Pattern.Fits]

@[simp] lemma tinv_perm (w : Equiv.Perm (Fin n)) :
    tinv (perm R w) = perm R w := by
  apply Units.ext; ext
  rw [val_tinv, ← map_inv, transpose_apply, perm_apply, perm_apply]
  simp [Equiv.eq_symm_apply, eq_comm]

@[simp] lemma tinv_w0 : tinv (w0 n R) = w0 n R := tinv_perm _

end Gn
end OAI.LinearAlgebra.GeneralLinear
