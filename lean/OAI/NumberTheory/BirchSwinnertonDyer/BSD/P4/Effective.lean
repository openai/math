module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro

/-!
# Coordinate insertions

Syntax helpers; including for effective letters, for which we
will have all the columns available without cost in sensors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat

namespace Coord

variable {m : Type*} [DecidableEq m] (R : Type*) [Semiring R]

/-- Standard basis column. -/
def col (i : m) : Matrix m Unit R := .of fun j _ => if j = i then 1 else 0

/-- Coordinate extraction row. -/
def row (i : m) : Matrix Unit m R := .of fun _ j => if i = j then 1 else 0

@[simp] lemma col_apply (i j : m) (x) : col R i j x = if j = i then 1 else 0 := rfl
@[simp] lemma row_apply (i : m) (x) (j) : row R i x j = if i = j then 1 else 0 := rfl

@[simp] lemma transpose_col (i : m) : (col R i).transpose = row R i := by
  ext; simp [eq_comm]
@[simp] lemma transpose_row (i : m) : (row R i).transpose = col R i := by
  ext; simp [eq_comm]

variable {R}

@[simp] lemma map_col {S : Type*} [Semiring S] (f : R →+* S) (i : m) :
    (col R i).map f = col S i := by ext; simp

@[simp] lemma map_row {S : Type*} [Semiring S] (f : R →+* S) (i : m) :
    (row R i).map f = row S i := by ext; simp

@[simp] lemma castInt_col (S : Type*) [Ring S] (i : m) :
    (col ℤ i).castInt S = col S i := map_col ..
@[simp] lemma castInt_row (S : Type*) [Ring S] (i : m) :
    (row ℤ i).castInt S = row S i := map_row ..

variable [Fintype m] {n : Type*}

@[simp] lemma mul_col_apply (A : Matrix n m R) (i : m) (j) (x) :
    (A * col R i) j x = A j i := by simp [Matrix.mul_apply]

@[simp] lemma row_mul_apply (i : m) (A : Matrix m n R) (x) (j) :
    (row R i * A) x j = A i j := by simp [Matrix.mul_apply]

lemma col_sum (B : Matrix m Unit R) : ∑ i : m, B i () • col R i = B := by
  ext; simp [Matrix.sum_apply]

lemma row_sum (B : Matrix Unit m R) : ∑ i : m, B () i • row R i = B := by
  ext; simp [Matrix.sum_apply]

variable (R)

@[simp] lemma sum_col_row : ∑ i : m, col R i * row R i = 1 := by
  ext; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

lemma row_col (i j : m) : row R i * col R j = if i = j then 1 else 0 := by
  ext x y
  cases x; cases y
  by_cases h : i = j <;> simp [h]

end Coord

namespace WAtom

variable {I J : Type} (x : Wrd I)

/-- Standard column, with a given fee. -/
def col (k : x.ι) (fee : List (I × Pole × Leg)) : WAtom 1 x :=
  ⟨.glob, fee, fun p _ => Coord.col ℤ_[p] k⟩

/-- Standard row, with a given fee. -/
def row (k : x.ι) (fee : List (I × Pole × Leg)) : WAtom x 1 :=
  ⟨.glob, fee, fun p _ => Coord.row ℤ_[p] k⟩

variable (k : x.ι) (l : List (I × Pole × Leg)) (p : Nat.Primes) (g : GQ)

@[simp] lemma col_key : (col x k l).key = .glob := rfl
@[simp] lemma col_fee : (col x k l).fee = l := rfl
@[simp] lemma col_mat : (col x k l).mat p g = Coord.col ℤ_[p] k := rfl
@[simp] lemma cost_col : (col x k l).cost = wCost l := rfl
@[simp] lemma wf_col :
    (col x k l).WF ↔ ∀ h ∈ l, 0 ≤ h.2.1 ∧ h.2.1.IsPin := by simp [WF]
@[simp] lemma reaxis_col (σ : I → J) :
    (col x k l).reaxis σ = col (x.reaxis σ) k (l.map (Prod.map σ id)) := rfl

lemma col_nil : col x k [] = coeff _ _ (Coord.col ℤ k) := by
  refine WAtom.ext rfl rfl ?_
  funext p g
  rw [col_mat, coeff_mat]
  exact (Coord.castInt_col _ k).symm

@[simp] lemma row_key : (row x k l).key = .glob := rfl
@[simp] lemma row_fee : (row x k l).fee = l := rfl
@[simp] lemma row_mat : (row x k l).mat p g = Coord.row ℤ_[p] k := rfl
@[simp] lemma cost_row : (row x k l).cost = wCost l := rfl
@[simp] lemma wf_row :
    (row x k l).WF ↔ ∀ h ∈ l, 0 ≤ h.2.1 ∧ h.2.1.IsPin := by simp [WF]
@[simp] lemma reaxis_row (σ : I → J) :
    (row x k l).reaxis σ = row (x.reaxis σ) k (l.map (Prod.map σ id)) := rfl

lemma row_nil : row x k [] = coeff _ _ (Coord.row ℤ k) := by
  refine WAtom.ext rfl rfl ?_
  funext p g
  rw [row_mat, coeff_mat]
  exact (Coord.castInt_row _ k).symm

/-- Free insertion of an effective letter, coordinate `k`. -/
abbrev effective (A : Primary) (i : I) (c : ℝ) (k : A.obj.ι) :
    WAtom 1 (.ins (.plus A) i c) :=
  col _ k []

/-- Reverse row with pole fee. -/
abbrev effectiveInv (A : Primary) (i : I) (c : ℝ) (k : A.obj.ι) (P : Pole) :
    WAtom (.ins (.plus A) i c) 1 :=
  row _ k [(i,P,0)]

variable (A : Primary) (i : I) (c : ℝ) (k : A.obj.ι) (P : Pole)

@[simp] lemma effective_eq :
    effective A i c k = col (.ins (.plus A) i c) k [] := rfl
@[simp] lemma effectiveInv_eq :
    effectiveInv A i c k P = row (.ins (.plus A) i c) k [(i,P,0)] := rfl

lemma effective_mat : (effective A i c k).mat p g = Coord.col ℤ_[p] k := rfl
lemma effectiveInv_mat : (effectiveInv A i c k P).mat p g = Coord.row ℤ_[p] k := rfl

lemma cost_effective : (effective A i c k).cost = 0 := rfl
lemma cost_effectiveInv : (effectiveInv A i c k P).cost = LegTwist.unary i P := by simp

lemma wf_effective : (effective A i c k).WF := by simp
lemma wf_effectiveInv : (effectiveInv A i c k P).WF ↔ 0 ≤ P ∧ P.IsPin := by simp

lemma reaxis_effective (σ : I → J) :
    (effective A i c k).reaxis σ = effective A (σ i) c k := rfl
lemma reaxis_effectiveInv (σ : I → J) :
    (effectiveInv A i c k P).reaxis σ = effectiveInv A (σ i) c k P := rfl

end WAtom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
