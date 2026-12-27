module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Additive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Transform
public import Mathlib.Data.Matrix.Block

/-!
# Batch sums

Besides `Batch` and its total functor, we give a matrix manipulation
interface (block row and column slice/join, equivalences on goodness
and smallness). Adjunctions are in a separate file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

abbrev spread {I : Type*} (β : I → Type) {α : Sort*} (X : I → α) (p : Σ i, β i) := X p.1

variable {I : Type*} {R : I → Type*} [∀ i, Ring (R i)]
  {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
  {m n k : (Σ i, β i) → Shape}
  {l q : I → Shape}

@[instance_reducible] def Shape.batch (m : (Σ i, β i) → Shape) (i : I) : Shape :=
  sigma (fun j : β i => m ⟨i,j⟩)

open Shape (batch)

namespace MF

variable (R) in
/-- Block diagonal. Coefficient family explicit for inference. -/
def diag (a : MF (spread β R) m n) : MF R (batch m) (batch n) :=
  fun i => Matrix.blockDiagonal' (fun j : β i => a ⟨i,j⟩)

variable (R)

@[simp] theorem diag_eq (a : MF (spread β R) m n) (i j x y) :
    a.diag R i ⟨j,x⟩ ⟨j,y⟩ = a ⟨i,j⟩ x y := Matrix.blockDiagonal'_apply_eq ..

theorem diag_ne (a : MF (spread β R) m n) (i) {j j'} (x y) (h : j ≠ j') :
    a.diag R i ⟨j,x⟩ ⟨j',y⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne _ _ _ h

@[simp] theorem diag_zero : (0 : MF (spread β R) m n).diag R = 0 :=
  ext (fun _ => Matrix.blockDiagonal'_zero)

@[simp] theorem diag_one : (1 : MF (spread β R) m m).diag R = 1 :=
  ext (fun _ => Matrix.blockDiagonal'_one)

theorem diag_add (a b : MF (spread β R) m n) :
    (a+b).diag R = a.diag R + b.diag R :=
  ext (fun _ => Matrix.blockDiagonal'_add ..)

theorem diag_sub (a b : MF (spread β R) m n) :
    (a-b).diag R = a.diag R - b.diag R :=
  ext (fun _ => Matrix.blockDiagonal'_sub ..)

theorem diag_mul (a : MF (spread β R) m k) (b : MF (spread β R) k n) :
    (a*b).diag R = a.diag R * b.diag R :=
  ext (fun _ => Matrix.blockDiagonal'_mul ..)

variable {R}

def cols (a : MF R l (batch m)) : MF (spread β R) (spread β l) m :=
  fun p => Matrix.of fun x y => a p.1 x ⟨p.2,y⟩
def rows (a : MF R (batch m) l) : MF (spread β R) m (spread β l) :=
  fun p => Matrix.of fun x y => a p.1 ⟨p.2,x⟩ y

variable (R l) in
def joinCols (a : MF (spread β R) (spread β l) m) : MF R l (batch m) :=
  fun i => Matrix.of fun x y => a ⟨i,y.1⟩ x y.2

variable (R l) in
def joinRows (a : MF (spread β R) m (spread β l)) : MF R (batch m) l :=
  fun i => Matrix.of fun x y => a ⟨i,x.1⟩ x.2 y

section
omit [∀ i, Ring (R i)]

@[simp] theorem joinCols_cols (a : MF R l (batch m)) :
    a.cols.joinCols R l = a := rfl
@[simp] theorem joinRows_rows (a : MF R (batch m) l) :
    a.rows.joinRows R l = a := rfl
@[simp] theorem cols_joinCols (a : MF (spread β R) (spread β l) m) :
    (a.joinCols R l).cols = a := rfl
@[simp] theorem rows_joinRows (a : MF (spread β R) m (spread β l)) :
    (a.joinRows R l).rows = a := rfl

theorem cols_ext {a b : MF R l (batch m)} (h : a.cols = b.cols) : a = b :=
  congrArg (joinCols R l) h
theorem rows_ext {a b : MF R (batch m) l} (h : a.rows = b.rows) : a = b :=
  congrArg (joinRows R l) h

end

variable (β) in
/-- Precompose along the projection from a batch. -/
abbrev fan (a : MF R l q) : MF (spread β R) (spread β l) (spread β q) :=
  a.pull Sigma.fst

theorem cols_mul (a : MF R l q) (b : MF R q (batch m)) :
    (a*b).cols = a.fan β * b.cols := rfl

theorem rows_mul (a : MF R (batch m) q) (b : MF R q l) :
    (a*b).rows = a.rows * b.fan β := rfl

theorem cols_mul_diag (a : MF R l (batch m)) (b : MF (spread β R) m n) :
    (a * b.diag R).cols = a.cols * b := by
  ext ⟨i,j⟩ x y
  change (∑ z, a i x z * b.diag R i z ⟨j,y⟩) = ∑ z, a i x ⟨j,z⟩ * b ⟨i,j⟩ z y
  erw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp
  · intro j' _ h
    simp [diag_ne _ _ _ _ _ h]
  · simp

theorem rows_diag_mul (a : MF (spread β R) m n) (b : MF R (batch n) l) :
    (a.diag R * b).rows = a * b.rows := by
  ext ⟨i,j⟩ x y
  change (∑ z, a.diag R i ⟨j,x⟩ z * b i z y) = ∑ z, a ⟨i,j⟩ x z * b i ⟨j,z⟩ y
  erw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp
  · intro j' _ h
    simp [diag_ne _ _ _ _ _ (Ne.symm h)]
  · simp

theorem cols_eq (a : MF R l (batch m)) :
    a.cols = a.fan β * (1 : MF R (batch m) (batch m)).cols := by
  rw [← cols_mul, mul_one]
theorem rows_eq (a : MF R (batch m) l) :
    a.rows = (1 : MF R (batch m) (batch m)).rows * a.fan β := by
  rw [← rows_mul, one_mul]

theorem joinCols_eq (a : MF (spread β R) (spread β l) m) :
    a.joinCols R l = (1 : MF _ (spread β l) (spread β l)).joinCols R l * a.diag R := by
  apply cols_ext
  rw [cols_mul_diag]
  simp

theorem joinRows_eq (a : MF (spread β R) m (spread β l)) :
    a.joinRows R l = a.diag R * (1 : MF _ (spread β l) (spread β l)).joinRows R l := by
  apply rows_ext
  rw [rows_diag_mul]
  simp

/-- The diagonal blocks. -/
def blocks (a : MF R (batch m) (batch n)) : MF (spread β R) m n :=
  fun p => Matrix.of fun x y => a p.1 ⟨p.2,x⟩ ⟨p.2,y⟩

@[simp] theorem blocks_diag (a : MF (spread β R) m n) :
    (a.diag R).blocks = a := by
  ext
  exact diag_eq ..

theorem rows_mul_cols (a : MF R (batch m) l) (b : MF R l (batch n)) :
    a.rows * b.cols = (a*b).blocks := rfl

end MF

variable (β) in
/-- Compatible controls for batch sums over fibres. -/
structure Batch (C : Control R) (D : Control (spread β R)) : Prop where
  reindex : Reindex C (Sigma.fst (β := β)) D
  good {m n : _} {a : MF (spread β R) m n} : D.Good a → C.Good (a.diag R)
  small {m n : _} {a : MF (spread β R) m n} : D.Small a → C.Small (a.diag R)

namespace Batch
variable {C : Control R} {D : Control (spread β R)} (B : Batch β C D)

@[instance_reducible]
def transform : Transform D C where
  shape := batch
  map := MF.diag R
  map_good := B.good
  map_small := B.small
  map_sub ha hb := .of_eq (B.good ha).rows (B.good hb).cols (MF.diag_sub ..)
  map_mul ha hb := .of_eq (B.good ha).rows (B.good hb).cols (MF.diag_mul ..)

abbrev pull := B.reindex.functor

@[instance_reducible]
def total : Proj D ⥤ Proj C := B.transform.functor
instance : B.total.Additive := inferInstanceAs B.transform.functor.Additive

open Proj
variable {X Y : Proj D}

def totalRep (a : Rep X Y) : Rep (B.total.obj X) (B.total.obj Y) :=
  B.transform.mapRep a

@[simp] theorem mat_totalRep (a : Rep X Y) : (B.totalRep a).mat = a.mat.diag R := rfl
@[simp] theorem total_arrow (a : Rep X Y) :
    B.total.map a.arrow = (B.totalRep a).arrow := B.transform.map_arrow a

theorem rel_mat_total (f : X ⟶ Y) :
    C.Rel (B.total.map f).mat (f.mat.diag R) := B.transform.rel_mat_map f

@[simp] theorem mat_total [C.Exact] (f : X ⟶ Y) :
    (B.total.map f).mat = f.mat.diag R := (B.rel_mat_total f).eq

include B

theorem size (hm : D.Size m) : C.Size (batch m) := B.transform.size hm
theorem size_spread (hl : C.Size l) : D.Size (spread β l) := B.reindex.size hl

omit B in
private theorem bit {l : I → Shape} (i x y) :
    (1 : MF R l l) i x y = 0 ∨ (1 : MF R l l) i x y = 1 := by
  rw [MF.one_apply, Matrix.one_apply]
  split <;> simp

theorem good_cols_one (hm : D.Size m) :
    D.Good (1 : MF R (batch m) (batch m)).cols :=
  D.good_bit (B.size_spread (B.size hm)) hm (fun _ _ _ => bit ..)

theorem good_rows_one (hm : D.Size m) :
    D.Good (1 : MF R (batch m) (batch m)).rows :=
  D.good_bit hm (B.size_spread (B.size hm)) (fun _ _ _ => bit ..)

theorem good_joinCols_one (hl : C.Size l) :
    C.Good ((1 : MF _ (spread β l) (spread β l)).joinCols R l) :=
  C.good_bit hl (B.size (B.size_spread hl)) (fun _ _ _ => bit ..)

theorem good_joinRows_one (hl : C.Size l) :
    C.Good ((1 : MF _ (spread β l) (spread β l)).joinRows R l) :=
  C.good_bit (B.size (B.size_spread hl)) hl (fun _ _ _ => bit ..)

theorem good_cols (hm : D.Size m) {a : MF R l (batch m)} (ha : C.Good a) :
    D.Good a.cols := by
  rw [MF.cols_eq]
  exact (B.reindex.good ha).mul (B.good_cols_one hm)

theorem good_rows (hm : D.Size m) {a : MF R (batch m) l} (ha : C.Good a) :
    D.Good a.rows := by
  rw [MF.rows_eq]
  exact (B.good_rows_one hm).mul (B.reindex.good ha)

theorem good_joinCols (hl : C.Size l) {a : MF (spread β R) (spread β l) m} (ha : D.Good a) :
    C.Good (a.joinCols R l) := by
  rw [MF.joinCols_eq]
  exact (B.good_joinCols_one hl).mul (B.good ha)

theorem good_joinRows (hl : C.Size l) {a : MF (spread β R) m (spread β l)} (ha : D.Good a) :
    C.Good (a.joinRows R l) := by
  rw [MF.joinRows_eq]
  exact (B.good ha).mul (B.good_joinRows_one hl)

theorem small_cols (hm : D.Size m) {a : MF R l (batch m)} (ha : C.Small a) :
    D.Small a.cols := by
  rw [MF.cols_eq]
  exact (B.reindex.small ha).mul_right (B.good_cols_one hm)

theorem small_rows (hm : D.Size m) {a : MF R (batch m) l} (ha : C.Small a) :
    D.Small a.rows := by
  rw [MF.rows_eq]
  exact (B.reindex.small ha).mul_left (B.good_rows_one hm)

theorem small_joinCols (hl : C.Size l) {a : MF (spread β R) (spread β l) m} (ha : D.Small a) :
    C.Small (a.joinCols R l) := by
  rw [MF.joinCols_eq]
  exact (B.small ha).mul_left (B.good_joinCols_one hl)

theorem small_joinRows (hl : C.Size l) {a : MF (spread β R) m (spread β l)} (ha : D.Small a) :
    C.Small (a.joinRows R l) := by
  rw [MF.joinRows_eq]
  exact (B.small ha).mul_right (B.good_joinRows_one hl)

theorem rel_cols (hm : D.Size m) {a b : MF R l (batch m)} (h : C.Rel a b) :
    D.Rel a.cols b.cols :=
  B.small_cols hm h

theorem rel_rows (hm : D.Size m) {a b : MF R (batch m) l} (h : C.Rel a b) :
    D.Rel a.rows b.rows :=
  B.small_rows hm h

theorem rel_joinCols (hl : C.Size l) {a b : MF (spread β R) (spread β l) m} (h : D.Rel a b) :
    C.Rel (a.joinCols R l) (b.joinCols R l) :=
  B.small_joinCols hl h

theorem rel_joinRows (hl : C.Size l) {a b : MF (spread β R) m (spread β l)} (h : D.Rel a b) :
    C.Rel (a.joinRows R l) (b.joinRows R l) :=
  B.small_joinRows hl h

theorem rel_of_cols (hl : C.Size l) {a b : MF R l (batch m)} (h : D.Rel a.cols b.cols) :
    C.Rel a b := B.rel_joinCols hl h

theorem rel_of_rows (hl : C.Size l) {a b : MF R (batch m) l} (h : D.Rel a.rows b.rows) :
    C.Rel a b := B.rel_joinRows hl h

theorem good_blocks (hm : D.Size m) (hn : D.Size n)
    {a : MF R (batch m) (batch n)} (h : C.Good a) : D.Good a.blocks := by
  rw [← MF.mul_one a, ← MF.rows_mul_cols]
  exact (B.good_rows hm h).mul (B.good_cols_one hn)

theorem small_blocks (hm : D.Size m) (hn : D.Size n)
    {a : MF R (batch m) (batch n)} (h : C.Small a) : D.Small a.blocks := by
  rw [← MF.mul_one a, ← MF.rows_mul_cols]
  exact (B.small_rows hm h).mul_right (B.good_cols_one hn)

theorem rel_blocks (hm : D.Size m) (hn : D.Size n)
    {a b : MF R (batch m) (batch n)} (h : C.Rel a b) : D.Rel a.blocks b.blocks :=
  B.small_blocks hm hn h

end Batch
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
