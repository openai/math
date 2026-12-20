module

public import OAI.NumberTheory.BSD.AG.FMat.Mul
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Additional definitions on finite-support matrices

Rows `A.rf i` and columns `A.cf j` are ordinary `Finsupp` vectors.
`outer v` uses the **row convention**: it is v* v.

We install Loewner order by default; if `R = ℂ`, open `ComplexOrder`.
Strict scoped positivity is `A.PD s`.

We also define conversion back from matrices (`pad`), determinant
and inverse *in a finite scope* and trace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.FMat

open scoped Classical

variable {m n p R : Type*} {s : Finset m} {t : Finset n}

section rows
variable [Zero R]

def rf (A : FMat m n R) (i : m) : n →₀ R :=
  .ofSupportFinite (fun j => A i j) (by
    obtain ⟨t, h⟩ := A.exists_cols
    exact t.finite_toSet.subset (fun j hj => Classical.byContradiction fun e => hj (h e)))

def cf (A : FMat m n R) (j : n) : m →₀ R :=
  A.transpose.rf j

@[simp] theorem rf_apply (A : FMat m n R) (i j) : A.rf i j = A i j := rfl

@[simp] theorem cf_apply (A : FMat m n R) (j i) : A.cf j i = A i j := rfl

theorem Cols.support_rf {A : FMat m n R} (h : A.Cols t) (i) :
    (A.rf i).support ⊆ t :=
  fun _ hj => Classical.byContradiction fun e => Finsupp.mem_support_iff.mp hj (h e)

theorem Rows.support_cf {A : FMat m n R} (h : A.Rows s) (j) :
    (A.cf j).support ⊆ s :=
  fun _ hi => Classical.byContradiction fun e => Finsupp.mem_support_iff.mp hi (h e)

/-- A vector as a one-row matrix. -/
def row (v : n →₀ R) : FMat Unit n R :=
  ⟨.of (fun _ j => v j), Finset.univ, v.support,
    fun i _ h => (h (Finset.mem_univ i)).elim,
    fun _ _ h => Finsupp.notMem_support_iff.mp h⟩

/-- A vector as a one-column matrix. -/
def col (v : m →₀ R) : FMat m Unit R := (row v).transpose

@[simp] theorem row_apply (v : n →₀ R) (i j) : row v i j = v j := rfl
@[simp] theorem col_apply (v : m →₀ R) (i j) : col v i j = v i := rfl

@[simp] theorem row_rf (A : FMat Unit n R) (i) : row (A.rf i) = A := rfl
@[simp] theorem col_cf (A : FMat m Unit R) (j) : col (A.cf j) = A := rfl

theorem Cols.row {v : n →₀ R} (h : v.support ⊆ t) : (row v).Cols t :=
  fun _ _ hj => Finsupp.notMem_support_iff.mp (fun e => hj (h e))

theorem Rows.col {v : m →₀ R} (h : v.support ⊆ s) : (col v).Rows s :=
  fun _ _ hi => Finsupp.notMem_support_iff.mp (fun e => hi (h e))

/-- Spread a vector along a single designated row. -/
def rowAt (i : m) (v : n →₀ R) : FMat m n R :=
  ⟨.of (fun a j => if a = i then v j else 0), {i}, v.support,
    fun _ _ h => by simp [mt Finset.mem_singleton.mpr h],
    fun _ _ h => by simp [Finsupp.notMem_support_iff.mp h]⟩

theorem rowAt_apply [DecidableEq m] (i : m) (v : n →₀ R) (a j) :
    rowAt i v a j = if a = i then v j else 0 := by simp [rowAt]

theorem Rows.rowAt {i : m} {v : n →₀ R} (hi : i ∈ s) :
    (rowAt i v).Rows s :=
  fun _ _ ha => by simp [rowAt_apply, ne_of_mem_of_not_mem hi ha |>.symm]

theorem Cols.rowAt {i : m} {v : n →₀ R} (h : v.support ⊆ t) :
    (rowAt i v).Cols t := by
  intro a j hj
  have hz : v j = 0 := Finsupp.notMem_support_iff.mp (fun e => hj (h e))
  simp [rowAt_apply, hz]

end rows

section vec
variable [Semiring R]

/-- Row-times-matrix. -/
def vecMul (v : m →₀ R) (A : FMat m n R) : n →₀ R :=
  (row v * A).rf ()

/-- Matrix-times-column. -/
def mulVec (A : FMat m n R) (v : n →₀ R) : m →₀ R :=
  (A * col v).cf ()

@[simp] theorem row_vecMul (v : m →₀ R) (A : FMat m n R) :
    row (vecMul v A) = row v * A := rfl

@[simp] theorem col_mulVec (A : FMat m n R) (v : n →₀ R) :
    col (A.mulVec v) = A * col v := rfl

theorem Rows.vecMul_apply {A : FMat m n R} (h : A.Rows s)
    (v : m →₀ R) (j) : vecMul v A j = ∑ i ∈ s, v i * A i j :=
  h.mul_apply (A := row v) () j

theorem Cols.mulVec_apply {A : FMat m n R} (h : A.Cols t)
    (v : n →₀ R) (i) : A.mulVec v i = ∑ j ∈ t, A i j * v j :=
  h.mul_apply (B := col v) i ()

variable [StarRing R]

/-- Outer square of a row. -/
def outer (v : m →₀ R) : FMat m m R := (row v).adj * row v

@[simp] theorem outer_apply (v : m →₀ R) (i j) :
    outer v i j = star (v i) * v j := by
  have h : (row v).Rows Finset.univ := fun i _ hi => (hi (Finset.mem_univ i)).elim
  rw [outer, h.mul_apply]; simp

theorem In.outer {v : m →₀ R} (h : v.support ⊆ s) : (outer v).In s :=
  ⟨(Cols.row h).adj.mul, (Cols.row h).mul⟩

@[simp] theorem adj_outer (v : m →₀ R) : (outer v).adj = outer v := by simp [outer]

theorem outer_vecMul (v : m →₀ R) (A : FMat m n R) :
    outer (vecMul v A) = A.adj * outer v * A := by
  simp [outer, FMat.mul_assoc]

end vec

section order
variable [Ring R] [PartialOrder R] [StarRing R]

/-- Positive semidefinite (see `nonneg_iff`). -/
def PSD (A : FMat m m R) : Prop := A.mat.PosSemidef

instance : LE (FMat m m R) where
  le A B := (B - A).PSD

theorem le_iff {A B : FMat m m R} : A ≤ B ↔ (B - A).PSD := Iff.rfl

theorem nonneg_iff {A : FMat m m R} : 0 ≤ A ↔ A.PSD := by rw [le_iff, sub_zero]

theorem PSD.nonneg {A : FMat m m R} (h : A.PSD) : 0 ≤ A := nonneg_iff.mpr h

theorem PSD.adj_eq {A : FMat m m R} (h : A.PSD) : A.adj = A :=
  mat_injective h.1

theorem PSD.slice {A : FMat m m R} (h : A.PSD) : (A.slice s s).PosSemidef :=
  Matrix.PosSemidef.submatrix h (fun i : s => (i : m))

theorem PSD.zero : (0 : FMat m m R).PSD :=
  Matrix.PosSemidef.zero

theorem PSD.add [AddLeftMono R] {A B : FMat m m R} (hA : A.PSD) (hB : B.PSD) :
    (A + B).PSD := Matrix.PosSemidef.add hA hB

instance [AddLeftMono R] : Preorder (FMat m m R) where
  le_refl A := by rw [le_iff, sub_self]; exact .zero
  le_trans A B C h k := by
    rw [le_iff, ← sub_add_sub_cancel C B A]
    exact .add k h

instance [AddLeftMono R] : IsOrderedAddMonoid (FMat m m R) where
  add_le_add_left A B h C := by
    rw [le_iff, add_sub_add_right_eq_sub]
    exact h

/-- Supported and strictly positive definite on this scope. -/
structure PD (A : FMat m m R) (s : Finset m) : Prop where
  supp : A.In s
  slice : (A.slice s s).PosDef

end order

section pad

/-- Extend a scoped matrix by zero. -/
def pad [Zero R] (A : Matrix s t R) : FMat m n R :=
  ⟨.of (fun i j => if hi : i ∈ s then if hj : j ∈ t then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0),
    s, t, fun _ _ hi => by simp [hi], fun _ _ hj => by simp [hj]⟩

variable [Zero R]

theorem pad_apply [DecidableEq m] [DecidableEq n] (A : Matrix s t R) (i j) :
    pad A i j = if hi : i ∈ s then
      if hj : j ∈ t then A ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0 := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ t <;> simp [pad, hi, hj]

@[simp] theorem On.pad {A : Matrix s t R} : (pad A).On s t :=
  ⟨fun _ _ hi => by simp [pad_apply, hi], fun _ _ hj => by simp [pad_apply, hj]⟩

@[simp] theorem In.pad {A : Matrix s s R} : (pad A).In s := On.pad

@[simp] theorem slice_pad (A : Matrix s t R) : (pad A).slice s t = A := by
  ext; simp [pad_apply]

theorem On.pad_slice {A : FMat m n R} (h : A.On s t) :
    FMat.pad (A.slice s t) = A :=
  On.pad.ext_slice h (slice_pad _)

end pad

section det
variable [CommRing R]

/-- Determinant in a scope. -/
def det (A : FMat m m R) (s : Finset m) : R :=
  (A.slice s s).det

/-- Inverse in a scope. Zero if determinant not a unit. -/
def inv (A : FMat m m R) (s : Finset m) : FMat m m R :=
  pad (A.slice s s)⁻¹

theorem det_eq [DecidableEq m] (A : FMat m m R) (s : Finset m) :
    A.det s = (A.slice s s).det := by
  unfold det
  congr

@[simp] theorem In.inv {A : FMat m m R} : (A.inv s).In s := .pad

@[simp] theorem slice_inv [d : DecidableEq m] (A : FMat m m R) :
    (A.inv s).slice s s = (A.slice s s)⁻¹ := by
  rw [show d = Classical.typeDecidableEq m from Subsingleton.elim ..]
  exact slice_pad _

end det

section trace
variable [AddCommMonoid R]

def trace (A : FMat m m R) : R := ∑ᶠ i, A i i

theorem In.trace_eq_sum {A : FMat m m R} (h : A.In s) :
    A.trace = ∑ i ∈ s, A i i :=
  finsum_eq_sum_of_support_subset _ fun _ hi =>
    Classical.byContradiction fun e => hi (h.1 e)

theorem In.trace_eq {A : FMat m m R} (h : A.In s) :
    A.trace = (A.slice s s).trace := by
  rw [h.trace_eq_sum, ← Finset.sum_attach]
  rfl

end trace

end OAI.NumberTheory.BSD.FMat
