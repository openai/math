module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Finite-support matrices (basic API)

`OAI.NumberTheory.BSD.FMat m n R` is a matrix supported in a finite rectangle. In particular,
there is a genuine nonunital-ring instance on square matrices (see `Mul.lean`).
The finite sets (`s t : Finset _`) in support hypotheses are called **scopes**.

* `A.Rows s`: the rows are supported on set of row indices `s` (rows outside
  this set are zero); similarly `A.Cols t`.
* `A.On s t`: both; `A.In s` for square scopes.
* `A.mat`, `A.submatrix f g`, `A.slice s t` are `Matrix` data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

open scoped Classical

/-- Finite-support matrices. -/
structure FMat (m n R : Type*) [Zero R] where
  mat : Matrix m n R
  finite' : ∃ (s : Finset m) (t : Finset n),
    (∀ ⦃i j⦄, i ∉ s → mat i j = 0) ∧ (∀ ⦃i j⦄, j ∉ t → mat i j = 0)

namespace FMat

variable {m n m' n' R S K : Type*} {s s' : Finset m} {t t' : Finset n}

section basic
variable [Zero R]

instance : CoeFun (FMat m n R) (fun _ ↦ m → n → R) := ⟨mat⟩

theorem mat_injective : Function.Injective (mat (m := m) (n := n) (R := R)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[ext] theorem ext {A B : FMat m n R} (h : ∀ i j, A i j = B i j) : A = B :=
  mat_injective (Matrix.ext h)

def submatrix (A : FMat m n R) (f : m' → m) (g : n' → n) : Matrix m' n' R :=
  A.mat.submatrix f g

@[simp] theorem submatrix_apply (A : FMat m n R) (f : m' → m) (g : n' → n) (i j) :
    A.submatrix f g i j = A (f i) (g j) := rfl

/-- The ordinary rectangular matrix in prescribed scopes. -/
def slice (A : FMat m n R) (s : Finset m) (t : Finset n) : Matrix s t R :=
  A.submatrix (↑) (↑)

@[simp] theorem slice_apply (A : FMat m n R) (s : Finset m) (t : Finset n) (i j) :
    A.slice s t i j = A i j := rfl

/-- Rows not in `s` vanish. -/
def Rows (A : FMat m n R) (s : Finset m) : Prop :=
  ∀ ⦃i j⦄, i ∉ s → A i j = 0

/-- Columns not in `t` vanish. -/
def Cols (A : FMat m n R) (t : Finset n) : Prop :=
  ∀ ⦃i j⦄, j ∉ t → A i j = 0

/-- Supported on the rectangular scope `s × t`. -/
def On (A : FMat m n R) (s : Finset m) (t : Finset n) : Prop :=
  A.Rows s ∧ A.Cols t

/-- Supported on the square scope with both sides `s`. -/
abbrev In (A : FMat m m R) (s : Finset m) := A.On s s

theorem exists_on (A : FMat m n R) : ∃ s t, A.On s t := A.finite'

variable {A B : FMat m n R}

theorem exists_rows (A : FMat m n R) : ∃ s, A.Rows s := by
  obtain ⟨s, t, h⟩ := A.exists_on
  exact ⟨s, h.1⟩

theorem exists_cols (A : FMat m n R) : ∃ t, A.Cols t := by
  obtain ⟨s, t, h⟩ := A.exists_on
  exact ⟨t, h.2⟩

theorem Rows.mono (h : A.Rows s) (hs : s ⊆ s') : A.Rows s' :=
  fun _ _ hi => h (fun hi' => hi (hs hi'))

theorem Cols.mono (h : A.Cols t) (ht : t ⊆ t') : A.Cols t' :=
  fun _ _ hj => h (fun hj' => hj (ht hj'))

theorem On.mono (h : A.On s t) (hs : s ⊆ s') (ht : t ⊆ t') : A.On s' t' :=
  ⟨h.1.mono hs, h.2.mono ht⟩

theorem In.mono {A : FMat m m R} (h : A.In s) (hs : s ⊆ s') : A.In s' :=
  On.mono h hs hs

theorem exists_in (A : FMat m m R) : ∃ s, A.In s := by
  obtain ⟨s, t, h⟩ := A.exists_on
  exact ⟨_, h.mono Finset.subset_union_left Finset.subset_union_right⟩

theorem exists_on₂ (A B : FMat m n R) : ∃ s t, A.On s t ∧ B.On s t := by
  obtain ⟨_, _, h⟩ := A.exists_on
  obtain ⟨_, _, k⟩ := B.exists_on
  exact ⟨_, _, h.mono Finset.subset_union_left Finset.subset_union_left,
    k.mono Finset.subset_union_right Finset.subset_union_right⟩

theorem exists_in₂ (A B : FMat m m R) : ∃ s, A.In s ∧ B.In s := by
  obtain ⟨_, h⟩ := A.exists_in
  obtain ⟨_, k⟩ := B.exists_in
  exact ⟨_, h.mono Finset.subset_union_left, k.mono Finset.subset_union_right⟩

theorem On.ext (hA : A.On s t) (hB : B.On s t)
    (h : ∀ i ∈ s, ∀ j ∈ t, A i j = B i j) : A = B := by
  ext i j
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ t
    · exact h i hi j hj
    · rw [hA.2 hj, hB.2 hj]
  · rw [hA.1 hi, hB.1 hi]

theorem On.ext_slice (hA : A.On s t) (hB : B.On s t)
    (h : A.slice s t = B.slice s t) : A = B :=
  hA.ext hB fun i hi j hj => congrArg (fun M => M (⟨i, hi⟩ : s) (⟨j, hj⟩ : t)) h

instance : Zero (FMat m n R) := ⟨⟨0, ∅, ∅, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
instance : Inhabited (FMat m n R) := ⟨0⟩

@[simp] theorem zero_apply (i j) : (0 : FMat m n R) i j = 0 := rfl

theorem mat_zero : (0 : FMat m n R).mat = 0 := rfl

@[simp] theorem slice_zero : (0 : FMat m n R).slice s t = 0 := rfl

@[simp] theorem Rows.zero : (0 : FMat m n R).Rows s := fun _ _ _ => rfl
@[simp] theorem Cols.zero : (0 : FMat m n R).Cols t := fun _ _ _ => rfl
@[simp] theorem On.zero : (0 : FMat m n R).On s t := ⟨.zero, .zero⟩
@[simp] theorem In.zero : (0 : FMat m m R).In s := On.zero

/-- Map by a zero-preserving function. -/
def map₀ [Zero S] (f : R → S) (h : f 0 = 0) (A : FMat m n R) : FMat m n S :=
  ⟨A.mat.map f, by
    obtain ⟨_, _, r, c⟩ := A.exists_on
    exact ⟨_, _, fun _ _ hi => by rw [Matrix.map_apply, r hi, h],
      fun _ _ hj => by rw [Matrix.map_apply, c hj, h]⟩⟩

@[simp] theorem map₀_apply [Zero S] (f : R → S) (h) (A : FMat m n R) (i j) :
    A.map₀ f h i j = f (A i j) := rfl
def map₂ (f : R → R → R) (h : f 0 0 = 0) (A B : FMat m n R) : FMat m n R :=
  ⟨.of fun i j => f (A i j) (B i j), by
    obtain ⟨_, _, r, c⟩ := exists_on₂ A B
    exact ⟨_, _, fun _ _ hi => by rw [Matrix.of_apply, r.1 hi, c.1 hi, h],
      fun _ _ hj => by rw [Matrix.of_apply, r.2 hj, c.2 hj, h]⟩⟩

def transpose (A : FMat m n R) : FMat n m R :=
  ⟨A.mat.transpose, by
    obtain ⟨_, _, r, c⟩ := A.exists_on
    exact ⟨_, _, fun _ _ hi => c hi, fun _ _ hj => r hj⟩⟩

@[simp] theorem transpose_apply (A : FMat m n R) (i j) :
    A.transpose i j = A j i := rfl

@[simp] theorem transpose_transpose (A : FMat m n R) : A.transpose.transpose = A := rfl

end basic

section smul
variable [Zero R] [SMulZeroClass S R]

instance : SMulZeroClass S (FMat m n R) where
  smul c := map₀ _ (smul_zero c)
  smul_zero c := ext fun _ _ => smul_zero c

@[simp] theorem smul_apply (c : S) (A : FMat m n R) (i j) :
    (c • A) i j = c • A i j := rfl

theorem mat_smul (c : S) (A : FMat m n R) : (c • A).mat = c • A.mat := rfl

@[simp] theorem slice_smul (c : S) (A : FMat m n R) :
    (c • A).slice s t = c • A.slice s t := rfl
theorem Rows.smul {A : FMat m n R}
    (hA : A.Rows s) (c : S) : (c • A).Rows s :=
  fun _ _ h => by rw [smul_apply, hA h, smul_zero]

theorem Cols.smul {A : FMat m n R}
    (hA : A.Cols t) (c : S) : (c • A).Cols t :=
  fun _ _ h => by rw [smul_apply, hA h, smul_zero]

theorem On.smul {A : FMat m n R}
    (hA : A.On s t) (c : S) : (c • A).On s t :=
  ⟨.smul hA.1 c, .smul hA.2 c⟩

theorem In.smul {A : FMat m m R}
    (hA : A.In s) (c : S) : (c • A).In s :=
  On.smul hA c

end smul

instance [Zero S] [Zero R] [SMulWithZero S R] : SMulWithZero S (FMat m n R) where
  zero_smul _ := ext fun _ _ => zero_smul _ _

section add
variable [AddCommMonoid R]

instance : Add (FMat m n R) := ⟨map₂ (· + ·) (add_zero _)⟩

@[simp] theorem add_apply (A B : FMat m n R) (i j) :
    (A + B) i j = A i j + B i j := rfl

theorem mat_add (A B : FMat m n R) : (A + B).mat = A.mat + B.mat := rfl

@[simp] theorem slice_add (A B : FMat m n R) :
    (A + B).slice s t = A.slice s t + B.slice s t := rfl

theorem Rows.add {A B : FMat m n R}
    (hA : A.Rows s) (hB : B.Rows s) : (A + B).Rows s :=
  fun _ _ h => by rw [add_apply, hA h, hB h, add_zero]

theorem Cols.add {A B : FMat m n R}
    (hA : A.Cols t) (hB : B.Cols t) : (A + B).Cols t :=
  fun _ _ h => by rw [add_apply, hA h, hB h, add_zero]

theorem On.add {A B : FMat m n R}
    (hA : A.On s t) (hB : B.On s t) : (A + B).On s t :=
  ⟨.add hA.1 hB.1, .add hA.2 hB.2⟩

theorem In.add {A B : FMat m m R}
    (hA : A.In s) (hB : B.In s) : (A + B).In s :=
  On.add hA hB

instance : AddCommMonoid (FMat m n R) :=
  fast_instance% mat_injective.addCommMonoid mat rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance [Semiring S] [Module S R] : Module S (FMat m n R) :=
  fast_instance% Function.Injective.module S
    (⟨⟨mat, rfl⟩, fun _ _ => rfl⟩ : FMat m n R →+ Matrix m n R)
    mat_injective (fun _ _ => rfl)
instance [Semiring S] [Semiring K] [Module S R] [Module K R]
    [SMul S K] [IsScalarTower S K R] : IsScalarTower S K (FMat m n R) :=
  ⟨fun _ _ _ => ext fun _ _ => smul_assoc ..⟩

instance [Semiring S] [Semiring K] [Module S R] [Module K R]
    [SMulCommClass S K R] : SMulCommClass S K (FMat m n R) :=
  ⟨fun _ _ _ => ext fun _ _ => smul_comm ..⟩

variable {ι : Type*} (u : Finset ι) (f : ι → FMat m n R)

theorem mat_sum : (∑ i ∈ u, f i).mat = ∑ i ∈ u, (f i).mat := by
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mat_zero]
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, mat_add, ih]

@[simp] theorem sum_apply (i j) :
    (∑ k ∈ u, f k) i j = ∑ k ∈ u, f k i j := by
  rw [mat_sum, Matrix.sum_apply]

@[simp] theorem slice_sum :
    (∑ k ∈ u, f k).slice s t = ∑ k ∈ u, (f k).slice s t := by
  ext
  simp [Matrix.sum_apply]

theorem Rows.sum {f : ι → FMat m n R} {u : Finset ι}
    (h : ∀ i ∈ u, (f i).Rows s) : (∑ i ∈ u, f i).Rows s := by
  intro i j hi
  rw [sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hi

theorem Cols.sum {f : ι → FMat m n R} {u : Finset ι}
    (h : ∀ i ∈ u, (f i).Cols t) : (∑ i ∈ u, f i).Cols t := by
  intro i j hi
  rw [sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hi

theorem On.sum {f : ι → FMat m n R} {u : Finset ι}
    (h : ∀ i ∈ u, (f i).On s t) : (∑ i ∈ u, f i).On s t :=
  ⟨.sum fun i hi => (h i hi).1, .sum fun i hi => (h i hi).2⟩

theorem In.sum {f : ι → FMat m m R} {u : Finset ι}
    (h : ∀ i ∈ u, (f i).In s) : (∑ i ∈ u, f i).In s :=
  On.sum h

end add

section group
variable [AddCommGroup R]

instance : Neg (FMat m n R) := ⟨map₀ (- ·) neg_zero⟩

@[simp] theorem neg_apply (A : FMat m n R) (i j) :
    (-A) i j = -A i j := rfl

theorem mat_neg (A : FMat m n R) : (-A).mat = -A.mat := rfl

@[simp] theorem slice_neg (A : FMat m n R) :
    (-A).slice s t = -A.slice s t := rfl

theorem Rows.neg {A : FMat m n R}
    (hA : A.Rows s) : (-A).Rows s :=
  fun _ _ h => by rw [neg_apply, hA h, neg_zero]

theorem Cols.neg {A : FMat m n R}
    (hA : A.Cols t) : (-A).Cols t :=
  fun _ _ h => by rw [neg_apply, hA h, neg_zero]

theorem On.neg {A : FMat m n R}
    (hA : A.On s t) : (-A).On s t :=
  ⟨.neg hA.1, .neg hA.2⟩

theorem In.neg {A : FMat m m R}
    (hA : A.In s) : (-A).In s :=
  On.neg hA

instance : Sub (FMat m n R) := ⟨map₂ (· - ·) (sub_zero _)⟩

@[simp] theorem sub_apply (A B : FMat m n R) (i j) :
    (A - B) i j = A i j - B i j := rfl

theorem mat_sub (A B : FMat m n R) : (A - B).mat = A.mat - B.mat := rfl

@[simp] theorem slice_sub (A B : FMat m n R) :
    (A - B).slice s t = A.slice s t - B.slice s t := rfl

theorem Rows.sub {A B : FMat m n R}
    (hA : A.Rows s) (hB : B.Rows s) : (A - B).Rows s :=
  fun _ _ h => by rw [sub_apply, hA h, hB h, sub_zero]

theorem Cols.sub {A B : FMat m n R}
    (hA : A.Cols t) (hB : B.Cols t) : (A - B).Cols t :=
  fun _ _ h => by rw [sub_apply, hA h, hB h, sub_zero]

theorem On.sub {A B : FMat m n R}
    (hA : A.On s t) (hB : B.On s t) : (A - B).On s t :=
  ⟨.sub hA.1 hB.1, .sub hA.2 hB.2⟩

theorem In.sub {A B : FMat m m R}
    (hA : A.In s) (hB : B.In s) : (A - B).In s :=
  On.sub hA hB

instance : AddCommGroup (FMat m n R) :=
  fast_instance% mat_injective.addCommGroup mat rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end group

section adj
variable [AddCommMonoid R] [StarAddMonoid R]

/-- Adjoint (conjugate transpose). -/
def adj (A : FMat m n R) : FMat n m R :=
  A.transpose.map₀ star (star_zero _)

instance : Star (FMat m m R) := ⟨adj⟩

theorem star_eq_adj (A : FMat m m R) : star A = A.adj := rfl

@[simp] theorem adj_apply (A : FMat m n R) (i j) :
    A.adj i j = star (A j i) := rfl

@[simp] theorem star_apply (A : FMat m m R) (i j) :
    (star A) i j = star (A j i) := rfl

theorem mat_adj (A : FMat m n R) : A.adj.mat = A.mat.conjTranspose := rfl

@[simp] theorem adj_adj (A : FMat m n R) : A.adj.adj = A := by ext; simp

@[simp] theorem adj_zero : (0 : FMat m n R).adj = 0 := by ext; simp

@[simp] theorem adj_add (A B : FMat m n R) : (A + B).adj = A.adj + B.adj := by ext; simp

@[simp] theorem slice_adj (A : FMat m n R) :
    A.adj.slice t s = (A.slice s t).conjTranspose := rfl

instance : StarAddMonoid (FMat m m R) where
  star_involutive _ := adj_adj _
  star_add := adj_add

variable {A : FMat m n R}

theorem Rows.adj (h : A.Rows s) : A.adj.Cols s :=
  fun _ _ hj => by rw [adj_apply, h hj, star_zero]

theorem Cols.adj (h : A.Cols t) : A.adj.Rows t :=
  fun _ _ hi => by rw [adj_apply, h hi, star_zero]

theorem On.adj (h : A.On s t) : A.adj.On t s :=
  ⟨h.2.adj, h.1.adj⟩

theorem In.adj {A : FMat m m R} (h : A.In s) : A.adj.In s :=
  On.adj h

theorem In.star {A : FMat m m R} (h : A.In s) : (star A).In s := h.adj

variable [Semiring S] [StarRing S] [Module S R] [StarModule S R]

@[simp] theorem adj_smul (c : S) (A : FMat m n R) :
    (c • A).adj = star c • A.adj := by ext; simp

instance : StarModule S (FMat m m R) := ⟨adj_smul⟩

end adj

end FMat

end OAI.NumberTheory.BSD
