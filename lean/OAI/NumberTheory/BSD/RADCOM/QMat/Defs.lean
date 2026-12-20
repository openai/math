module
public import Mathlib.Analysis.Quaternion

/-!
# Finitary quaternion matrices

We use rectangular matrices indexed by arbitrary small types, with finite
support even where axis types are infinite. They multiply and have adjoints;
their trace here is the *real* trace.

This file defines basic notation, row and column support, and operations.
See subsequent files for algebraic topology (Frobenius inner product),
the matrix algebra/tensor contraction API, and Hermitian matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion

/-- Quaternion matrices of finite support. -/
structure QMat (ι κ : Type) where
  toMatrix : Matrix ι κ ℍ
  isFinite : ∃ s : Finset ι, ∃ t : Finset κ,
    ∀ ⦃i j⦄, toMatrix i j ≠ 0 → i ∈ s ∧ j ∈ t

/-- Row vectors. Scalar multiplication by quaternions on the left can
be written `QMat.scalar q * v`. -/
abbrev QRow (ι : Type) := QMat Unit ι

/-- Column vectors. -/
abbrev QCol (ι : Type) := QMat ι Unit

namespace QMat

variable {ι κ γ : Type}

instance : CoeFun (QMat ι κ) (fun _ => ι → κ → ℍ) := ⟨fun A => A.toMatrix⟩

theorem toMatrix_injective :
    Function.Injective (toMatrix : QMat ι κ → Matrix ι κ ℍ) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

@[ext] theorem ext {A B : QMat ι κ} (h : ∀ i j, A i j = B i j) : A = B :=
  toMatrix_injective (Matrix.ext h)

/-- The rows that are not identically zero have indices in `s`. -/
def Rows (A : QMat ι κ) (s : Finset ι) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s

/-- The columns that are not identically zero have indices in `t`. -/
def Cols (A : QMat ι κ) (t : Finset κ) : Prop := ∀ ⦃i j⦄, A i j ≠ 0 → j ∈ t

/-- Supported on the given axes. -/
def On (A : QMat ι ι) (s : Finset ι) : Prop := A.Rows s ∧ A.Cols s

theorem exists_rows (A : QMat ι κ) : ∃ s, A.Rows s :=
  let ⟨s, _, h⟩ := A.isFinite; ⟨s, fun _ _ p => (h p).1⟩

theorem exists_cols (A : QMat ι κ) : ∃ t, A.Cols t :=
  let ⟨_, t, h⟩ := A.isFinite; ⟨t, fun _ _ p => (h p).2⟩

theorem exists_on (A : QMat ι ι) : ∃ s, A.On s := by
  classical
  obtain ⟨s, t, h⟩ := A.isFinite
  exact ⟨s ∪ t, fun _ _ p => Finset.mem_union_left _ (h p).1,
    fun _ _ p => Finset.mem_union_right _ (h p).2⟩

section Constructors

open scoped Classical

/-- From a function zero outside a finite rectangle. -/
def of (f : ι → κ → ℍ)
    (h : ∃ s : Finset ι, ∃ t : Finset κ, ∀ ⦃i j⦄, f i j ≠ 0 → i ∈ s ∧ j ∈ t) :

    QMat ι κ := ⟨Matrix.of f, h⟩

@[simp] theorem of_apply (f : ι → κ → ℍ) (h) (i j) : of f h i j = f i j := rfl

/-- Constructor in finite dimensions. -/
def ofMatrix [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) : QMat ι κ :=
  ⟨M, by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    exact ⟨Finset.univ, Finset.univ, by simp⟩⟩

@[simp] theorem ofMatrix_toMatrix [Finite ι] [Finite κ] (A : QMat ι κ) :
    ofMatrix A.toMatrix = A := rfl

@[simp] theorem toMatrix_ofMatrix [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) :
    (ofMatrix M).toMatrix = M := rfl

theorem ofMatrix_apply [Finite ι] [Finite κ] (M : Matrix ι κ ℍ) (i j) :
    ofMatrix M i j = M i j := rfl

/-- Matrix unit times a scalar. -/
def single (i : ι) (j : κ) (q : ℍ) : QMat ι κ :=
  of (fun k l => if k = i ∧ l = j then q else 0)
    ⟨{i}, {j}, by intro k l; split <;> simp_all⟩

theorem single_apply [DecidableEq ι] [DecidableEq κ]
    (i : ι) (j : κ) (q : ℍ) (k l) :
    single i j q k l = if k = i ∧ l = j then q else 0 := by
  unfold single; rw [of_apply]; split <;> rfl

/-- Quaternion as a one-by-one matrix. -/
def scalar (q : ℍ) : QMat Unit Unit := ofMatrix (Matrix.of fun _ _ => q)

@[simp] theorem scalar_apply (q : ℍ) (i j) : scalar q i j = q := rfl

/-- Basis row. -/
def unitRow (i : ι) : QRow ι := single () i 1

/-- Basis column. -/
def unitCol (i : ι) : QCol ι := single i () 1

/-- Coordinate selection matrix: multiply on the left to select rows. -/
def select [Finite ι] (f : ι → κ) : QMat ι κ :=
  of (fun i j => if f i = j then 1 else 0) (by
    let := Fintype.ofFinite ι
    refine ⟨Finset.univ, Finset.univ.image f, ?_⟩
    intro i j
    split
    · rintro -; subst j
      exact ⟨Finset.mem_univ _, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
    · simp)

theorem select_apply [Finite ι] [DecidableEq κ] (f : ι → κ) (i j) :
    select f i j = if f i = j then 1 else 0 := by
  unfold select; rw [of_apply]; split <;> rfl

/-- Local identity on finitely many axes. -/
def diagId (s : Finset ι) : QMat ι ι :=
  of (fun i j => if i ∈ s ∧ i = j then 1 else 0)
    ⟨s, s, by
      intro i j
      split
      · next h => rintro -; exact ⟨h.1, h.2 ▸ h.1⟩
      · simp⟩

theorem diagId_apply [DecidableEq ι] (s : Finset ι) (i j) :
    diagId s i j = if i ∈ s ∧ i = j then 1 else 0 := by
  unfold diagId; rw [of_apply]; split <;> rfl

end Constructors

section Module

/-- Apply a zero-preserving function entrywise. -/
def map (A : QMat ι κ) (f : ℍ → ℍ) (hf : f 0 = 0) : QMat ι κ :=
  of (fun i j => f (A i j)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨s, t, fun _ _ p => h fun hp => p ((congrArg f hp).trans hf)⟩

@[simp] theorem map_apply (A : QMat ι κ) (f : ℍ → ℍ) (hf) (i j) :
    A.map f hf i j = f (A i j) := rfl

instance : Zero (QMat ι κ) := ⟨of (fun _ _ => 0) ⟨∅, ∅, by simp⟩⟩

instance : Add (QMat ι κ) where
  add A B := of (fun i j => A i j + B i j) (by
    classical
    obtain ⟨s, t, h⟩ := A.isFinite
    obtain ⟨s', t', h'⟩ := B.isFinite
    refine ⟨s ∪ s', t ∪ t', ?_⟩
    intro i j p
    by_cases ha : A i j = 0
    · rw [ha, zero_add] at p
      exact ⟨Finset.mem_union_right _ (h' p).1, Finset.mem_union_right _ (h' p).2⟩

    · exact ⟨Finset.mem_union_left _ (h ha).1, Finset.mem_union_left _ (h ha).2⟩)

instance : Neg (QMat ι κ) := ⟨fun A => A.map Neg.neg neg_zero⟩

instance : SMul ℝ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩

instance : SMul ℚ (QMat ι κ) := ⟨fun x A => A.map (x • ·) (smul_zero x)⟩

@[simp] theorem zero_apply (i : ι) (j : κ) : (0 : QMat ι κ) i j = 0 := rfl

@[simp] theorem add_apply (A B : QMat ι κ) (i j) : (A+B) i j = A i j + B i j := rfl

@[simp] theorem neg_apply (A : QMat ι κ) (i j) : (-A) i j = -A i j := rfl

@[simp] theorem smul_apply (x : ℝ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem rat_smul_apply (x : ℚ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

instance : AddCommGroup (QMat ι κ) where
  nsmul n A := A.map (n • ·) (smul_zero n)
  zsmul n A := A.map (n • ·) (smul_zero n)
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  add_comm _ _ := ext fun _ _ => add_comm _ _
  add_zero _ := ext fun _ _ => add_zero _
  zero_add _ := ext fun _ _ => zero_add _
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _

  nsmul_zero _ := ext fun _ _ => zero_smul ℕ _
  nsmul_succ _ _ := ext fun _ _ => succ_nsmul _ _
  zsmul_zero' _ := ext fun _ _ => zero_smul ℤ _
  zsmul_succ' n A := ext fun i j => SubNegMonoid.zsmul_succ' n (A i j)
  zsmul_neg' n A := ext fun i j => SubNegMonoid.zsmul_neg' n (A i j)

@[simp] theorem nsmul_apply (x : ℕ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem zsmul_apply (x : ℤ) (A : QMat ι κ) (i j) :
    (x • A) i j = x • A i j := rfl

@[simp] theorem sub_apply (A B : QMat ι κ) (i j) : (A-B) i j = A i j - B i j := by
  simp only [sub_eq_add_neg, add_apply, neg_apply]

instance : Module ℝ (QMat ι κ) where
  smul_zero r := ext fun _ _ => smul_zero r
  smul_add r A B := ext fun i j => smul_add r (A i j) (B i j)
  one_smul _ := ext fun _ _ => one_smul ℝ _
  mul_smul r s A := ext fun i j => mul_smul r s (A i j)
  zero_smul _ := ext fun _ _ => zero_smul ℝ _
  add_smul r s A := ext fun i j => add_smul r s (A i j)

instance : Module ℚ (QMat ι κ) where
  smul_zero r := ext fun _ _ => smul_zero r
  smul_add r A B := ext fun i j => smul_add r (A i j) (B i j)
  one_smul _ := ext fun _ _ => one_smul ℚ _
  mul_smul r s A := ext fun i j => mul_smul r s (A i j)
  zero_smul _ := ext fun _ _ => zero_smul ℚ _
  add_smul r s A := ext fun i j => add_smul r s (A i j)


end Module

/-- Rectangular multiplication. -/
def mul (A : QMat ι κ) (B : QMat κ γ) : QMat ι γ :=
  of (fun i j => ∑ᶠ k, A i k * B k j) (by
    obtain ⟨s, hA⟩ := A.exists_rows
    obtain ⟨t, hB⟩ := B.exists_cols
    refine ⟨s, t, ?_⟩
    intro i j p
    obtain ⟨k, hk⟩ : ∃ k, A i k * B k j ≠ 0 := by
      by_contra! h
      exact p (by simp only [h, finsum_zero])
    exact ⟨hA (left_ne_zero_of_mul hk), hB (right_ne_zero_of_mul hk)⟩)

/- Same instance structure as Mathlib `Matrix`: rectangular `HMul` and
square `Mul`, defeq. -/
instance : HMul (QMat ι κ) (QMat κ γ) (QMat ι γ) := ⟨mul⟩
instance : Mul (QMat ι ι) := ⟨mul⟩

theorem mul_apply (A : QMat ι κ) (B : QMat κ γ) (i j) :
    (A * B) i j = ∑ᶠ k, A i k * B k j := rfl

instance [Finite ι] : One (QMat ι ι) := ⟨select id⟩

theorem one_apply [Finite ι] [DecidableEq ι] (i j : ι) :
    (1 : QMat ι ι) i j = if i = j then 1 else 0 :=
  select_apply (id : ι → ι) i j

/-- Conjugate transpose. -/
def adj (A : QMat ι κ) : QMat κ ι :=

  of (fun i j => star (A j i)) <|
    let ⟨s, t, h⟩ := A.isFinite
    ⟨t, s, fun _ _ p => (h (star_ne_zero.mp p)).symm⟩

instance : Star (QMat ι ι) := ⟨adj⟩

@[simp] theorem star_eq_adj (A : QMat ι ι) : star A = A.adj := rfl

@[simp] theorem adj_apply (A : QMat ι κ) (i j) :
    A.adj i j = star (A j i) := rfl

/-- Real trace. -/
def tr (A : QMat ι ι) : ℝ := ∑ᶠ i, (A i i).re

/-- All entries belong to the given set (including any zero entries
outside matrix support). -/
def EntriesIn (A : QMat ι κ) {S : Type} [SetLike S ℍ] (s : S) : Prop :=
  ∀ i j, A i j ∈ s

end QMat
end OAI.NumberTheory.BSD.RADCOM
