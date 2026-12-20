module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Star.Module

/-!
# Bundled Hermitian matrices

Common API for matrix widths, Gram matrices and their forms.
The order is the *semidefinite* order; use `A.PD` (not `0 < A`) for positive definiteness.

Axes need not be finite unless required. No Fintype/DecidableEq parameters to the type;
operations like determinant just take [Finite], with bridge lemmas to explicit matrix expressions.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

/-- Hermitian (symmetric when star trivial) matrices on axes `ι`, over `R`. -/
structure Herm (ι R : Type*) [Star R] where
  mat : Matrix ι ι R
  herm : mat.IsHermitian

namespace Herm

variable {ι κ σ R S T : Type*}
open scoped Matrix

section
variable [Star R]

theorem mat_injective : Function.Injective (mat : Herm ι R → _) := by
  rintro ⟨a, _⟩ ⟨b, _⟩ rfl; rfl

@[simp]
theorem mat_inj {A B : Herm ι R} : A.mat = B.mat ↔ A = B := mat_injective.eq_iff

instance : CoeFun (Herm ι R) (fun _ => ι → ι → R) := ⟨mat⟩

@[ext] theorem ext {A B : Herm ι R} (h : ∀ i j, A i j = B i j) : A = B :=
  mat_injective (Matrix.ext h)

theorem swap (A : Herm ι R) (i j : ι) : star (A i j) = A j i := A.herm.apply _ _

@[simp] theorem conjTranspose_mat (A : Herm ι R) : A.matᴴ = A.mat := A.herm

theorem symm [TrivialStar R] (A : Herm ι R) (i j : ι) : A i j = A j i := by
  simpa using A.swap i j

@[simp] theorem transpose_mat [TrivialStar R] (A : Herm ι R) : A.matᵀ = A.mat :=
  Matrix.ext fun _ _ => A.symm _ _

instance [Subsingleton R] : Subsingleton (Herm ι R) :=
  ⟨fun _ _ => ext fun _ _ => Subsingleton.elim _ _⟩

instance [IsEmpty ι] : Subsingleton (Herm ι R) :=
  ⟨fun _ _ => ext fun i => isEmptyElim i⟩
end

section Scalar
variable [Star R] [Star S] [TrivialStar S] [SMul S R] [StarModule S R]

instance : SMul S (Herm ι R) where
  smul c A := ⟨c • A.mat, A.herm.smul (.all _)⟩

@[simp] theorem mat_smul (c : S) (A : Herm ι R) : (c • A).mat = c • A.mat := rfl

theorem smul_apply (c : S) (A : Herm ι R) (i j : ι) : (c • A) i j = c • A i j := rfl

end Scalar

section Add
variable [AddCommGroup R] [StarAddMonoid R]

instance : Zero (Herm ι R) := ⟨⟨0, Matrix.isHermitian_zero⟩⟩
instance : Inhabited (Herm ι R) := ⟨0⟩
instance : Add (Herm ι R) := ⟨fun A B => ⟨_, A.herm.add B.herm⟩⟩
instance : Neg (Herm ι R) := ⟨fun A => ⟨_, A.herm.neg⟩⟩
instance : Sub (Herm ι R) := ⟨fun A B => ⟨_, A.herm.sub B.herm⟩⟩

@[simp] theorem mat_zero : (0 : Herm ι R).mat = 0 := rfl
@[simp] theorem mat_add (A B : Herm ι R) : (A+B).mat = A.mat + B.mat := rfl
@[simp] theorem mat_neg (A : Herm ι R) : (-A).mat = -A.mat := rfl
@[simp] theorem mat_sub (A B : Herm ι R) : (A-B).mat = A.mat - B.mat := rfl

theorem zero_apply (i j : ι) : (0 : Herm ι R) i j = 0 := rfl
theorem add_apply (A B : Herm ι R) (i j : ι) : (A+B) i j = A i j + B i j := rfl
theorem neg_apply (A : Herm ι R) (i j : ι) : (-A) i j = -A i j := rfl
theorem sub_apply (A B : Herm ι R) (i j : ι) : (A-B) i j = A i j - B i j := rfl

instance : AddCommGroup (Herm ι R) :=
  mat_injective.addCommGroup mat mat_zero mat_add mat_neg mat_sub
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Additive embedding into matrices. -/
def matAdd : Herm ι R →+ Matrix ι ι R := ⟨⟨mat, rfl⟩, mat_add⟩

@[simp] theorem matAdd_apply (A : Herm ι R) : matAdd A = A.mat := rfl

@[simp] theorem mat_sum {I : Type*} (s : Finset I) (f : I → Herm ι R) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := map_sum matAdd f s

variable (S) [Semiring S] [Star S] [TrivialStar S] [Module S R] [StarModule S R]

instance : Module S (Herm ι R) :=
  Function.Injective.module S matAdd mat_injective mat_smul

/-- Linear embedding into matrices. -/
def matLin : Herm ι R →ₗ[S] Matrix ι ι R := ⟨⟨mat, mat_add⟩, fun _ _ => rfl⟩

@[simp] theorem matLin_apply (A : Herm ι R) : matLin S A = A.mat := rfl

end Add

section One
variable [Ring R] [StarRing R]

open Classical in
instance : One (Herm ι R) := ⟨⟨1, Matrix.isHermitian_one⟩⟩

@[simp] theorem mat_one [d : DecidableEq ι] : (1 : Herm ι R).mat = 1 := by
  obtain rfl : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  rfl

theorem one_apply [DecidableEq ι] (i j : ι) :
    (1 : Herm ι R) i j = if i = j then 1 else 0 := by
  rw [mat_one, Matrix.one_apply]

instance [Nontrivial R] [Nonempty ι] : Nontrivial (Herm ι R) := by
  classical
  inhabit ι
  exact ⟨0, 1, fun h => zero_ne_one (α := R) (by rw [← zero_apply (default : ι) default, h, one_apply, ite_eq_left rfl])⟩
end One

section Shape
variable [Star R]

/-- Restriction/reindexing along a map of axes. -/
def res (A : Herm ι R) (f : κ → ι) : Herm κ R :=
  ⟨_, A.herm.submatrix f⟩

@[simp] theorem mat_res (A : Herm ι R) (f : κ → ι) :
    (A.res f).mat = A.mat.submatrix f f := rfl

theorem res_apply (A : Herm ι R) (f : κ → ι) (i j : κ) :
    A.res f i j = A (f i) (f j) := rfl

/-- Covariant reindexing along an equivalence. -/
def reindex (A : Herm ι R) (e : ι ≃ κ) : Herm κ R := A.res e.symm

@[simp] theorem mat_reindex (A : Herm ι R) (e : ι ≃ κ) :
    (A.reindex e).mat = Matrix.reindex e e A.mat := rfl

theorem reindex_apply (A : Herm ι R) (e : ι ≃ κ) (i j : κ) :
    A.reindex e i j = A (e.symm i) (e.symm j) := rfl

variable [Star S]

/-- Change coefficients. -/
def map (A : Herm ι R) (f : R → S) (hf : Function.Semiconj f star star) : Herm ι S :=
  ⟨_, A.herm.map f hf⟩

@[simp] theorem mat_map (A : Herm ι R) (f : R → S) (hf : Function.Semiconj f star star) :
    (A.map f hf).mat = A.mat.map f := rfl

theorem map_apply (A : Herm ι R) (f : R → S) (hf : Function.Semiconj f star star) (i j : ι) :
    A.map f hf i j = f (A i j) := rfl

end Shape

section Change
variable [CommRing R] [StarRing R]
variable (S) [Ring S] [StarRing S] [Algebra R S] [StarModule R S]

/-- Cast coefficients to an algebra. -/
def cast (A : Herm ι R) : Herm ι S :=
  A.map (algebraMap R S) algebraMap_star_comm

@[simp] theorem mat_cast (A : Herm ι R) :
    (A.cast S).mat = A.mat.map (algebraMap R S) := rfl

theorem cast_apply (A : Herm ι R) (i j : ι) :
    A.cast S i j = algebraMap R S (A i j) := rfl
end Change

section Ring
variable [Ring R] [StarRing R]

/-- Hermitian block matrix. -/
def fromBlocks (A : Herm ι R) (B : Matrix ι κ R) (D : Herm κ R) : Herm (ι ⊕ κ) R :=
  ⟨_, A.herm.fromBlocks (rfl : Bᴴ = _) D.herm⟩

@[simp] theorem mat_fromBlocks (A : Herm ι R) (B : Matrix ι κ R) (D : Herm κ R) :
    (fromBlocks A B D).mat = Matrix.fromBlocks A.mat B Bᴴ D.mat := rfl

/-- Block diagonal. -/
def block (A : Herm ι R) (B : Herm κ R) : Herm (ι ⊕ κ) R :=
  ⟨_, A.herm.fromBlocks Matrix.conjTranspose_zero B.herm⟩

@[simp] theorem mat_block (A : Herm ι R) (B : Herm κ R) :
    (A.block B).mat = Matrix.fromBlocks A.mat 0 0 B.mat := rfl

open Classical in
/-- Diagonal when star is trivial. -/
def diag [TrivialStar R] (d : ι → R) : Herm ι R :=
  ⟨_, Matrix.isHermitian_diagonal d⟩

@[simp] theorem mat_diag [TrivialStar R] [d : DecidableEq ι] (v : ι → R) :
    (diag v).mat = Matrix.diagonal v := by
  obtain rfl : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  rfl

theorem diag_apply [TrivialStar R] [DecidableEq ι] (v : ι → R) (i j : ι) :
    diag v i j = if i = j then v i else 0 := by
  rw [mat_diag, Matrix.diagonal_apply]

/-- Outer square of a column. -/
def outer (v : ι → R) : Herm ι R :=
  ⟨Matrix.vecMulVec v (star v), by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]⟩

@[simp] theorem mat_outer (v : ι → R) : (outer v).mat = Matrix.vecMulVec v (star v) := rfl

theorem outer_apply (v : ι → R) (i j : ι) : outer v i j = v i * star (v j) := rfl

/-- Pushforward by rectangular matrix, i.e. `M A Mᴴ`. -/
def push [Finite ι] (A : Herm ι R) (M : Matrix κ ι R) : Herm κ R :=
  letI := Fintype.ofFinite ι
  ⟨_, Matrix.isHermitian_mul_mul_conjTranspose M A.herm⟩

@[simp] theorem mat_push [g : Fintype ι] (A : Herm ι R) (M : Matrix κ ι R) :
    (A.push M).mat = M * A.mat * Mᴴ := by
  dsimp only [push]
  rw [show Fintype.ofFinite ι = g from Subsingleton.elim ..]

open Classical in
/-- Equivalence specifying the complement axes for padding. -/
def padEquiv (e : ι ↪ κ) : ι ⊕ {x // x ∉ Set.range e} ≃ κ :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl fun x => x ∈ Set.range e)

@[simp] theorem padEquiv_inl (e : ι ↪ κ) (i : ι) : padEquiv e (.inl i) = e i := by
  simp [padEquiv]

@[simp] theorem padEquiv_inr (e : ι ↪ κ) (x : {x // x ∉ Set.range e}) :
    padEquiv e (.inr x) = x := by simp [padEquiv]

@[simp] theorem padEquiv_symm_in (e : ι ↪ κ) (i : ι) :
    (padEquiv e).symm (e i) = .inl i := by
  rw [Equiv.symm_apply_eq, padEquiv_inl]

theorem padEquiv_symm_out (e : ι ↪ κ) {x : κ} (hx : x ∉ Set.range e) :
    (padEquiv e).symm x = .inr ⟨x, hx⟩ := by
  rw [Equiv.symm_apply_eq, padEquiv_inr]

/-- Pad with zeros along an embedding of axes. -/
def pad (A : Herm ι R) (e : ι ↪ κ) : Herm κ R :=
  (A.block 0).reindex (padEquiv e)

@[simp] theorem pad_in (A : Herm ι R) (e : ι ↪ κ) (i j : ι) :
    A.pad e (e i) (e j) = A i j := by
  simp [pad]

theorem pad_out_left (A : Herm ι R) (e : ι ↪ κ) {x : κ} (hx : x ∉ Set.range e) (y : κ) :
    A.pad e x y = 0 := by
  rw [pad, reindex_apply, padEquiv_symm_out e hx]
  cases (padEquiv e).symm y <;> rfl

theorem pad_out_right (A : Herm ι R) (e : ι ↪ κ) (x : κ) {y : κ} (hy : y ∉ Set.range e) :
    A.pad e x y = 0 := by
  rw [← swap, pad_out_left _ _ hy, star_zero]

/-- Quadratic form on columns. -/
def quad [Finite ι] (A : Herm ι R) (v : ι → R) : R :=
  letI := Fintype.ofFinite ι
  star v ⬝ᵥ (A.mat *ᵥ v)

theorem quad_eq [g : Fintype ι] (A : Herm ι R) (v : ι → R) :
    A.quad v = star v ⬝ᵥ (A.mat *ᵥ v) := by
  unfold quad
  rw [show Fintype.ofFinite ι = g from Subsingleton.elim ..]

/-- Trace. -/
def trace [Finite ι] (A : Herm ι R) : R :=
  letI := Fintype.ofFinite ι
  A.mat.trace

theorem trace_eq [g : Fintype ι] (A : Herm ι R) : A.trace = A.mat.trace := by
  unfold trace
  rw [show Fintype.ofFinite ι = g from Subsingleton.elim ..]

end Ring

section Commutative
variable [CommRing R] [StarRing R]

open Classical in
instance [Finite ι] : Inv (Herm ι R) :=
  letI := Fintype.ofFinite ι
  ⟨fun A => ⟨_, A.herm.inv⟩⟩

@[simp] theorem mat_inv [g : Fintype ι] [d : DecidableEq ι] (A : Herm ι R) :
    A⁻¹.mat = A.mat⁻¹ := by
  obtain rfl : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  conv => rhs; rw [show g = Fintype.ofFinite ι from Subsingleton.elim ..]
  rfl

open Classical in
/-- Determinant. -/
def det [Finite ι] (A : Herm ι R) : R :=
  letI := Fintype.ofFinite ι
  A.mat.det

theorem det_eq [g : Fintype ι] [d : DecidableEq ι] (A : Herm ι R) :
    A.det = A.mat.det := by
  obtain rfl : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  conv => rhs; rw [show g = Fintype.ofFinite ι from Subsingleton.elim ..]
  rfl
end Commutative

/-- Span of a column. -/
def span [Finite ι] [Field R] [StarRing R] (A : Herm ι R) (v : ι → R) : R :=
  ((A⁻¹).quad v)⁻¹

section Order
variable [Ring R] [StarRing R] [PartialOrder R]

/-- Positive definite. -/
def PD (A : Herm ι R) : Prop := A.mat.PosDef

theorem pd_iff {A : Herm ι R} : A.PD ↔ A.mat.PosDef := .rfl

theorem pd_iff_quad [Finite ι] {A : Herm ι R} :
    A.PD ↔ ∀ ⦃v⦄, v ≠ 0 → 0 < A.quad v := by
  let := Fintype.ofFinite ι
  simp only [quad_eq, pd_iff, Matrix.posDef_iff_dotProduct_mulVec, A.herm, true_and]

theorem PD.quad_pos [Finite ι] {A : Herm ι R} (h : A.PD) {v} (hv : v ≠ 0) :
    0 < A.quad v := pd_iff_quad.mp h hv

instance : LE (Herm ι R) := ⟨fun A B => (B-A).mat.PosSemidef⟩

theorem le_iff {A B : Herm ι R} :
    A ≤ B ↔ (B-A).mat.PosSemidef := .rfl

theorem nonneg_iff {A : Herm ι R} : 0 ≤ A ↔ A.mat.PosSemidef := by rw [le_iff, sub_zero]

theorem PD.nonneg {A : Herm ι R} (h : A.PD) : 0 ≤ A :=
  nonneg_iff.mpr (pd_iff.mp h).posSemidef

theorem nonneg_iff_quad [Finite ι] {A : Herm ι R} :
    0 ≤ A ↔ ∀ v, 0 ≤ A.quad v := by
  let := Fintype.ofFinite ι
  simp only [quad_eq, nonneg_iff, Matrix.posSemidef_iff_dotProduct_mulVec, A.herm, true_and]

theorem quad_nonneg [Finite ι] {A : Herm ι R} (h : 0 ≤ A) (v) :
    0 ≤ A.quad v := nonneg_iff_quad.mp h v

theorem res_nonneg {A : Herm ι R} (h : 0 ≤ A) (f : κ → ι) : 0 ≤ A.res f :=
  nonneg_iff.mpr ((nonneg_iff.mp h).submatrix f)

theorem diag_nonneg {A : Herm ι R} (h : 0 ≤ A) (i) : 0 ≤ A i i :=
  (nonneg_iff.mp h).diag_nonneg

variable [IsOrderedAddMonoid R]

instance : Preorder (Herm ι R) where
  le_refl A := by rw [le_iff, sub_self, mat_zero]; exact Matrix.PosSemidef.zero
  le_trans A B C h k := by
    rw [le_iff, ← sub_add_sub_cancel C B A, mat_add]
    exact (le_iff.mp k).add (le_iff.mp h)

instance : IsOrderedAddMonoid (Herm ι R) where
  add_le_add_left A B h C := by rw [le_iff, add_sub_add_right_eq_sub]; exact h

variable [NoZeroDivisors R] [CharZero R]

theorem antiAux {A : Herm ι R} (h : 0 ≤ A) (k : 0 ≤ -A) : A = 0 := by
  have hd i : A i i = 0 := le_antisymm (neg_nonneg.mp (diag_nonneg k i)) (diag_nonneg h i)
  ext i j
  let f : Bool → ι | false => i | true => j
  let v : Bool → R | false => 1 | true => star (A i j)
  have hp := quad_nonneg (res_nonneg h f) v
  have hn := quad_nonneg (res_nonneg k f) v

  simp [quad_eq, Matrix.mulVec, dotProduct, f, v, hd, ← A.swap i j] at hp hn
  have he := hp.antisymm (by simpa using add_le_add hn (le_refl (A i j * star (A i j))))
  simpa using add_self_eq_zero.mp he.symm

instance : PartialOrder (Herm ι R) where
  le_antisymm A B h k := sub_eq_zero.mp <| antiAux (sub_nonneg.mpr k) (by rwa [neg_sub, sub_nonneg])

end Order

open Classical in
/-- Determinant on the positive definite cone, zero elsewhere. -/
def delta [Finite ι] [CommRing R] [StarRing R] [PartialOrder R] (A : Herm ι R) : R :=
  if A.PD then A.det else 0

theorem PD.delta [Finite ι] [CommRing R] [StarRing R] [PartialOrder R]
    {A : Herm ι R} (h : A.PD) : A.delta = A.det := ite_eq_left h

theorem delta_of_not [Finite ι] [CommRing R] [StarRing R] [PartialOrder R]
    {A : Herm ι R} (h : ¬A.PD) : A.delta = 0 := ite_eq_right h

end Herm
end OAI.NumberTheory.BSD
