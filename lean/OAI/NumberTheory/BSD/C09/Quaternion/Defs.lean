module
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.NumberTheory.BSD.C12.QBasis
public import OAI.NumberTheory.BSD.C09.Quaternion.Frobenius
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Real Euclidean geometry and order on quaternionic Hermitian matrices

* `QCol ι` is an abbreviation for `Matrix ι Unit ℍ`, so that all block,
  adjoint and Frobenius-metric operations apply directly to columns.
* `QHerm ι` is bundled (`.m` underlying matrix). Inner product is real.
  Order `≤` (for finite indexing types) is the order on Hermitian forms,
  defined by test against columns written on the **right**. `A.PD` means
  positive definite (strict positivity on nonzero columns).
* Congruence `A.cong B` is `B * A * Bᴴ`. Principal restriction is
  `A.submatrix f` along any index-map, thus including repetition. `A.off f g`
  is arbitrary rectangular restriction of the underlying matrix.
* Determinant `A.det` and its possibly-non-Hermitian counterpart
  `M.qdet` are nonnegative, from realification and fourth root. Inverse
  on Hermitians is by `Ring.inverse`.
* Diagonal in `A.aug x d` is **raw** (`d`), not divided by the rank parameter.
* All matrix norms are Mathlib's Frobenius norm
  (`open scoped Matrix.Norms.Frobenius`).

More theorems are in separate files to keep import footprints small.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

variable {ι κ η : Type*}

namespace OAI.NumberTheory.BSD

abbrev QCol (ι : Type*) := Matrix ι Unit ℍ

namespace QCol

def ofFun (x : ι → ℍ) : QCol ι := Matrix.of fun i _ => x i

@[simp] theorem ofFun_apply (x : ι → ℍ) (i u) : ofFun x i u = x i := rfl

/-- Coordinate column, e.g. for `A.aug (QCol.e i) d`. -/
def e [DecidableEq ι] (i : ι) : QCol ι := ofFun fun j => if j = i then 1 else 0

@[simp] theorem e_apply [DecidableEq ι] (i j : ι) (u) :
    e i j u = if j = i then 1 else 0 := rfl

@[simp] theorem mul_e_apply [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℍ) (j : κ) (i : ι) (u) :
    (A * e j) i u = A i j := by simp [Matrix.mul_apply]

end QCol
end OAI.NumberTheory.BSD

namespace Matrix

open OAI.NumberTheory.BSD

/-- Realification in the standard quaternionic basis. -/
def qreal (A : Matrix ι κ ℍ) : Matrix (ι × Fin 4) (κ × Fin 4) ℝ :=
  of fun i j => ⟪qb i.2, A i.1 j.1 * qb j.2⟫

section
variable [Fintype ι] [Fintype κ] [Fintype η]

/-- Fourth root of the absolute determinant of the realification. -/
def qdet (A : Matrix ι ι ℍ) : ℝ :=
  by classical exact Real.sqrt (Real.sqrt |A.qreal.det|)

theorem qdet_def [DecidableEq ι] (A : Matrix ι ι ℍ) :
    A.qdet = Real.sqrt (Real.sqrt |A.qreal.det|) := by
  unfold qdet
  congr

/-- Real trace. -/
def qtr (A : Matrix ι ι ℍ) : ℝ := A.trace.re

theorem qtr_sum_diag (A : Matrix ι ι ℍ) : A.qtr = ∑ i, (A i i).re := qre_sum _ _

theorem qtr_mul_comm (A : Matrix ι κ ℍ) (B : Matrix κ ι ℍ) :
    (A * B).qtr = (B * A).qtr := by
  simp only [qtr_sum_diag, mul_apply, qre_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => qre_mul_comm _ _

theorem inner_eq_qtr (A B : Matrix ι κ ℍ) :
    ⟪A, B⟫ = (A * Bᴴ).qtr := by
  simp only [qtr_sum_diag, mul_apply, conjTranspose_apply, qre_sum,
    frobenius_inner, Quaternion.inner_def]

theorem inner_eq_qtr' (A B : Matrix ι κ ℍ) :
    ⟪A, B⟫ = (Aᴴ * B).qtr := by
  rw [real_inner_comm, inner_eq_qtr, qtr_mul_comm]

theorem qInner_mul_left (A : Matrix ι κ ℍ) (B : Matrix κ η ℍ) (C : Matrix ι η ℍ) :
    ⟪A * B, C⟫ = ⟪B, Aᴴ * C⟫ := by
  rw [inner_eq_qtr', inner_eq_qtr', conjTranspose_mul, Matrix.mul_assoc]

theorem qInner_mul_right (A : Matrix ι κ ℍ) (B : Matrix κ η ℍ) (C : Matrix ι η ℍ) :
    ⟪A * B, C⟫ = ⟪A, C * Bᴴ⟫ := by
  rw [inner_eq_qtr, inner_eq_qtr, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end
end Matrix

namespace OAI.NumberTheory.BSD

instance starModuleQuat : StarModule ℝ ℍ where
  star_smul a x := by ext <;> simp

structure QHerm (ι : Type*) where
  m : Matrix ι ι ℍ
  herm : mᴴ = m

namespace QHerm

attribute [simp] herm

instance : CoeFun (QHerm ι) fun _ => ι → ι → ℍ := ⟨m⟩

@[ext (iff := false)]
theorem ext {A B : QHerm ι} (h : A.m = B.m) : A = B := by
  cases A; cases B; cases h; rfl

theorem m_injective : Function.Injective (m (ι := ι)) := fun _ _ => ext

theorem star_apply (A : QHerm ι) (i j : ι) : star (A i j) = A j i :=
  congrFun (congrFun A.herm j) i

instance : Zero (QHerm ι) := ⟨⟨0, by simp⟩⟩
instance : Add (QHerm ι) := ⟨fun A B => ⟨A.m + B.m, by simp⟩⟩
instance : Neg (QHerm ι) := ⟨fun A => ⟨- A.m, by simp⟩⟩
instance : Sub (QHerm ι) := ⟨fun A B => ⟨A.m - B.m, by simp⟩⟩
instance : SMul ℕ (QHerm ι) := ⟨fun a A => ⟨a • A.m, by rw [Matrix.conjTranspose_smul, star_trivial, herm]⟩⟩
instance : SMul ℤ (QHerm ι) := ⟨fun a A => ⟨a • A.m, by rw [Matrix.conjTranspose_smul, star_trivial, herm]⟩⟩
instance : SMul ℝ (QHerm ι) := ⟨fun a A => ⟨a • A.m, by rw [Matrix.conjTranspose_smul, star_trivial, herm]⟩⟩

@[simp] theorem zero_m : (0 : QHerm ι).m = 0 := rfl
@[simp] theorem add_m (A B : QHerm ι) : (A + B).m = A.m + B.m := rfl
@[simp] theorem neg_m (A : QHerm ι) : (-A).m = -A.m := rfl
@[simp] theorem sub_m (A B : QHerm ι) : (A - B).m = A.m - B.m := rfl
@[simp] theorem nsmul_m (a : ℕ) (A : QHerm ι) : (a • A).m = a • A.m := rfl
@[simp] theorem zsmul_m (a : ℤ) (A : QHerm ι) : (a • A).m = a • A.m := rfl
@[simp] theorem smul_m (a : ℝ) (A : QHerm ι) : (a • A).m = a • A.m := rfl

instance : Inhabited (QHerm ι) := ⟨0⟩

instance : AddCommGroup (QHerm ι) :=
  Function.Injective.addCommGroup m m_injective rfl add_m neg_m sub_m
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (QHerm ι) :=
  Function.Injective.module ℝ ({ toFun := m, map_zero' := rfl, map_add' := add_m } :
    QHerm ι →+ Matrix ι ι ℍ) m_injective smul_m

def mLinear : QHerm ι →ₗ[ℝ] Matrix ι ι ℍ where
  toFun := m
  map_add' := add_m
  map_smul' := smul_m

@[simp] theorem mLinear_apply (A : QHerm ι) : mLinear A = A.m := rfl

@[simp] theorem sum_m {α} (s : Finset α) (f : α → QHerm ι) :
    (∑ i ∈ s, f i).m = ∑ i ∈ s, (f i).m :=
  map_sum mLinear f s


section
variable [Fintype ι]

instance : FiniteDimensional ℝ (QHerm ι) :=
  .of_injective mLinear m_injective

instance : NormedAddCommGroup (QHerm ι) :=
  fast_instance% NormedAddCommGroup.induced _ _ mLinear m_injective

instance : InnerProductSpace ℝ (QHerm ι) :=
  fast_instance% InnerProductSpace.induced mLinear

theorem norm_m (A : QHerm ι) : ‖A.m‖ = ‖A‖ := rfl

theorem inner_m (A B : QHerm ι) : ⟪A.m, B.m⟫ = ⟪A, B⟫ := rfl

theorem inner_eq_qtr (A B : QHerm ι) : ⟪A, B⟫ = (A.m * B.m).qtr := by
  rw [← inner_m, Matrix.inner_eq_qtr, herm]

instance : MeasurableSpace (QHerm ι) := borel _
instance : BorelSpace (QHerm ι) := ⟨rfl⟩

@[fun_prop] theorem continuous_m : Continuous (m (ι := ι)) :=
  continuous_induced_dom

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → QHerm ι} :
    Continuous f ↔ Continuous (fun x => (f x).m) :=
  continuous_induced_rng

end
instance [DecidableEq ι] : One (QHerm ι) := ⟨⟨1, by simp⟩⟩

@[simp] theorem one_m [DecidableEq ι] : (1 : QHerm ι).m = 1 := rfl

def off (A : QHerm ι) (f : κ → ι) (g : η → ι) : Matrix κ η ℍ :=
  A.m.submatrix f g

@[simp] theorem off_apply (A : QHerm ι) (f : κ → ι) (g : η → ι) (i j) :
    A.off f g i j = A (f i) (g j) := rfl

@[simp] theorem off_conjTranspose (A : QHerm ι) (f : κ → ι) (g : η → ι) :
    (A.off f g)ᴴ = A.off g f := by
  simp only [off, Matrix.conjTranspose_submatrix, herm]

def submatrix (A : QHerm ι) (f : κ → ι) : QHerm κ where
  m := A.m.submatrix f f
  herm := off_conjTranspose A f f

@[simp] theorem submatrix_m (A : QHerm ι) (f : κ → ι) :
    (A.submatrix f).m = A.m.submatrix f f := rfl

def weight (A : QHerm ι) (w : ι → ℝ) : QHerm ι where
  m := Matrix.of fun i j => (w i * w j) • A i j
  herm := by
    ext i j : 1
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_smul,
      star_trivial, star_apply, mul_comm]

@[simp] theorem weight_apply (A : QHerm ι) (w : ι → ℝ) (i j) :
    A.weight w i j = (w i * w j) • A i j := rfl

def diag (A : QHerm ι) (i : ι) : ℝ := (A i i).re

@[simp] theorem coe_diag (A : QHerm ι) (i : ι) : (A.diag i : ℍ) = A i i :=
  (Quaternion.star_eq_self.mp (A.star_apply i i)).symm

def diagonal [DecidableEq ι] (d : ι → ℝ) : QHerm ι where
  m := Matrix.diagonal (fun i => (d i : ℍ))
  herm := by
    ext i j : 1
    by_cases h : i = j
    · subst j; simp
    · simp [h, Ne.symm h]

@[simp] theorem diagonal_m [DecidableEq ι] (d : ι → ℝ) :
    (diagonal d).m = Matrix.diagonal (fun i => (d i : ℍ)) := rfl

@[simp] theorem diag_diagonal [DecidableEq ι] (d : ι → ℝ) :
    (diagonal d).diag = d := by ext; simp [diag]

def block (A : QHerm ι) (B : Matrix ι κ ℍ) (C : QHerm κ) : QHerm (ι ⊕ κ) where
  m := Matrix.fromBlocks A.m B Bᴴ C.m
  herm := by simp [Matrix.fromBlocks_conjTranspose]

@[simp] theorem block_m (A : QHerm ι) (B : Matrix ι κ ℍ) (C : QHerm κ) :
    (block A B C).m = Matrix.fromBlocks A.m B Bᴴ C.m := rfl

/-- Scalar one-by-one block. -/
def scalar (d : ℝ) : QHerm Unit where
  m := Matrix.of (fun _ _ => (d : ℍ))
  herm := by ext i j : 1; simp

@[simp] theorem scalar_apply (d : ℝ) (i j) : scalar d i j = (d : ℍ) := rfl

def aug (A : QHerm ι) (x : QCol ι) (d : ℝ) : QHerm (ι ⊕ Unit) :=
  A.block x (scalar d)

@[simp] theorem aug_m (A : QHerm ι) (x : QCol ι) (d : ℝ) :
    (A.aug x d).m = Matrix.fromBlocks A.m x xᴴ (scalar d).m := rfl

def rankOne (x : QCol ι) : QHerm ι where
  m := x * xᴴ
  herm := by simp

@[simp] theorem rankOne_m (x : QCol ι) : (rankOne x).m = x * xᴴ := rfl

variable [Fintype ι]

def trace (A : QHerm ι) : ℝ := A.m.qtr

def cong (A : QHerm ι) (B : Matrix κ ι ℍ) : QHerm κ where
  m := B * A.m * Bᴴ
  herm := by simp [Matrix.mul_assoc]

@[simp] theorem cong_m (A : QHerm ι) (B : Matrix κ ι ℍ) :
    (A.cong B).m = B * A.m * Bᴴ := rfl

instance [DecidableEq ι] : Inv (QHerm ι) :=
  ⟨fun A => ⟨Ring.inverse A.m, IsSelfAdjoint.ringInverse A.herm⟩⟩

theorem inv_m [DecidableEq ι] (A : QHerm ι) :
    (A⁻¹).m = Ring.inverse A.m := rfl

def det (A : QHerm ι) : ℝ := A.m.qdet

def eval (A : QHerm ι) (x : QCol ι) : ℝ := ⟪x, A.m * x⟫

theorem eval_eq_inner (A : QHerm ι) (x : QCol ι) :
    A.eval x = ⟪x, A.m * x⟫ := rfl

theorem coe_eval (A : QHerm ι) (x : QCol ι) :
    (A.eval x : ℍ) = (xᴴ * A.m * x) () () := by
  have h : xᴴ * A.m * x = (A.cong (xᴴ)).m := by simp
  rw [eval_eq_inner, Matrix.inner_eq_qtr', ← Matrix.mul_assoc, h, Matrix.qtr_sum_diag,
    Fintype.sum_unique]
  exact coe_diag _ _

@[simp] theorem inner_rankOne (A : QHerm ι) (x : QCol ι) :
    ⟪A, rankOne x⟫ = A.eval x := by
  rw [← inner_m, rankOne_m, real_inner_comm, Matrix.qInner_mul_right,
    Matrix.conjTranspose_conjTranspose, eval_eq_inner]

theorem rankOne_inner (x : QCol ι) (A : QHerm ι) :
    ⟪rankOne x, A⟫ = A.eval x := (real_inner_comm ..).trans (inner_rankOne ..)

theorem inner_symm (A : QHerm ι) (x y : QCol ι) :
    ⟪x, A.m * y⟫ = ⟪y, A.m * x⟫ := by
  rw [real_inner_comm, Matrix.qInner_mul_left, herm]

theorem eval_add_vec (A : QHerm ι) (x y : QCol ι) :
    A.eval (x + y) = A.eval x + A.eval y + 2 * ⟪x, A.m * y⟫ := by
  simp only [eval, Matrix.mul_add, inner_add_left, inner_add_right, A.inner_symm y x]
  ring

theorem ext_eval {A B : QHerm ι} (h : ∀ x, A.eval x = B.eval x) : A = B := by
  classical
  have he (y : QCol ι) : A.m * y = B.m * y := by
    apply ext_inner_left ℝ
    intro x
    have e := h (x + y)
    rw [eval_add_vec, eval_add_vec, h x, h y] at e
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (add_left_cancel e)
  apply ext
  apply Matrix.ext; intro i j
  simpa using congrArg (fun z => z i ()) (he (QCol.e j))

@[simp] theorem eval_zero (x : QCol ι) : (0 : QHerm ι).eval x = 0 := by
  simp [← inner_rankOne]

@[simp] theorem eval_add (A B : QHerm ι) (x : QCol ι) :
    (A + B).eval x = A.eval x + B.eval x := by
  rw [← inner_rankOne, inner_add_left, inner_rankOne, inner_rankOne]

@[simp] theorem eval_neg (A : QHerm ι) (x : QCol ι) :
    (-A).eval x = - A.eval x := by
  rw [← inner_rankOne, inner_neg_left, inner_rankOne]

@[simp] theorem eval_sub (A B : QHerm ι) (x : QCol ι) :
    (A - B).eval x = A.eval x - B.eval x := by
  rw [← inner_rankOne, inner_sub_left, inner_rankOne, inner_rankOne]

@[simp] theorem eval_smul (r : ℝ) (A : QHerm ι) (x : QCol ι) :
    (r • A).eval x = r * A.eval x := by
  rw [← inner_rankOne, real_inner_smul_left, inner_rankOne]

@[simp] theorem eval_one [DecidableEq ι] (x : QCol ι) :
    (1 : QHerm ι).eval x = ‖x‖ ^ 2 := by
  rw [eval, one_m, Matrix.one_mul, real_inner_self_eq_norm_sq]

@[simp] theorem eval_zero_vec (A : QHerm ι) : A.eval 0 = 0 := inner_zero_left _

instance : PartialOrder (QHerm ι) where
  le A B := ∀ x, A.eval x ≤ B.eval x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g x := (h x).trans (g x)
  le_antisymm _ _ h g := ext_eval fun x => (h x).antisymm (g x)

def PD (A : QHerm ι) : Prop := ∀ x : QCol ι, x ≠ 0 → 0 < A.eval x

theorem le_iff {A B : QHerm ι} : A ≤ B ↔ ∀ x, A.eval x ≤ B.eval x := Iff.rfl

theorem nonneg_iff {A : QHerm ι} : 0 ≤ A ↔ ∀ x, 0 ≤ A.eval x := by
  rw [le_iff]; simp only [eval_zero]

theorem PD.nonneg {A : QHerm ι} (ha : A.PD) : 0 ≤ A := by
  rw [nonneg_iff]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (ha x hx).le

theorem pd_one [DecidableEq ι] : (1 : QHerm ι).PD := by
  intro x hx
  rw [eval_one]
  exact pow_pos (norm_pos_iff.mpr hx) _

instance : IsOrderedAddMonoid (QHerm ι) where
  add_le_add_left _ _ h _ _ := by simp only [eval_add]; gcongr; exact h _

instance : IsOrderedModule ℝ (QHerm ι) :=
  .of_smul_nonneg fun a ha A h => nonneg_iff.mpr fun x => by
    rw [eval_smul]; exact mul_nonneg ha (nonneg_iff.mp h x)

instance [DecidableEq ι] : ZeroLEOneClass (QHerm ι) where
  zero_le_one := pd_one.nonneg

instance : OrderClosedTopology (QHerm ι) where
  isClosed_le' := by
    simp only [le_iff, ← inner_rankOne, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le
      (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)

end QHerm
end OAI.NumberTheory.BSD

namespace OAI.NumberTheory.BSD

variable {R : Type*}

instance matrixMeasure [MeasurableSpace R] : MeasurableSpace (Matrix ι κ R) :=
  inferInstanceAs (MeasurableSpace (ι → κ → R))

variable [Countable ι] [Countable κ] [TopologicalSpace R] [SecondCountableTopology R]

instance matrixSecondCountable : SecondCountableTopology (Matrix ι κ R) :=
  inferInstanceAs (SecondCountableTopology (ι → κ → R))

instance matrixBorel [MeasurableSpace R] [BorelSpace R] : BorelSpace (Matrix ι κ R) :=
  inferInstanceAs (BorelSpace (ι → κ → R))

end OAI.NumberTheory.BSD
