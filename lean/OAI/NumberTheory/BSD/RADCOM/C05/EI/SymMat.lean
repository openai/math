module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Real symmetric matrices

`OAI.NumberTheory.BSD.RADCOM.Energy.SymMat ι` is a bundled real symmetric matrix, with Frobenius norm
and Loewner order. `A.mat` is the underlying matrix (no coercion to avoid
instance surprises), `A.dot B` is trace pairing, `A.ev x y` evaluation of
the bilinear form. `xy x y` is symmetric tensor product and `sq x` symmetric
square of a vector (outer product).
-/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.Energy

@[ext]
structure SymMat (ι : Type*) where
  mat : Matrix ι ι ℝ
  isSymm : mat.IsSymm

namespace SymMat

variable {ι : Type*}

theorem mat_injective : Function.Injective (mat (ι := ι)) := fun _ _ h => SymMat.ext h

@[simp] theorem transpose_mat (A : SymMat ι) : A.matᵀ = A.mat := A.isSymm

instance : Zero (SymMat ι) := ⟨⟨0, isSymm_zero⟩⟩
instance [DecidableEq ι] : One (SymMat ι) := ⟨⟨1, isSymm_one⟩⟩
instance : Add (SymMat ι) := ⟨fun A B => ⟨_, A.isSymm.add B.isSymm⟩⟩
instance : Sub (SymMat ι) := ⟨fun A B => ⟨_, A.isSymm.sub B.isSymm⟩⟩
instance : Neg (SymMat ι) := ⟨fun A => ⟨_, A.isSymm.neg⟩⟩
instance : SMul ℕ (SymMat ι) := ⟨fun c A => ⟨_, A.isSymm.smul c⟩⟩
instance : SMul ℤ (SymMat ι) := ⟨fun c A => ⟨_, A.isSymm.smul c⟩⟩
instance : SMul ℝ (SymMat ι) := ⟨fun c A => ⟨_, A.isSymm.smul c⟩⟩

@[simp] theorem mat_zero : (0 : SymMat ι).mat = 0 := rfl
@[simp] theorem mat_one [DecidableEq ι] : (1 : SymMat ι).mat = 1 := rfl
@[simp] theorem mat_add (A B : SymMat ι) : (A + B).mat = A.mat + B.mat := rfl
@[simp] theorem mat_sub (A B : SymMat ι) : (A - B).mat = A.mat - B.mat := rfl
@[simp] theorem mat_neg (A : SymMat ι) : (-A).mat = -A.mat := rfl
@[simp] theorem mat_smul (c : ℝ) (A : SymMat ι) : (c • A).mat = c • A.mat := rfl

instance : AddCommGroup (SymMat ι) := fast_instance%
  mat_injective.addCommGroup mat mat_zero mat_add mat_neg mat_sub
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ (SymMat ι) := fast_instance%
  Function.Injective.module ℝ ⟨⟨mat, mat_zero⟩, mat_add⟩ mat_injective mat_smul

def matL : SymMat ι →ₗ[ℝ] Matrix ι ι ℝ where
  toFun := mat
  map_add' := mat_add
  map_smul' := mat_smul

@[simp] theorem matL_apply (A : SymMat ι) : matL A = A.mat := rfl

@[simp] theorem mat_sum {α : Type*} (s : Finset α) (f : α → SymMat ι) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := map_sum matL f s

/-- Symmetric tensor product. -/
def xy : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] SymMat ι :=
  LinearMap.mk₂ ℝ (fun x y =>
    ⟨(1/2:ℝ) • (vecMulVec x y + vecMulVec y x), by
      rw [Matrix.IsSymm, transpose_smul, transpose_add, transpose_vecMulVec, transpose_vecMulVec,
        add_comm]⟩)
    (by intros; ext; simp [vecMulVec_apply]; ring)
    (by intros; ext; simp; ring)
    (by intros; ext; simp [vecMulVec_apply]; ring)
    (by intros; ext; simp; ring)

/-- Symmetric square. -/
def sq (x : ι → ℝ) : SymMat ι := xy x x

theorem mat_xy (x y : ι → ℝ) :
    (xy x y).mat = (1/2:ℝ) • (vecMulVec x y + vecMulVec y x) := rfl

theorem xy_comm (x y : ι → ℝ) : xy x y = xy y x :=
  mat_injective (by rw [mat_xy, mat_xy, add_comm])

@[simp] theorem xy_self (x : ι → ℝ) : xy x x = sq x := rfl

theorem mat_sq (x : ι → ℝ) : (sq x).mat = vecMulVec x x := by
  rw [sq, mat_xy, ← two_smul ℝ, smul_smul]
  norm_num

variable [Fintype ι]

instance : NormedAddCommGroup (SymMat ι) := fast_instance%
  NormedAddCommGroup.induced _ _ matL mat_injective

instance : NormedSpace ℝ (SymMat ι) := fast_instance%
  NormedSpace.induced ℝ _ _ matL

instance : FiniteDimensional ℝ (SymMat ι) := .of_injective matL mat_injective

@[simp] theorem norm_mat (A : SymMat ι) : ‖A.mat‖ = ‖A‖ := rfl

def dot : SymMat ι →ₗ[ℝ] SymMat ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B => (A.mat * B.mat).trace)
    (by intros; rw [mat_add, Matrix.add_mul, trace_add])
    (by intros; rw [mat_smul, Matrix.smul_mul, trace_smul])
    (by intros; rw [mat_add, Matrix.mul_add, trace_add])
    (by intros; rw [mat_smul, Matrix.mul_smul, trace_smul])

theorem dot_eq (A B : SymMat ι) : A.dot B = (A.mat * B.mat).trace := rfl

theorem dot_comm (A B : SymMat ι) : A.dot B = B.dot A := trace_mul_comm A.mat B.mat

def ev : SymMat ι →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun A :=
    LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ A.mat *ᵥ y)
      (by intros; rw [add_dotProduct]) (by intros; rw [smul_dotProduct])
      (by intros; rw [mulVec_add, dotProduct_add])
      (by intros; rw [mulVec_smul, dotProduct_smul])
  map_add' A B := by
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    simp only [LinearMap.add_apply, LinearMap.mk₂_apply, mat_add, add_mulVec, dotProduct_add]
  map_smul' c A := by
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro y
    simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, mat_smul, smul_mulVec, dotProduct_smul,
      RingHom.id_apply]

theorem ev_eq (A : SymMat ι) (x y : ι → ℝ) : A.ev x y = x ⬝ᵥ A.mat *ᵥ y := rfl

theorem ev_comm (A : SymMat ι) (x y : ι → ℝ) : A.ev x y = A.ev y x := by
  rw [ev_eq, ev_eq, dotProduct_mulVec, ← mulVec_transpose, transpose_mat, dotProduct_comm]

theorem ev_single [DecidableEq ι] (A : SymMat ι) (i j : ι) :
    A.ev (Pi.single i 1) (Pi.single j 1) = A.mat i j := by simp [ev_eq]

theorem dot_xy (A : SymMat ι) (x y : ι → ℝ) : A.dot (xy x y) = A.ev x y := by
  rw [dot_eq, mat_xy, Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, mul_vecMulVec,
    mul_vecMulVec, trace_vecMulVec, trace_vecMulVec, dotProduct_comm _ y, dotProduct_comm _ x,
    ← ev_eq, ← ev_eq, ev_comm _ y, smul_eq_mul]
  ring

theorem xy_dot (x y : ι → ℝ) (A : SymMat ι) : (xy x y).dot A = A.ev x y := by
  rw [dot_comm, dot_xy]

theorem dot_sq (A : SymMat ι) (x : ι → ℝ) : A.dot (sq x) = A.ev x x := dot_xy A x x
theorem sq_dot (x : ι → ℝ) (A : SymMat ι) : (sq x).dot A = A.ev x x := xy_dot x x A

theorem ext_ev {A B : SymMat ι} (h : ∀ x, A.ev x x = B.ev x x) : A = B := by
  have e (x y : ι → ℝ) : A.ev x y = B.ev x y := by
    have t := h (x+y)
    simp only [map_add, LinearMap.add_apply, ev_comm _ y x] at t
    linarith only [t, h x, h y]
  classical
  ext i j
  rw [← ev_single, ← ev_single, e]

instance : PartialOrder (SymMat ι) :=
  .lift (fun A x => A.ev x x) fun _ _ h => ext_ev (congrFun h)

theorem le_iff {A B : SymMat ι} : A ≤ B ↔ ∀ x, A.ev x x ≤ B.ev x x := .rfl

theorem nonneg_iff {A : SymMat ι} : 0 ≤ A ↔ ∀ x, 0 ≤ A.ev x x := by
  simp only [le_iff, map_zero, LinearMap.zero_apply]

instance : IsOrderedAddMonoid (SymMat ι) where
  add_le_add_left A B h C := le_iff.mpr fun x => by
    simp only [map_add, LinearMap.add_apply]
    exact add_le_add_left (le_iff.mp h x) _

instance : IsOrderedModule ℝ (SymMat ι) :=
  .of_smul_nonneg fun c hc A hA => nonneg_iff.mpr fun x => by
    simp only [map_smul, LinearMap.smul_apply]
    exact mul_nonneg hc (nonneg_iff.mp hA x)

instance : OrderClosedTopology (SymMat ι) where
  isClosed_le' := by
    simp only [le_iff, ← sq_dot, Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le
      ((sq x).dot.continuous_of_finiteDimensional.comp continuous_fst)
      ((sq x).dot.continuous_of_finiteDimensional.comp continuous_snd)

def PD (A : SymMat ι) : Prop := ∀ x : ι → ℝ, x ≠ 0 → 0 < A.ev x x

theorem PD.nonneg {A : SymMat ι} (h : A.PD) : 0 ≤ A :=
  nonneg_iff.mpr fun x => by
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · exact (h x hx).le

theorem PD.mono {A B : SymMat ι} (h : A.PD) (h' : A ≤ B) : B.PD :=
  fun x hx => (h x hx).trans_le (le_iff.mp h' x)

@[simp] theorem ev_one [DecidableEq ι] (x y : ι → ℝ) :
    (1 : SymMat ι).ev x y = x ⬝ᵥ y := by rw [ev_eq, mat_one, one_mulVec]

theorem pd_one [DecidableEq ι] : (1 : SymMat ι).PD := fun x hx => by
  rw [ev_one]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm <| mt dotProduct_self_eq_zero.mp hx)

instance [DecidableEq ι] : ZeroLEOneClass (SymMat ι) := ⟨pd_one.nonneg⟩

theorem ev_sq (x y z : ι → ℝ) :
    (sq x).ev y z = (x ⬝ᵥ y) * (x ⬝ᵥ z) := by
  rw [ev_eq, mat_sq, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm y]
  simp

theorem sq_nonneg (x : ι → ℝ) : 0 ≤ sq x :=
  nonneg_iff.mpr fun y => by rw [ev_sq]; exact mul_self_nonneg _

/-- Substitution on vectors `y ↦ P *ᵥ y` gives substitution on forms. -/
def pull {ι' : Type*} (P : Matrix ι ι' ℝ) : SymMat ι →ₗ[ℝ] SymMat ι' where
  toFun A := ⟨Pᵀ * A.mat * P, by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, transpose_mat,
      Matrix.mul_assoc]⟩
  map_add' _ _ := mat_injective (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' _ _ := mat_injective (by simp)

theorem mat_pull {ι' : Type*} (P : Matrix ι ι' ℝ) (A : SymMat ι) :
    (pull P A).mat = Pᵀ * A.mat * P := rfl


variable {ι' : Type*} [Fintype ι']

theorem ev_pull (P : Matrix ι ι' ℝ) (A : SymMat ι) (x y : ι' → ℝ) :
    (pull P A).ev x y = A.ev (P *ᵥ x) (P *ᵥ y) := by
  rw [ev_eq, ev_eq, mat_pull, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

theorem dot_pull (B : SymMat ι') (P : Matrix ι ι' ℝ) (A : SymMat ι) :
    B.dot (pull P A) = (pull Pᵀ B).dot A := by
  rw [dot_eq, dot_eq, mat_pull, mat_pull, transpose_transpose, ← Matrix.mul_assoc,
    trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem pull_mono (P : Matrix ι ι' ℝ) : Monotone (pull P) := by
  intro _ _ h; refine le_iff.mpr fun x => ?_
  rw [ev_pull, ev_pull]
  exact le_iff.mp h _

theorem pull_nonneg (P : Matrix ι ι' ℝ) {A : SymMat ι} (h : 0 ≤ A) :
    0 ≤ pull P A := (map_zero (pull P)) ▸ pull_mono P h

omit [Fintype ι'] in
theorem pull_xy (P : Matrix ι ι' ℝ) (x y : ι → ℝ) :
    pull P (xy x y) = xy (Pᵀ *ᵥ x) (Pᵀ *ᵥ y) := by
  apply mat_injective
  simp only [mat_pull, mat_xy, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, mul_vecMulVec, vecMulVec_mul, mulVec_transpose]

end SymMat
end OAI.NumberTheory.BSD.RADCOM.Energy
