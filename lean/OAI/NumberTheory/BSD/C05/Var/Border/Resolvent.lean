module
public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp

/-! # Resolvent identities for shifts -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Resolvent

open Matrix
open Classical

variable {κ : Type} [Fintype κ]
variable (D X : Herm κ ℝ)

def M : Matrix κ κ ℝ := 1 + X.mat * D.mat

def j : ℝ := (M D X).det

def numerator : Herm κ ℝ := X + D.push X.mat

/-- Resolvent: equals (I + X D)⁻¹ X on the invertible locus. -/
def P : Herm κ ℝ := (numerator D X).push (M D X)⁻¹

structure Ok : Prop where
  pos : 0 < j D X
  nonneg : 0 ≤ numerator D X

theorem M_zero : M D 0 = 1 := by simp [M]

@[simp] theorem j_zero : j D 0 = 1 := by simp [j, M_zero]

@[simp] theorem numerator_zero : numerator D 0 = 0 :=
  Herm.mat_injective (by simp [numerator])

@[simp] theorem P_zero : P D 0 = 0 :=
  Herm.mat_injective (by simp [P])

theorem ok_zero : Ok D 0 := ⟨by simp, by simp⟩

theorem quad (u : κ → ℝ) : D.quad u = u ⬝ᵥ D.mat *ᵥ u := by simp [Herm.quad_eq]

theorem vec (u : κ → ℝ) : u ᵥ* D.mat = D.mat *ᵥ u := by
  simpa using vecMul_transpose D.mat u

theorem swap (u v : κ → ℝ) :
    u ⬝ᵥ D.mat *ᵥ v = (D.mat *ᵥ u) ⬝ᵥ v := by rw [dotProduct_mulVec, vec]

theorem push_nonneg {ι : Type} [Fintype ι] {A : Herm κ ℝ} (h : 0 ≤ A) (Z : Matrix ι κ ℝ) :
    0 ≤ A.push Z := by
  rw [Herm.nonneg_iff, Herm.mat_push]
  exact (Herm.nonneg_iff.mp h).mul_mul_conjTranspose_same _

theorem det_add_vecMulVec (u v : κ → ℝ) :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]

variable {D X}

namespace Ok

variable (h : Ok D X)
include h

theorem P_nonneg : 0 ≤ P D X := push_nonneg h.nonneg _

theorem unit : IsUnit (M D X).det := isUnit_iff_ne_zero.mpr h.pos.ne'

theorem P_mat : (P D X).mat = (M D X)⁻¹ * X.mat := by
  have e : (numerator D X).mat = X.mat * (M D X)ᴴ := by
    simp [numerator, M, Matrix.mul_add, Matrix.mul_assoc]
  rw [P, Herm.mat_push, e, Matrix.mul_assoc, Matrix.mul_assoc X.mat, ← conjTranspose_mul,
    nonsing_inv_mul _ h.unit, conjTranspose_one, Matrix.mul_one]

theorem M_P : M D X * (P D X).mat = X.mat := by
  rw [h.P_mat, ← Matrix.mul_assoc, mul_nonsing_inv _ h.unit, Matrix.one_mul]

theorem M_inv : (M D X)⁻¹ = 1 - (P D X).mat * D.mat := by
  rw [h.P_mat, Matrix.mul_assoc, eq_sub_iff_add_eq]
  calc
    _ = (M D X)⁻¹ * (1 + X.mat * D.mat) := by rw [Matrix.mul_add, Matrix.mul_one]
    _ = 1 := nonsing_inv_mul _ h.unit

theorem P_eq {R : Herm κ ℝ} (eq : M D X * R.mat = X.mat) : P D X = R :=
  Herm.mat_injective (by rw [h.P_mat, ← eq, nonsing_inv_mul_cancel_left _ _ h.unit])

end Ok

section Update

variable {D' X' : Herm κ ℝ} {m d : ℝ} {w r : κ → ℝ}
variable (hm : 0 < m)
variable (hM : M D' X' = M D X + m⁻¹ • vecMulVec (M D X *ᵥ w) r)
variable (hd : d = m + r ⬝ᵥ w)
include hm hM hd

private theorem update_j : j D' X' * m = j D X * d := by
  have eq : M D' X' = M D X * (1 + vecMulVec w (m⁻¹ • r)) := by
    rw [hM, Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, vecMulVec_smul]
  rw [j, j, eq, det_mul, det_add_vecMulVec, smul_dotProduct, smul_eq_mul, hd]
  field_simp

private theorem update_w :
    M D' X' *ᵥ w = (m⁻¹ * d) • (M D X *ᵥ w) := by
  rw [hM, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hd,
    mul_add, inv_mul_cancel₀ hm.ne', add_smul, one_smul, mul_smul]

private theorem update_P (h : Ok D X) (h' : Ok D' X') (hd' : 0 < d)
    (ε : ℝ) (hx : X'.mat =
      X.mat + m⁻¹ • vecMulVec (M D X *ᵥ w) ((P D X).mat *ᵥ r + ε • w)) :
    P D' X' = P D X + (ε * d⁻¹) • Herm.outer w := by
  apply h'.P_eq
  have c : ε * d⁻¹ * (m⁻¹ * d) = m⁻¹ * ε := by field_simp
  rw [Herm.mat_add, Herm.mat_smul, Herm.mat_outer, star_trivial, Matrix.mul_add,
    Matrix.mul_smul, mul_vecMulVec, update_w hm hM hd, smul_vecMulVec,
    smul_smul, c, hM, Matrix.add_mul, h.M_P, Matrix.smul_mul, vecMulVec_mul, vec, hx,
    vecMulVec_add, vecMulVec_smul, smul_add, smul_smul, add_assoc]

end Update

variable (D X)

/-- Updated spectator cost. -/
def toll (u : κ → ℝ) (m : ℝ) : ℝ := m + (P D X).quad u

variable {D X}

namespace Ok

variable (h : Ok D X) (u : κ → ℝ)
include h

theorem toll_pos {m : ℝ} (hm : 0 < m) : 0 < toll D X u m :=
  add_pos_of_pos_of_nonneg hm (Herm.quad_nonneg h.P_nonneg u)

private theorem stab_M (m : ℝ) :
    M (D + m⁻¹ • Herm.outer u) X =
      M D X + m⁻¹ • vecMulVec (M D X *ᵥ ((P D X).mat *ᵥ u)) u := by
  rw [mulVec_mulVec, h.M_P, M, M, Herm.mat_add, Herm.mat_smul, Matrix.mul_add,
    Matrix.mul_smul, Herm.mat_outer, star_trivial, mul_vecMulVec, add_assoc]

variable {m : ℝ} (hm : 0 < m)
include hm

theorem stab_j :
    j (D + m⁻¹ • Herm.outer u) X * m = j D X * toll D X u m :=
  update_j hm (h.stab_M u m) (by rw [toll, quad])

theorem stab : Ok (D + m⁻¹ • Herm.outer u) X := by
  constructor
  · refine pos_of_mul_pos_left ?_ hm.le
    rw [h.stab_j u hm]
    exact mul_pos h.pos (h.toll_pos u hm)
  · have e : numerator (D + m⁻¹ • Herm.outer u) X =
        numerator D X + (m⁻¹ • Herm.outer u).push X.mat :=
      Herm.mat_injective (by simp [numerator, Matrix.mul_add, Matrix.add_mul, add_assoc])
    rw [e]
    exact add_nonneg h.nonneg (push_nonneg
      (Herm.nonneg_iff.mpr ((posSemidef_vecMulVec_self_star u).smul (inv_nonneg.mpr hm.le))) _)

theorem stab_P :
    P (D + m⁻¹ • Herm.outer u) X =
      P D X - (toll D X u m)⁻¹ • Herm.outer ((P D X).mat *ᵥ u) := by
  simpa [sub_eq_add_neg] using update_P hm (h.stab_M u m)
    (by rw [toll, quad]) h (h.stab u hm) (h.toll_pos u hm) (-1) (by simp)

end Ok

variable (D X)

/-- Pull through the resolvent. -/
def pull (v : κ → ℝ) := v - (P D X).mat *ᵥ (D.mat *ᵥ v)

variable {D X}

namespace Ok

variable (h : Ok D X) (v : κ → ℝ)
include h

theorem pull_eq : pull D X v = (M D X)⁻¹ *ᵥ v := by
  rw [h.M_inv, sub_mulVec, one_mulVec, pull, mulVec_mulVec]

theorem M_pull : M D X *ᵥ pull D X v = v := by
  rw [h.pull_eq, mulVec_mulVec, mul_nonsing_inv _ h.unit, one_mulVec]

theorem pull_add (a : κ → ℝ) :
    pull D X (v + X.mat *ᵥ a) = pull D X v + (P D X).mat *ᵥ a := by
  rw [h.pull_eq, mulVec_add, h.pull_eq, mulVec_mulVec, h.P_mat]

private theorem raise_M (l : ℝ) :
    M D (X + l⁻¹ • Herm.outer v) =
      M D X + l⁻¹ • vecMulVec (M D X *ᵥ pull D X v) (D.mat *ᵥ v) := by
  rw [h.M_pull, M, M, Herm.mat_add, Herm.mat_smul, Matrix.add_mul, Matrix.smul_mul,
    Herm.mat_outer, star_trivial, vecMulVec_mul, vec, add_assoc]

variable {l : ℝ} (hl : 0 < l)
include hl

theorem raise_j :
    j D (X + l⁻¹ • Herm.outer v) * l = j D X * (l + (D.mat *ᵥ v) ⬝ᵥ pull D X v) :=
  update_j hl (h.raise_M v l) rfl

variable (h' : Ok D (X + l⁻¹ • Herm.outer v))
include h'

theorem raise_pos : 0 < l + (D.mat *ᵥ v) ⬝ᵥ pull D X v := by
  refine pos_of_mul_pos_right ?_ h.pos.le
  rw [← h.raise_j v hl]
  exact mul_pos h'.pos hl

theorem raise_P :
    P D (X + l⁻¹ • Herm.outer v) =
      P D X + (l + (D.mat *ᵥ v) ⬝ᵥ pull D X v)⁻¹ • Herm.outer (pull D X v) := by
  simpa using update_P hl (h.raise_M v l) rfl h h' (h.raise_pos v hl h') 1 (by
    rw [h.M_pull, one_smul, pull, add_sub_cancel, Herm.mat_add, Herm.mat_smul,
      Herm.mat_outer, star_trivial])

end Ok
end OAI.NumberTheory.BSD.C05.Resolvent
