module

public import OAI.NumberTheory.BSD.C11.D.Display.Lines
public import OAI.NumberTheory.BSD.C05.Sep.Bits

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C11.D.Pencil

open AuxGeom ShaFiniteness.Stage.Obj

variable {ι S : Type}

def sign (b : ZMod 2) : ℤ := if b = 0 then -1 else 1

@[simp] lemma sign_zero : sign 0 = -1 := ite_eq_left rfl

@[simp] lemma sign_one : sign 1 = 1 := ite_eq_right one_ne_zero

lemma sign_eq (b : ZMod 2) : sign b = -1 ∨ sign b = 1 := by
  unfold sign; split <;> simp

open Classical in
def ZMatrix (σ : Equiv.Perm ι) (δ : Bits ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ :=
  Matrix.of fun
    | .inl i, .inr j | .inr j, .inl i => if σ i = j then 2 * sign (δ i) else 0
    | _,_ => 0

section
variable (σ : Equiv.Perm ι) (δ : Bits ι)

lemma ZMatrix_apply_LL (i j) : ZMatrix σ δ (.inl i) (.inl j) = 0 := rfl

lemma ZMatrix_apply_LR [DecidableEq ι] (i j) :
    ZMatrix σ δ (.inl i) (.inr j) = if σ i = j then 2 * sign (δ i) else 0 := by
  by_cases h : σ i = j <;> simp [ZMatrix,h]

lemma ZMatrix_apply_RL [DecidableEq ι] (j i) :
    ZMatrix σ δ (.inr j) (.inl i) = if σ i = j then 2 * sign (δ i) else 0 :=
  ZMatrix_apply_LR σ δ i j

lemma ZMatrix_apply_RR (i j) : ZMatrix σ δ (.inr i) (.inr j) = 0 := rfl

lemma ZMatrix_diag (i) : ZMatrix σ δ i i = 0 := by cases i <;> rfl

lemma ZMatrix_isSymm : (ZMatrix σ δ).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  cases i <;> cases j <;> rfl

end

variable [Fintype ι] (π : S → Equiv.Perm ι) (δ : Bits ι)

def lines : Lines (ι ⊕ ι) S where
  line s := mat (ZMatrix (π s) δ) .id
  slope s := ZMatrix (π s) δ

lemma lines_good : (lines π δ).Good :=
  fun s => FormWith.standard (ZMatrix_isSymm (π s) δ)

lemma lines_slope (s) : (lines π δ).slope s = ZMatrix (π s) δ := rfl

lemma lines_q_single [DecidableEq (ι ⊕ ι)] (s : S) (i : ι ⊕ ι) :
    (lines π δ).q s (Pi.single i 1) = 0 := by
  simp [Lines.q, lines_slope, ZMatrix_diag]

lemma lines_line (s) : (lines π δ).line s =
    ∑ i, (2 * sign (δ i)) • P (.proj (.inl i)) (.proj (.inr (π s i))) := by
  classical
  change mat _ _ = _
  simp only [mat, ZMatrix_diag, zero_smul, Finset.sum_const_zero, zero_add,
    Fintype.sum_sum_type, Map.comp_id]
  simp only [upper, ZMatrix_apply_LL, ZMatrix_apply_RR, ZMatrix_apply_LR, ZMatrix_apply_RL,
    ite_self, zero_smul, Finset.sum_const_zero, zero_add, add_zero]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (π s i)]
  · have h := (Fintype.equivFin (ι ⊕ ι)).injective.ne
      (show Sum.inl i ≠ Sum.inr (π s i) from nofun)
    rcases lt_or_gt_of_ne h with h|h
    · simp [h, h.not_gt]
    · rw [P_comm (Map.proj (.inr (π s i) : ι ⊕ ι))]
      simp [h, h.not_gt]
  · intro j _ hj; simp [Ne.symm hj]
  · simp

end OAI.NumberTheory.BSD.C11.D.Pencil
