module
public import OAI.NumberTheory.BSD.C04.Herm.RankOne
public import OAI.NumberTheory.BSD.C04.Herm.Block
public import OAI.NumberTheory.BSD.C04.Herm.Reindex

/-!
# Schur complements

The right (second) block is eliminated in `schurR`, the left in `schurL`.
We give the basic identities and definiteness criteria, and apply them to
the case of adding a single new axis (on the left) and to the principal-minor criterion.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Herm
open scoped Matrix

variable {ι κ R : Type*}

section Parts
variable [Ring R] [StarRing R]

/-- The upper right rectangular block. -/
def off (A : Herm (ι ⊕ κ) R) : Matrix ι κ R := A.mat.submatrix Sum.inl Sum.inr

theorem off_apply (A : Herm (ι ⊕ κ) R) (i j) : A.off i j = A (.inl i) (.inr j) := rfl

theorem off_reindex_sumComm (A : Herm (ι ⊕ κ) R) :
    (A.reindex (Equiv.sumComm _ _)).off = A.offᴴ :=
  Matrix.ext fun _ _ => (A.swap _ _).symm

theorem fromBlocks_off (A : Herm (ι ⊕ κ) R) :
    fromBlocks (A.res Sum.inl) A.off (A.res Sum.inr) = A := by
  ext (_|_) (_|_) <;> try rfl
  exact A.swap _ _

end Parts

variable [Field R] [StarRing R]
variable {A : Herm (ι ⊕ κ) R}

/-- Schur complement eliminating the right block. -/
def schurR [Finite κ] (A : Herm (ι ⊕ κ) R) : Herm ι R :=
  A.res Sum.inl - (A.res Sum.inr)⁻¹.push A.off

/-- Schur complement eliminating the left block. -/
def schurL [Finite ι] (A : Herm (ι ⊕ κ) R) : Herm κ R :=
  A.res Sum.inr - (A.res Sum.inl)⁻¹.push A.offᴴ

theorem schurR_reindex_sumComm [Finite ι] (A : Herm (ι ⊕ κ) R) :
    (A.reindex (Equiv.sumComm _ _)).schurR = A.schurL := by
  rw [schurR, off_reindex_sumComm]; rfl

theorem schurL_reindex_sumComm [Finite κ] (A : Herm (ι ⊕ κ) R) :
    (A.reindex (Equiv.sumComm _ _)).schurL = A.schurR := by
  rw [schurL, off_reindex_sumComm, Matrix.conjTranspose_conjTranspose]; rfl

theorem res_inl_reindex_sumComm (A : Herm (ι ⊕ κ) R) :
    (A.reindex (Equiv.sumComm _ _)).res Sum.inl = A.res Sum.inr := rfl

theorem res_inr_reindex_sumComm (A : Herm (ι ⊕ κ) R) :
    (A.reindex (Equiv.sumComm _ _)).res Sum.inr = A.res Sum.inl := rfl

theorem off_add_block (A : Herm (ι ⊕ κ) R) (B : Herm ι R) (C : Herm κ R) :
    (A + B.block C).off = A.off := Matrix.ext fun _ _ => add_zero _

theorem schurR_add_block [Finite κ] (A : Herm (ι ⊕ κ) R) (B : Herm ι R) :
    (A + B.block 0).schurR = A.schurR + B := by
  rw [schurR, schurR, off_add_block, res_add, res_inl_block, res_add, res_inr_block,
    add_zero, add_sub_right_comm]

theorem schurL_add_block [Finite ι] (A : Herm (ι ⊕ κ) R) (C : Herm κ R) :
    (A + block 0 C).schurL = A.schurL + C := by
  rw [← schurR_reindex_sumComm, reindex_add, reindex_sumComm_block,
    schurR_add_block, schurR_reindex_sumComm]

section Shear

variable [Fintype κ] [DecidableEq κ] [DecidableEq ι]

def shearR (A : Herm (ι ⊕ κ) R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks 1 (A.off * (A.res Sum.inr)⁻¹.mat) 0 1

variable [Fintype ι]

theorem det_shearR (A : Herm (ι ⊕ κ) R) : A.shearR.det = 1 := by
  simp [shearR]

theorem unit_shearR (A : Herm (ι ⊕ κ) R) : IsUnit A.shearR := by
  rw [Matrix.isUnit_iff_isUnit_det, det_shearR]; exact isUnit_one

theorem push_shearR (h : IsUnit (A.res Sum.inr).det) :
    (A.schurR.block (A.res Sum.inr)).push A.shearR = A := by
  apply mat_injective
  conv => rhs; rw [← A.fromBlocks_off, mat_fromBlocks]
  rw [mat_push, mat_block, shearR, schurR, mat_sub, mat_push, Matrix.fromBlocks_conjTranspose]
  have e : (A.off * (A.res Sum.inr)⁻¹.mat) * (A.res Sum.inr).mat = A.off := by
    rw [Matrix.mul_assoc, mat_inv_mul h, Matrix.mul_one]
  simp only [Matrix.fromBlocks_multiply, Matrix.conjTranspose_one, Matrix.conjTranspose_zero,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, e,
    Matrix.conjTranspose_mul, conjTranspose_mat]
  rw [← Matrix.mul_assoc, sub_add_cancel, ← Matrix.mul_assoc, mat_mul_inv h, Matrix.one_mul]

end Shear

section
variable [Finite ι] [Finite κ]

theorem det_schurR (h : IsUnit (A.res Sum.inr).det) :
    A.det = A.schurR.det * (A.res Sum.inr).det := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  conv => lhs; rw [← push_shearR h]
  rw [det_push, det_block, det_shearR, star_one, one_mul, one_mul]

theorem det_schurL (h : IsUnit (A.res Sum.inl).det) :
    A.det = A.schurL.det * (A.res Sum.inl).det := by
  rw [← schurR_reindex_sumComm, ← res_inr_reindex_sumComm, ← det_schurR, det_reindex]
  rwa [res_inr_reindex_sumComm]

variable [PartialOrder R] [StarOrderedRing R]

theorem nonneg_iff_schurR (h : (A.res Sum.inr).PD) :
    0 ≤ A ↔ 0 ≤ A.schurR := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  conv => lhs; rw [← push_shearR h.isUnit_det]
  rw [push_nonneg_iff (unit_shearR A), block_nonneg_iff, and_iff_left h.nonneg]

theorem nonneg_iff_schurL (h : (A.res Sum.inl).PD) :
    0 ≤ A ↔ 0 ≤ A.schurL := by
  rw [← schurR_reindex_sumComm, ← nonneg_iff_schurR, reindex_nonneg_iff]
  rwa [res_inr_reindex_sumComm]

theorem pd_iff_schurR :
    A.PD ↔ A.schurR.PD ∧ (A.res Sum.inr).PD := by
  by_cases h : (A.res Sum.inr).PD
  · classical
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    conv => lhs; rw [← push_shearR h.isUnit_det]
    rw [pd_push_iff (unit_shearR A), pd_block_iff]
  · exact iff_of_false (fun hp => h (hp.res Sum.inr_injective)) (fun hp => h hp.2)

theorem pd_iff_schurL :
    A.PD ↔ A.schurL.PD ∧ (A.res Sum.inl).PD := by
  rw [← schurR_reindex_sumComm, ← res_inr_reindex_sumComm, ← pd_iff_schurR, pd_reindex_iff]

theorem PD.schurR (h : A.PD) : A.schurR.PD := (pd_iff_schurR.mp h).1

theorem PD.schurL (h : A.PD) : A.schurL.PD := (pd_iff_schurL.mp h).1

theorem delta_schurR (A : Herm (ι ⊕ κ) R) :
    A.delta = A.schurR.delta * (A.res Sum.inr).delta := by
  by_cases h : (A.res Sum.inr).PD
  · by_cases k : A.PD
    · rw [k.delta, h.delta, k.schurR.delta, det_schurR h.isUnit_det]
    · rw [delta_of_not k, delta_of_not (fun hp => k (pd_iff_schurR.mpr ⟨hp,h⟩)), zero_mul]
  · rw [delta_of_not h, mul_zero]
    exact delta_of_not (fun hp => h (pd_iff_schurR.mp hp).2)

theorem delta_schurL (A : Herm (ι ⊕ κ) R) :
    A.delta = A.schurL.delta * (A.res Sum.inl).delta := by
  rw [← schurR_reindex_sumComm, ← res_inr_reindex_sumComm, ← delta_schurR, delta_reindex]

theorem block_le_iff_schurR (h : (A.res Sum.inr).PD) {B : Herm ι R} :
    B.block 0 ≤ A ↔ B ≤ A.schurR := by
  rw [← sub_nonneg, sub_eq_add_neg, neg_block, neg_zero, nonneg_iff_schurR,
    schurR_add_block, ← sub_eq_add_neg, sub_nonneg]
  rwa [res_add, res_inr_block, add_zero]

theorem schurR_mono (h : (A.res Sum.inr).PD) {B} (k : A ≤ B) : A.schurR ≤ B.schurR := by
  rw [← block_le_iff_schurR (h.mono (res_mono k _))]
  exact ((block_le_iff_schurR h).mpr le_rfl).trans k

end

section Unique
variable [PartialOrder R] [StarOrderedRing R] [Unique ι]

theorem pd_iff_unique {B : Herm ι R} : B.PD ↔ 0 < B.det := by
  classical
  have e : B.mat = Matrix.diagonal (fun _ => B.det) := by
    ext i j
    rw [Unique.eq_default i, Unique.eq_default j, Matrix.diagonal_apply_eq, det_of_unique]
  rw [pd_iff, e, Matrix.posDef_diagonal_iff]
  exact forall_const _

variable [Finite κ]

theorem pd_iff_res_det :
    A.PD ↔ (A.res Sum.inr).PD ∧ 0 < A.det := by
  refine ⟨fun h => ⟨(pd_iff_schurR.mp h).2, h.det_pos⟩, fun ⟨h,hdet⟩ =>
    pd_iff_schurR.mpr ⟨pd_iff_unique.mpr ?_, h⟩⟩
  have hp := mul_pos hdet (star_inv_pos h.det_pos)
  rwa [det_schurR h.isUnit_det, mul_assoc, mul_inv_cancel₀ h.det_ne_zero, mul_one] at hp

end Unique

section Criterion

variable [PartialOrder R] [StarOrderedRing R]

theorem pd_iff_principal {B : Herm ι R} :
    B.PD ↔ ∀ s : Finset ι, 0 < (B.res (Subtype.val : s → ι)).det := by
  classical
  refine ⟨fun h _ => (h.res Subtype.val_injective).det_pos, fun h =>
    pd_iff_res_finset.mpr fun s => ?_⟩
  induction s using Finset.induction_on with
  | empty => exact pd_of_empty _
  | @insert i s hi ih =>
    let t := insert i s
    let f : Unit ⊕ s → t := Sum.elim
      (fun _ => ⟨i, Finset.mem_insert_self ..⟩)
      (fun x => ⟨x, Finset.mem_insert_of_mem x.property⟩)
    have hf : Function.Bijective f := by
      constructor
      · refine Sum.elim_injective.mpr
          ⟨fun _ _ _ => Subsingleton.elim .., fun _ _ e => Subtype.ext (congrArg (Subtype.val : t → ι) e),
            fun _ x e => hi ?_⟩
        have he : i = x := congrArg Subtype.val e
        exact he.symm ▸ x.property
      · rintro ⟨x,hx⟩
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨.inl (), rfl⟩
        · exact ⟨.inr ⟨x,hx⟩, rfl⟩
    rw [← pd_reindex_iff (e := (Equiv.ofBijective f hf).symm),
      pd_iff_res_det, det_reindex, res_reindex, res_res]
    exact ⟨ih, h t⟩

end Criterion
end OAI.NumberTheory.BSD.Herm
