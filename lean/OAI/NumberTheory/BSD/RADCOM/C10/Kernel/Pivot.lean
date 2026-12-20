module
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.RankLaw
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Critical parameters

The pivot parameters of a positive pin residual no larger than identity
lie in (0,1]. Their product is the residual determinant.
Here is also an exact ratio statement for adjoining one coordinate to
the prefix; later we use it to peel the base together with that prefix.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Function

variable {J : Type} [Fintype J] {S : HMat J}

namespace Pivot

def ix (j : J) : ℕ := (Fintype.equivFin J j).val

lemma ix_injective : Injective (ix (J := J)) :=
  Fin.val_injective.comp (Fintype.equivFin J).injective

/-- Initial segment. -/
def seg (J : Type) [Fintype J] (n : ℕ) : Finset J :=
  Finset.univ.filter (ix · < n)

lemma mem_seg {j : J} {n : ℕ} : j ∈ seg J n ↔ ix j < n := by
  simp [seg]

def prior (j : J) : Finset J := seg J (ix j)

def incl (j : J) : prior j ↪ J := ⟨Subtype.val, Subtype.val_injective⟩

lemma mem_prior {i j : J} : i ∈ prior j ↔ ix i < ix j := mem_seg

lemma incl_ne (j : J) (i : prior j) : incl j i ≠ j :=
  fun e => (mem_prior.mp i.property).ne (congrArg ix e)

/-- Prefix plus next coordinate. -/
def step (j : J) : prior j ⊕ Unit ↪ J where
  toFun := Sum.elim (incl j) (fun _ => j)
  inj' := by
    rintro (i|⟨⟩) (k|⟨⟩) h
    · exact congrArg _ ((incl j).injective h)
    · exact (incl_ne j i h).elim
    · exact (incl_ne j k h.symm).elim
    · rfl

lemma step_inl (j : J) (i) : step j (.inl i) = incl j i := rfl
lemma step_inr (j : J) : step j (.inr ()) = j := rfl

lemma mem_range_step (i j : J) :
    i ∈ Set.range (step j) ↔ ix i ≤ ix j := by
  constructor
  · rintro ⟨k | ⟨⟩, rfl⟩
    · exact (mem_prior.mp k.property).le
    · exact le_rfl
  · intro h
    rcases h.eq_or_lt with e | e
    · exact ⟨.inr (), ix_injective e.symm⟩
    · exact ⟨.inl ⟨i, mem_prior.mpr e⟩, rfl⟩

lemma leadDet_eq (S : HMat J) (n : ℕ) :
    leadDet S n = (S.select (fun j : seg J n => (j : J))).det := rfl

lemma lead_pos (h : S.PosDef) (n : ℕ) : 0 < leadDet S n :=
  (h.select Subtype.val_injective).det_pos

lemma lead_zero (S : HMat J) : leadDet S 0 = 1 := by
  let : IsEmpty (seg J 0) :=
    ⟨fun j => Nat.not_lt_zero _ (mem_seg.mp j.property)⟩
  rw [leadDet_eq, HMat.det_of_isEmpty]

lemma lead_card (S : HMat J) : leadDet S (Fintype.card J) = S.det := by
  let e : seg J (Fintype.card J) ≃ J :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,
      fun j => ⟨⟨j, mem_seg.mpr (Fintype.equivFin J j).isLt⟩, rfl⟩⟩
  exact S.det_select e

lemma lead_succ (S : HMat J) (j : J) :
    leadDet S (ix j + 1) = (S.select (step j)).det := by
  let f (i) : seg J (ix j + 1) :=
    ⟨step j i, mem_seg.mpr <| Nat.lt_succ_of_le <|
      (mem_range_step _ _).mp ⟨i, rfl⟩⟩
  let e := Equiv.ofBijective f (by
    constructor
    · intro a b h
      exact (step j).injective (congrArg Subtype.val h)
    · rintro ⟨i, hi⟩
      obtain ⟨k, rfl⟩ := (mem_range_step i j).mpr (Nat.le_of_lt_succ (mem_seg.mp hi))
      exact ⟨k, rfl⟩)
  rw [leadDet_eq, ← HMat.det_select _ e, HMat.select_select]
  rfl

lemma det_step (h : S.PosDef) (j : J) :
    (S.select (step j)).det = (S.select (incl j)).det * pivots S j := by
  change _ = leadDet S (ix j) * (leadDet S (ix j + 1) / leadDet S (ix j))
  rw [lead_succ, mul_div_cancel₀ _ (lead_pos h _).ne']

lemma ratio {I : Type} [Finite I] {M : HMat (I ⊕ Unit)} (h : M.PosDef)
    {r : ℝ} (hr : M.det = M.ul.det * r) :
    M.ul.schur M.ur M.lr = HMat.scalar r := by
  rw [← M.block_parts, HMat.posDef_block_iff] at h
  let S := M.ul.schur M.ur M.lr
  have hd := HMat.det_block h.1.isUnit M.ur M.lr
  rw [M.block_parts, hr] at hd
  have he : r = S.det := mul_left_cancel₀ h.1.det_pos.ne' hd
  have hs : 0 < S.diagonal () := h.2.diagonal_pos ()
  rw [← S.scalar_diagonal (), HMat.det_scalar, abs_of_pos hs] at he
  rw [he, HMat.scalar_diagonal]

end Pivot
open Pivot

theorem pivots_pos (h : S.PosDef) (j : J) : 0 < pivots S j :=
  div_pos (lead_pos h _) (lead_pos h _)

theorem pivots_le_diagonal (h : S.PosDef) (j : J) : pivots S j ≤ S.diagonal j := by
  let M := S.select (step j)
  have hM : M.PosDef := h.select (step j).injective
  have hr : M.det = M.ul.det * pivots S j := by
    unfold M
    rw [← HMat.select_inl, HMat.select_select]
    exact det_step h j
  have hle : M.ul.schur M.ur M.lr ≤ M.lr := HMat.schur_le (by
    rw [← HMat.select_inl]
    exact hM.select Sum.inl_injective)
  rw [ratio hM hr, ← HMat.select_inr] at hle
  simpa [M, step_inr] using HMat.diagonal_mono hle ()

theorem pivots_le_one (h : S.PosDef) (h' : S ≤ 1) (j : J) : pivots S j ≤ 1 :=
  (pivots_le_diagonal h j).trans (by simpa using HMat.diagonal_mono h' j)

theorem prod_pivots (h : S.PosDef) : ∏ j, pivots S j = S.det := by
  let f (i : ℕ) := leadDet S (i+1) / leadDet S i
  have he (n : ℕ) : ∏ i ∈ Finset.range n, f i = leadDet S n := by
    induction n with
    | zero => simp [lead_zero]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      exact mul_div_cancel₀ _ (lead_pos h n).ne'
  exact ((Fintype.equivFin J).prod_comp (fun i => f i.val)).trans <|
    (Fin.prod_univ_eq_prod_range f _).trans ((he _).trans (lead_card S))

theorem pivots_smul_one {r : ℝ} (hr : 0 ≤ r) (j : J) :
    pivots (r • 1) j = r := by
  have h {I : Type} [Finite I] (e : I ↪ J) :
      ((r • (1 : HMat J)).select e).det = r ^ Nat.card I := by
    have : (1 : HMat J).select e = 1 := HMat.ext (by
      rw [HMat.mat_select, HMat.mat_one, HMat.mat_one, QMat.mul_one, QMat.select_mul_adj e.injective])
    rw [HMat.smul_select, this, HMat.det_smul, HMat.det_one, mul_one, abs_of_nonneg hr]
  change leadDet (r • (1 : HMat J)) (ix j + 1) /
    ((r • (1 : HMat J)).select (incl j)).det = r
  rw [lead_succ, h, h, Nat.card_sum, (Nat.card_unique : Nat.card Unit = 1), pow_succ]
  rcases hr.eq_or_lt with h | h
  · rw [← h, mul_zero, zero_div]
  · exact mul_div_cancel_left₀ _ (pow_pos h _).ne'

end OAI.NumberTheory.BSD.RADCOM.C10
