module

public import OAI.NumberTheory.BSD.C04.Herm.Slice
public import OAI.NumberTheory.BSD.C04.Herm.PadI
public import OAI.NumberTheory.BSD.C04.Herm.Split
public import OAI.NumberTheory.BSD.C04.Column

/-!
# Slice geometry for transfer of laws

`Slice.Ok` suffices for wall laws. `Slice.Good` (preserving diagonals)
is for packet layers as well, since grid hypotheses can refer to the width
being diagonal.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.Herm.Slice

variable {ι κ σ R : Type*}

section Basic
variable [Ring R] [StarRing R]

@[simps e w] def padI (e : ι ↪ κ) : Slice ι κ R where
  e := e
  w A := A.padI e
  add A B := padI_add A B e

@[simps e w] def blockInl (B : Herm κ R) : Slice ι (ι ⊕ κ) R where
  e := .inl
  w A := A.block B
  add A C := by rw [pad_inl, block_add_block, add_zero]

@[simps e w] def blockInr (B : Herm ι R) : Slice κ (ι ⊕ κ) R where
  e := .inr
  w A := B.block A
  add A C := by rw [pad_inr, block_add_block, add_zero]

end Basic

section Transfer

variable [Finite ι] [Finite κ] [Finite σ]
variable [Field R] [StarRing R] [PartialOrder R]

/-- Preserves positive-definiteness, scales determinant by k, preserves
spans of active columns, and preserves split axes. -/
structure Ok (s : Slice ι κ R) (k : R) : Prop where
  pd (A) : (s.w A).PD ↔ A.PD
  det (A) : (s.w A).det = k * A.det
  span (A) (v : ι → R) : (s.w A).span (vecPad s.e v) = A.span v
  split {A : Herm ι R} {i r} : A.Split i r → (s.w A).Split (s.e i) r
  entry (A) (i j) : s.w A (s.e i) (s.e j) = A i j

/-- Also preserves diagonality. -/
structure Good (s : Slice ι κ R) (k : R) : Prop extends Ok s k where
  diag (A) : (s.w A).IsDiag ↔ A.IsDiag

variable {s : Slice ι κ R} {t : Slice κ σ R} {a b : R}

lemma Ok.delta (hs : s.Ok a) (A) : (s.w A).delta = a * A.delta := by
  by_cases h : A.PD
  · rw [h.delta, ((hs.pd A).mpr h).delta, hs.det]
  · rw [delta_of_not h, mul_zero, delta_of_not ((hs.pd A).not.mpr h)]

lemma Ok.trans (hs : s.Ok a) (ht : t.Ok b) : (s.trans t).Ok (a * b) where
  pd A := (ht.pd _).trans (hs.pd A)
  det A := by rw [trans_w, ht.det, hs.det, ← mul_assoc, mul_comm b]
  span A v := by rw [trans_w, trans_e, ← vecPad_vecPad, ht.span, hs.span]
  split h := ht.split (hs.split h)
  entry A i j := (ht.entry _ _ _).trans (hs.entry A i j)

lemma Good.trans (hs : s.Good a) (ht : t.Good b) : (s.trans t).Good (a * b) where
  toOk := hs.toOk.trans ht.toOk
  diag A := (ht.diag _).trans (hs.diag A)

lemma good_refl : (refl ι R).Good 1 where
  pd _ := Iff.rfl
  det _ := (one_mul _).symm
  span _ _ := by simp
  split h := h
  entry _ _ _ := rfl
  diag _ := Iff.rfl

lemma good_reindex (e : ι ≃ κ) : (reindex (R := R) e).Good 1 where
  pd _ := pd_reindex_iff
  det A := by rw [one_mul, reindex_w, det_reindex]
  span A v := by rw [reindex_w, reindex_e, vecPad_equiv]; exact span_reindex_comp_symm ..
  split h := h.reindex _
  entry A i j := reindex_apply_apply ..
  diag _ := isDiag_reindex _

private lemma det_unit {A : Herm ι R} (h : A.PD) : IsUnit A.det := by
  classical
  cases nonempty_fintype ι
  rw [det_eq, ← Matrix.isUnit_iff_isUnit_det]
  exact (pd_iff.mp h).isUnit

variable [IsOrderedAddMonoid R]

lemma ok_blockInl {B : Herm κ R} (h : B.PD) : (blockInl (ι := ι) B).Ok B.det where
  pd A := by rw [blockInl_w, pd_block_iff, and_iff_left h]
  det A := by rw [blockInl_w, det_block, mul_comm]
  span A v := span_block_inl _ (det_unit h) _
  split h := h.block_left _
  entry _ _ _ := rfl

lemma ok_blockInr {B : Herm ι R} (h : B.PD) : (blockInr (κ := κ) B).Ok B.det where
  pd A := by rw [blockInr_w, pd_block_iff, and_iff_right h]
  det A := det_block _ _
  span A v := span_block_inr _ (det_unit h) _
  split h := h.block_right _
  entry _ _ _ := rfl

lemma good_blockInl {B : Herm κ R} (h : B.PD) (hd : B.IsDiag) :
    (blockInl (ι := ι) B).Good B.det where
  toOk := ok_blockInl h
  diag A := by rw [blockInl_w, isDiag_block, and_iff_left hd]

lemma good_blockInr {B : Herm ι R} (h : B.PD) (hd : B.IsDiag) :
    (blockInr (κ := κ) B).Good B.det where
  toOk := ok_blockInr h
  diag A := by rw [blockInr_w, isDiag_block, and_iff_right hd]

end Transfer

section Pad

lemma padDiag_eq [Ring R] [StarRing R] [TrivialStar R] (e : ι ↪ κ) (d : κ → R) :
    padDiag e d =
      (blockInl (diag fun i => d i.val)).trans (reindex (padEquiv e)) :=
  Slice.ext (inl_trans_padEquiv _).symm rfl

variable [Finite ι] [Finite κ] [Field R] [StarRing R] [TrivialStar R]

lemma good_padI [LinearOrder R] [IsStrictOrderedRing R]
    (e : ι ↪ κ) : (padI (R := R) e).Good 1 where
  pd _ := pd_padI_iff
  det A := by rw [one_mul]; exact det_padI ..
  span A v := span_padI ..
  split {A i _} h := by
    rw [padI_w, padI_e, padI_block, ← padEquiv_inl e i]
    exact (h.block_left _).reindex _
  entry _ _ _ := padI_in ..
  diag A := by rw [padI_w, padI_block]; simp

lemma good_padDiag [PartialOrder R] [StarOrderedRing R]
    (e : ι ↪ κ) [Fintype {i // i ∉ Set.range e}]
    (d : κ → R) (h : ∀ i ∉ Set.range e, 0 < d i) :
    (padDiag e d).Good (∏ i : {i // i ∉ Set.range e}, d i.val) := by
  classical
  rw [padDiag_eq]
  let b := fun i : {i // i ∉ Set.range e} => d i.val
  have pd : (diag b).PD := by
    rw [pd_iff, mat_diag, Matrix.posDef_diagonal_iff]
    exact fun i => h _ i.property
  simpa [det_eq] using
    (good_blockInl pd (isDiag_diag b)).trans (good_reindex (padEquiv e))

end Pad
end OAI.NumberTheory.BSD.Herm.Slice
