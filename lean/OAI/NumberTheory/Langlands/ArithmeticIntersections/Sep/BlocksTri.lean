module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Blk.Block
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.ExistDefs

/-!
# Block matrix formulas for three-legged operations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Blk

open scoped Classical
open Matrix
variable {F R B C R' B' C' S : Type} [Field F]

/-- Change tape and act on rows. -/
def _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.send [Fintype R] (X : Tri F R B C)
    (e : B ≃ B') (M : Matrix R' R F) : Tri F R' B' C :=
  (X.row M).reindex (.refl _) e (.refl _)

lemma send_mat [Fintype R] [Fintype B]
    (X : Tri F R B C) (e : B ≃ B') (M : Matrix R' R F) :
    (X.send e M).mat = lane e M * X.mat := by
  ext; rw [lane_mul_apply]; rfl

lemma row_mat [Fintype R] [Fintype B] (X : Tri F R B C) (M : Matrix R' R F) :
    (X.row M).mat = lane (.refl _) M * X.mat :=
  send_mat X (.refl _) M

lemma base_mat : (Tri.base F R B).mat = eye := by ext; simp [Tri.base, eye, one_apply]

omit [Field F] in
lemma reindex_mat (X : Tri F R B C) (r : R ≃ R') (b : B ≃ B') (c : C ≃ C') :
    (X.reindex r b c).mat = reindex (r.prodCongr b) c X.mat := rfl

omit [Field F] in
lemma cat_mat (X : Tri F R B C) (Y : Tri F R B C') :
    (X.cat Y).mat = fromCols X.mat Y.mat := by ext _ (_|_) <;> rfl

lemma prod_mat (X : Tri F R B C) (Y : Tri F R' B' C') :
    (X.prod Y).mat =
    reindex (.prodProdProdComm ..) (.refl _) (kronecker X.mat Y.mat) := rfl

lemma pair_mat (X : Tri F R B C) (Y : Tri F R' B C') :
    (X.pair Y).mat =
    reindex (Equiv.sumProdDistrib ..).symm (.refl _) (fromBlocks X.mat 0 0 Y.mat) := by
  ext ⟨_|_,_⟩ (_|_) <;> rfl

/-- Row-tape reindexing for copies. -/
def copyMove (R : Type) (e : S → B ≃ B') :
    S × R × B ≃ (S × R) × B' where
  toFun x := ((x.1,x.2.1), e x.1 x.2.2)
  invFun x := (x.1.1,x.1.2,(e x.1.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

lemma copies_mat (X : Tri F R B C) (e : S → B ≃ B') :
    (X.copies e).mat = stamp (copyMove R e) (.refl _) X.mat := by
  ext i j
  simp [Tri.copies, stamp, copyMove, kronecker, eye_eq, one_apply]

section Split
variable [Fintype C] [Fintype C'] {X : Tri F R B C}
  {M : Matrix C (R × B) F} (hm : X.mat * M = eye)
include hm

lemma split_reindex (r : R ≃ R') (b : B ≃ B') (c : C ≃ C') :
    (X.reindex r b c).mat * reindex c (r.prodCongr b) M = eye := by
  rw [reindex_mat, re_mul, hm, re_eye]

lemma split_cat (Y : Tri F R B C') :
    (X.cat Y).mat * fromRows M 0 = eye := by
  rw [cat_mat, fromCols_mul_fromRows, hm, Matrix.mul_zero, add_zero]

lemma split_pair {Y : Tri F R' B C'} {N : Matrix C' (R' × B) F} (hn : Y.mat * N = eye) :
    (X.pair Y).mat *
      reindex (.refl _) (Equiv.sumProdDistrib ..).symm (fromBlocks M 0 0 N) = eye := by
  rw [pair_mat, re_mul, blocks_mul, hm, hn, blocks_eye, re_eye]

lemma split_prod {Y : Tri F R' B' C'} {N : Matrix C' (R' × B') F} (hn : Y.mat * N = eye) :
    (X.prod Y).mat *
      reindex (.refl _) (.prodProdProdComm ..) (kronecker M N) = eye := by
  rw [prod_mat, re_mul, kron_mul, hm, hn, kron_eye, re_eye]

lemma split_copies [Fintype S] (e : S → B ≃ B') :
    (X.copies e).mat * stamp (.refl _) (copyMove R e) M = eye := by
  rw [copies_mat, stamp_mul, hm, stamp_eye]

lemma split_send [Fintype R] [Fintype B]
    (e : B ≃ B') {P : Matrix R' R F} {Q : Matrix R R' F} (h : P * Q = eye) :
    (X.send e P).mat * (M * lane e.symm Q) = eye := by
  rw [send_mat, Matrix.mul_assoc, ← Matrix.mul_assoc X.mat, hm, eye_mul,
    lane_mul, h, Equiv.symm_trans_self, lane_eye]

end Split
end Blk
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
