module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Card

/-!
# Matrices for pairing and concatenation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Blk Matrix
open scoped Ac Classical

variable {F : Type} [Field F] {B : Type} {s : Assay F B} {S : Sheet F}
  {p : B → ℕ+} {A D E A' D' : Row s.C}

namespace Assay

namespace Page

variable (x : s.Page p A) (a : A.Same D) (y : s.Page p D)

lemma score_pair (K) : (x.pair a y).score K = Sum.elim (x.score K) (y.score K) := rfl

lemma mat_pair (K) : (x.pair a y).mat K =
    fromCols (x.push a.left bip.inl K) (y.push a.right bip.inr K) := by
  ext ⟨i,t⟩ j
  obtain ⟨i,rfl⟩ := (s.bipI _ _ _).surjective i
  rw [mat,pair_tri]
  rcases j with j|j
  · rw [fromCols_apply_inl,push,band,lane_mul_apply]
    change _ = ∑ _, _ * (x.mat K) (_, t) j
    cases i <;> simp [Tri.reindex,Tri.pair,ev_inl,mat]
  · rw [fromCols_apply_inr,push,band,lane_mul_apply]
    cases i <;> simp [Tri.reindex,Tri.pair,ev_inr,mat]
    rfl

lemma push_pair (e : a.sum.Same E) (f K) :
    (x.pair a y).push e f K =
      fromCols (x.push (a.left.trans e) (bip.inl ≫ₐ f) K)
        (y.push (a.right.trans e) (bip.inr ≫ₐ f) K) := by
  rw [push,mat_pair,mul_fromCols,x.push_seq a.left e,y.push_seq a.right e]

lemma push_cat (z : s.Page p A) (f K) :
    (x.cat z).push a f K = fromCols (x.push a f K) (z.push a f K) := by
  rw [push,mat_cat,mul_fromCols]
  rfl

lemma proj_pair (π : A.Proj A') (ρ : D.Proj D') (a' : A'.Same D') :
    ((x.pair a y).proj (π.sum ρ a a')).Match (aid _)
      ((x.proj π).pair a' (y.proj ρ)) (fun _ => .refl _) := by
  refine ⟨.rfl,fun K => ?_,fun _ _ => rfl⟩
  rw [push_aid,move_refl,mul_eye,mat_proj,push_pair,mat_pair,push_proj,push_proj]
  simp [Row.Proj.sum]

lemma proj_fold (z : s.Page p A) :
    ((x.pair .rfl z).proj (.fold A)).Match (aid _) (x.cat z) (fun _ => .refl _) := by
  refine ⟨.rfl,fun K => ?_,fun _ _ => rfl⟩
  rw [push_aid,move_refl,mul_eye,mat_proj,push_pair,mat_cat]
  simp [Row.Proj.fold,push_aid]

end Page
end Assay

namespace Sheet

namespace Budget
variable {C C' T : Type} {K : ℕ+} {u : C → ℝ} {v : C' → ℝ} {w : T → ℝ}

lemma cols {M : Matrix T C F} {N : Matrix T C' F} {ε : ℝ}
    (h : S.Budget K u w M ε) (k : S.Budget K v w N ε) :
    S.Budget K (Sum.elim u v) w (fromCols M N) ε := by
  rintro i (j|j)
  · exact h i j
  · exact k i j

lemma left :
    S.Budget K u (Sum.elim u v) (fromRows Blk.eye 0) 0 := by
  rintro (i|i) j
  · exact eye (by simp) i j
  · exact zero i j

lemma right :
    S.Budget K v (Sum.elim u v) (fromRows 0 Blk.eye) 0 := by
  rintro (i|i) j
  · exact zero i j
  · exact eye (by simp) i j

end Budget

namespace Witness

variable {x : s.Page p A} {y : s.Page p D} {z : s.Page p A}

lemma pair_inl (a : A.Same D) : S.Witness x bip.inl (x.pair a y) := by
  apply allShows a.left
  intro K
  refine ⟨fromRows eye 0, ?_, Budget.left⟩
  rw [Assay.Page.mat_pair, fromCols_mul_fromRows,mul_eye, Matrix.mul_zero,add_zero]

lemma pair_inr (a : A.Same D) : S.Witness y bip.inr (x.pair a y) := by
  apply allShows a.right
  intro K
  refine ⟨fromRows 0 eye, ?_, Budget.right⟩
  rw [Assay.Page.mat_pair, fromCols_mul_fromRows,mul_eye, Matrix.mul_zero,zero_add]

lemma cat_left : S.Witness x (Langlands.aid _) (x.cat z) := by
  apply allShows .rfl
  intro K
  refine ⟨fromRows eye 0, ?_, Budget.left⟩
  rw [Assay.Page.mat_cat,fromCols_mul_fromRows,mul_eye,Matrix.mul_zero,add_zero,x.push_aid]

lemma cat_right : S.Witness z (Langlands.aid _) (x.cat z) := by
  apply allShows .rfl
  intro K
  refine ⟨fromRows 0 eye, ?_, Budget.right⟩
  rw [Assay.Page.mat_cat,fromCols_mul_fromRows,mul_eye,Matrix.mul_zero,zero_add,z.push_aid]

lemma from_pair {a : A.Same D} {z : s.Page p E} {f : Mor a.sum.obj E.obj}
    (h : S.Witness x (bip.inl ≫ₐ f) z) (k : S.Witness y (bip.inr ≫ₐ f) z) :
    S.Witness (x.pair a y) f z := by
  apply ofShows (a.left.symm.trans h.same)
  intro ε he
  filter_upwards [h.shows he, k.shows he]
  rintro K ⟨_,h,hb⟩ ⟨_,k,kb⟩
  exact ⟨_,by rw [Assay.Page.push_pair,h,k,mul_fromCols], hb.cols kb⟩

lemma from_cat {f} (h : S.Witness x f y) (k : S.Witness z f y) :
    S.Witness (x.cat z) f y := by
  apply ofShows h.same
  intro ε he
  filter_upwards [h.shows he, k.shows he]
  rintro K ⟨_,h,hb⟩ ⟨_,k,kb⟩
  exact ⟨_,by rw [Assay.Page.push_cat,h,k,mul_fromCols], hb.cols kb⟩

lemma pair_fst (a : A.Same D) : S.Witness (x.pair a y) bip.fst x := by
  apply from_pair
  · rw [bip.inl_fst]; exact aid
  · rw [bip.inr_fst]; exact zero a.symm

lemma pair_snd (a : A.Same D) : S.Witness (x.pair a y) bip.snd y := by
  apply from_pair
  · rw [bip.inl_snd]; exact zero a
  · rw [bip.inr_snd]; exact aid

lemma pair {x' : s.Page p A'} {y' : s.Page p D'} {f g}
    (h : S.Witness x f x') (k : S.Witness y g y') {a : A.Same D} {a' : A'.Same D'} :
    S.Witness (x.pair a y) (bip.map f g) (x'.pair a' y') := by
  apply from_pair
  · rw [bip.inl_map]; exact h.seq (pair_inl a')
  · rw [bip.inr_map]; exact k.seq (pair_inr a')

end Witness
end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
