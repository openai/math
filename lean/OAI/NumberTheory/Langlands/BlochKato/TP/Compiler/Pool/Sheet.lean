module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool.Entry

import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Folding a sheet

A square of actors on two axes sums to zero on every row. Take partial
row sums as passengers after de-anchoring. These have small support
because they can be taken either from the left or from the right.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
open Stock Spec

def band (B : ℕ) : Finset ℤ := Finset.Icc (-B) B

lemma mem_band {B : ℕ} {n : ℤ} : n ∈ band B ↔ |n| ≤ B :=
  Finset.mem_Icc.trans abs_le.symm

lemma card_band (B : ℕ) : (band B).card = 2*B+1 := by
  rw [band,Int.card_Icc]; omega

lemma band_sub {R : Type*} [AddCommGroup R] (f : ℤ → R) (B : ℕ) :
    ∑ n ∈ band B, (f n - f (n+1)) = f (-B) - f (B+1) := by
  rw [band,Finset.sum_Icc_eq_sum_Ico_add _ (by omega), Finset.sum_Ico_int_sub]
  abel

lemma band_succ {B : ℕ} {n : ℤ} (hn : n ∈ band B) :
    n+1 ∈ band B ∨ n+1 = B+1 := by
  rw [band,Finset.mem_Icc] at *
  omega

variable {ι : Type}

open Classical in
def rowVec (i j : ι) (m n : ℤ) : ι → ℤ :=
  fun k => if k=i then n else if k=j then m else 0

variable (i j : ι)

lemma rowVec_mono {m n n' : ℤ} (h : n ≤ n') : rowVec i j m n ≤ rowVec i j m n' := by
  intro k
  unfold rowVec; split <;> [exact h; exact le_rfl]

lemma rowVec_step (m n : ℤ) :
    rowVec i j m (n+1) = rowVec i j m n + rowVec i j 0 1 := by
  funext k
  simp only [rowVec,Pi.add_apply]; split_ifs <;> simp

lemma rowVec_step_post (N : ℕ) : post N (rowVec i j 0 1) ≤ pad (1/N) := by
  intro k
  change (rowVec i j 0 1 k:ℝ)/N ≤ 1/N ∧ -((rowVec i j 0 1 k:ℝ)/N) ≤ 1/N
  unfold rowVec
  split_ifs <;> simp

lemma rowVec_band {B : ℕ} {m n : ℤ} (hm : m ∈ band B) (hn : n ∈ band B) (k : ι) :
    |rowVec i j m n k| ≤ B := by
  unfold rowVec
  split_ifs
  · exact mem_band.mp hn
  · exact mem_band.mp hm
  · simp

variable {i j}
variable {R A : Type} [CommRing R] [Ring A] {N : ℕ}

private lemma support_sum {J : Type} {s : Finset J} {v : J → R}
    {S : Site ι R A N} {z}
    (hz : z ∈ (S.showMap (∑ a ∈ s, v a)).coeff.support) :
    ∃ a ∈ s, z ∈ (S.showMap (v a)).coeff.support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hz
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,map_add] at hz
    simp only [Finset.exists_mem_insert]
    exact (Finset.mem_union.mp (Finsupp.support_add hz)).elim Or.inl (fun h => .inr (ih h))

private lemma support_raw {S : Site ι R A N} (hn : 0 < (N:ℝ)) {d : ℝ} {z z₀ y} {x : R}
    (hx : S.shift x (post N y + pad (d/N)))
    (hz : z ∈ (S.showMap (raw S z₀ x)).coeff.support) (k : ι) :
    (z k : ℝ) ≤ y k - z₀ k + d + 1 ∧ -(z k : ℝ) ≤ z₀ k - y k + d + 1 := by
  have h := S.support _ _ (S.laws.mul (S.move_shift (-z₀)) hx) z hz k
  have hi := h.1
  have lo := h.2
  simp only [post,point,pad,Pi.add_apply,Prod.fst_add,Prod.snd_add,Pi.neg_apply,Int.cast_neg,
    ← neg_div,← add_div,div_le_div_iff_of_pos_right hn] at hi lo
  constructor <;> linarith only [hi,lo]

/-- A finite sheet with vanishing row totals. -/
structure Sheet (g : Speed) (S : Site ι R A g.N) (C : ℕ) (D : ℝ) (i j : ι) where
  val : ℤ → ℤ → R
  shift : ∀ m n, S.shift (val m n) (post g.N (rowVec i j m n) + pad (2*D/g.N))
  balance : ∀ m, ∑ n ∈ band (C*g.N), val m n = 0

namespace Sheet

variable {g : Speed} {S : Site ι R A g.N} {C : ℕ} {D δ : ℝ} (w : Sheet g S C D i j)

def carry (m n : ℤ) : R :=
  ∑ k ∈ (band (C*g.N)).filter (n ≤ ·), raw S (rowVec i j m n) (w.val m k)

lemma left (m : ℤ) : w.carry m (-(C*g.N : ℕ)) = 0 := by
  rw [carry, Finset.filter_true_of_mem (by
    intro k hk; exact (Finset.mem_Icc.mp hk).1)]
  simp only [raw,← Finset.mul_sum,w.balance,mul_zero]

lemma right (m : ℤ) : w.carry m ((C*g.N : ℕ)+1) = 0 := by
  rw [carry, Finset.filter_false_of_mem (by
    intro k hk
    exact not_le.mpr (Int.lt_add_one_iff.mpr (Finset.mem_Icc.mp hk).2)), Finset.sum_empty]

lemma rule (m : ℤ) {n : ℤ} (hn : n ∈ band (C*g.N)) :
    w.carry m n =
    raw S (rowVec i j m n) (w.val m n) + S.move (rowVec i j 0 1) * w.carry m (n+1) := by
  let I := band (C*g.N)
  have split : I.filter (n ≤ ·) = insert n (I.filter (n+1 ≤ ·)) := by
    ext k; simp only [Finset.mem_filter,Finset.mem_insert]
    by_cases h : k=n
    · subst k; simp [I,hn]
    · rw [or_iff_right h]
      exact and_congr Iff.rfl (by omega)
  rw [carry,split,Finset.sum_insert (by simp),carry,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [raw,raw,← mul_assoc,← S.move_add,rowVec_step]
  congr 2
  abel

lemma tiny (guard : Guard g C D δ) (m n : ℤ) : Tiny g S (w.carry m n) := by
  intro z hz a
  have left : w.carry m n =
      - ∑ k ∈ (band (C*g.N)).filter (fun k => ¬ n ≤ k), raw S (rowVec i j m n) (w.val m k) := by
    rw [eq_neg_iff_add_eq_zero, carry, Finset.sum_filter_add_sum_filter_not]
    simp only [raw,← Finset.mul_sum,w.balance,mul_zero]
  have lo : -(z a:ℝ) ≤ g.tick := by
    obtain ⟨k,hk,hz'⟩ := support_sum hz
    have h := (support_raw g.N_pos' (w.shift m k) hz' a).2
    have mono := rowVec_mono i j (m := m) (Finset.mem_filter.mp hk).2 a
    linarith only [h,guard.telescope, Int.cast_le (R := ℝ) |>.mpr mono]
  rw [left,map_neg,AddMonoidAlgebra.coeff_neg,Finsupp.support_neg] at hz
  have hi : (z a:ℝ) ≤ g.tick := by
    obtain ⟨k,hk,hz'⟩ := support_sum hz
    have h := (support_raw g.N_pos' (w.shift m k) hz' a).1
    have mono := rowVec_mono i j (m := m) (lt_of_not_ge (Finset.mem_filter.mp hk).2).le a
    linarith only [h,guard.telescope, Int.cast_le (R := ℝ) |>.mpr mono]
  exact_mod_cast abs_le.mpr ⟨neg_le.mp lo,hi⟩

def Stocked (p : Pool R) : Prop :=
  ∀ m ∈ band (C*g.N), ∀ n ∈ band (C*g.N),
    p.Reads S (p.symbol (w.carry m n)) (w.carry m n)

lemma stock (guard : Guard g C D δ) : Can (Tiny g S) (chips g C) w.Stocked := by
  classical
  let I := band (C*g.N)
  let V := (I ×ˢ I).image (fun v => w.carry v.1 v.2)
  have ok : ∀ x ∈ V, Tiny g S x := by
    intro x hx
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hx
    exact w.tiny guard _ _
  have cost : V.card ≤ (chips g C).2 := by
    apply le_trans (Nat.cast_le.mpr Finset.card_image_le)
    simp [I,Finset.card_product,card_band,chips,sq]
  refine (Can.passengers ok cost (chips_nonneg _ _).1).imp ?_
  intro p hp m hm n hn
  exact p.reads_symbol _ (hp (Finset.mem_image.mpr ⟨(m,n),Finset.mem_product.mpr ⟨hm,hn⟩,rfl⟩))

variable {w} {p : Pool R} {T : Type} {u : T → R} {F : T → p.Code ι}

/-- Row-local formulas lift to a full sheet certificate. -/
lemma Stocked.cert (hw : w.Stocked p) (guard : Guard g C D δ) (f : ℤ → ℤ → p.Code ι)
    (hf : ∀ m n, p.Fine g.N (f m n) 0 2 1)
    (hr : ∀ m n, p.Reads S (f m n) (raw S (rowVec i j m n) (w.val m n))) :
    (∑ m ∈ band (C*g.N), ∑ n ∈ band (C*g.N), p.zp (rowVec i j m n) * f m n)
      ∈ (p.script S u F).certifiable C g.N := by
  refine sum_mem (fun m hm => ?_)
  let c (n) : p.Code ι := p.symbol (w.carry m n)
  let charge n := p.zp (rowVec i j m n) * c n
  have telescope : ∑ n ∈ band (C*g.N), (charge n - charge (n+1)) = 0 := by
    rw [band_sub]
    simp only [charge,c,w.left,w.right,symbol_zero,mul_zero,sub_zero]
  rw [← sub_zero (∑ n ∈ _, _), ← telescope, ← Finset.sum_sub_distrib]
  refine sum_mem (fun n hn => ?_)
  dsimp only [charge]
  rw [rowVec_step,p.zp_add,mul_assoc,← mul_sub,← mul_sub]
  refine certify guard (rowVec_band _ _ hm hn) ?_ ?_
  · have pad0 : (0 : Box ι) ≤ pad (1/g.N) :=
      pad_nonneg (div_nonneg zero_le_one g.N_pos'.le)
    refine ((hf m n).mono pad0 le_rfl le_rfl).sub ?_
    refine ((p.fine_symbol _ _).mono pad0 (by norm_num) le_rfl).sub ?_
    refine ((p.fine_zp _ _).mul (p.fine_symbol _ _)).mono ?_ (by norm_num) le_rfl
    rw [add_zero]
    exact rowVec_step_post _ _ _
  · have suc : p.Reads S (c (n+1)) (w.carry m (n+1)) := by
      rcases band_succ hn with h|h
      · exact hw _ hm _ h
      · unfold c
        rw [h,w.right,symbol_zero]
        exact p.reads_zero _
    have eq : raw S (rowVec i j m n) (w.val m n) -
        (w.carry m n - S.move (rowVec i j 0 1)*w.carry m (n+1)) = 0 := by
      rw [w.rule m hn,add_sub_cancel_right,sub_self]
    rw [← eq]
    exact (hr m n).sub ((hw _ hm _ hn).sub ((p.reads_zp _ _).mul suc))

end Sheet
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Pool
