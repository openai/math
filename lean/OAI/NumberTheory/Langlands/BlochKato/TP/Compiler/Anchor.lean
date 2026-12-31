module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.StencilTools
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith

/-!
# Counting anchors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

/-- Integers in [-x,x], for x nonnegative. -/
def fence (x : ℝ) : Finset ℤ := Finset.Icc (-⌊x⌋) ⌊x⌋

lemma mem_fence {x : ℝ} {k : ℤ} : k ∈ fence x ↔ |(k:ℝ)| ≤ x := by
  rw [fence,Finset.mem_Icc,neg_le,Int.le_floor,Int.le_floor,Int.cast_neg,abs_le,neg_le]

lemma card_fence {x : ℝ} (hx : 0 ≤ x) : (fence x).card ≤ 2*x+1 := by
  rw [fence,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg]
  push_cast
  linarith only [Int.floor_le x]
  have := Int.floor_nonneg.mpr hx
  omega

variable {ι R : Type*}

lemma post_le_pad {N : ℕ} (hN : 0 < N) {z : ι → ℤ} {x : ℝ} :
    post N z ≤ pad x ↔ ∀ i, |(z i : ℝ)| ≤ x * N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  change (∀ i, (z i:ℝ)/N ≤ x ∧ -((z i:ℝ)/N) ≤ x) ↔ _
  simp only [← neg_div, div_le_iff₀ hn, abs_le]
  exact forall_congr' fun _ => and_comm.trans (and_congr neg_le Iff.rfl)

/-- When the anchor is close to a box containing zero, round to
an anchor in the box. -/
lemma post_clip {N : ℕ} (hN : 0 < N) {D : ℝ} (hD : 0 ≤ D)
    {b : Box ι} (hb : 0 ≤ b) {z : ι → ℤ} (hz : post N z ≤ b + pad (D/N)) :
    ∃ y, post N y ≤ b ∧ post N (z-y) ≤ pad ((D+1)/N) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have aux (i) : ∃ k : ℤ, ((k:ℝ)/N ≤ (b i).1 ∧ -((k:ℝ)/N) ≤ (b i).2) ∧
      |((z i-k:ℤ):ℝ)| ≤ D+1 := by
    have h₁ : (z i:ℝ) ≤ (b i).1 * N + D := by
      simpa only [add_mul,div_mul_cancel₀ _ hn.ne'] using
        (div_le_iff₀ hn).mp (show (z i:ℝ)/N ≤ (b i).1 + D/N from (hz i).1)
    have h₂ : -(z i:ℝ) ≤ (b i).2 * N + D := by
      have h : -((z i:ℝ)/N) ≤ (b i).2 + D/N := (hz i).2
      rwa [← neg_div,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne'] at h
    have a₁ := mul_nonneg (show (0:ℝ) ≤ (b i).1 from (hb i).1) hn.le
    have a₂ := mul_nonneg (show (0:ℝ) ≤ (b i).2 from (hb i).2) hn.le
    simp only [Int.cast_sub, ← neg_div,div_le_iff₀ hn,abs_le]
    by_cases hl : (z i:ℝ) > D+1
    · refine ⟨z i - ⌈D⌉, ?_⟩
      simp only [Int.cast_sub]
      constructor <;> constructor <;> linarith only [hl,h₁,a₂,hD,Int.le_ceil D,Int.ceil_lt_add_one D]
    by_cases hr : (z i:ℝ) < -(D+1)
    · refine ⟨z i + ⌈D⌉, ?_⟩
      simp only [Int.cast_add]
      constructor <;> constructor <;> linarith only [hr,h₂,a₁,hD,Int.le_ceil D,Int.ceil_lt_add_one D]
    refine ⟨0, ?_⟩
    simpa only [Int.cast_zero,neg_zero,sub_zero] using
      And.intro ⟨a₁,a₂⟩ ⟨le_of_not_gt hr, le_of_not_gt hl⟩
  choose y hy hy' using aux
  refine ⟨y,fun i => hy i, ?_⟩
  rw [post_le_pad hN, div_mul_cancel₀ _ hn.ne']
  exact hy'

namespace Stencil

variable [Ring R] {s : Stencil ι R} {N : ℕ} {D : ℝ} {b : Box ι}
    {shift : R → Box ι → Prop}

/-- Uniform absolute bound on anchors. -/
def Bounded (s : Stencil ι R) (x : ℝ) : Prop :=
  ∀ z ∈ s.support, ∀ i, |(z i : ℝ)| ≤ x

variable {x : ℝ}

lemma Fits.bounded (hs : s.Fits shift N D b) (hN : 0 < N) (hb : b ≤ pad x) :
    s.Bounded (x*N + D) := by
  intro z hz
  have := (hs.price z (Finsupp.mem_support_iff.mp hz)).trans (add_le_add hb le_rfl)
  rwa [← pad_add,post_le_pad hN,add_mul,div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne'] at this

lemma Thin.card (hs : s.Thin) (hb : s.Bounded x) (hx : 0 ≤ x) :
    s.support.card ≤ 2*x+1 := by
  apply le_trans _ (card_fence hx)
  rw [Nat.cast_le]
  obtain ⟨i,a,h⟩ := hs
  refine Finset.card_le_card_of_injOn (fun z => z i) (fun z hz => mem_fence.mpr (hb z hz i)) ?_
  intro z hz z' hz' he
  funext j
  by_cases hj : j = i
  · subst j; exact he
  rw [h z (Finsupp.mem_support_iff.mp hz) j hj,h z' (Finsupp.mem_support_iff.mp hz') j hj]

lemma Narrow.card (hs : s.Narrow) (hb : s.Bounded x) (hx : 0 ≤ x) :
    s.support.card ≤ (2*x+1)^2 := by
  have h : ((fence x).card:ℝ)^2 ≤ (2*x+1)^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (card_fence hx) _
  apply le_trans _ h
  rw [sq,← Nat.cast_mul,Nat.cast_le,← Finset.card_product]
  obtain ⟨i,j,a,h⟩ := hs
  refine Finset.card_le_card_of_injOn (fun z => (z i,z j))
    (fun z hz => Finset.mem_product.mpr
      ⟨mem_fence.mpr (hb z hz i), mem_fence.mpr (hb z hz j)⟩) ?_
  intro z hz z' hz' he
  funext k
  by_cases hi : k = i
  · subst k; exact congrArg Prod.fst he
  by_cases hj : k = j
  · subst k; exact congrArg Prod.snd he
  rw [h z (Finsupp.mem_support_iff.mp hz) k hi hj,
      h z' (Finsupp.mem_support_iff.mp hz') k hi hj]

end Stencil
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
