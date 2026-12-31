module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Apart increments
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable {P : Type} [AddCommGroup P] [Lattice P]

/-- Disjoint nonnegative increments. -/
def Apart (a b : P) : Prop := a ⊓ b = 0

namespace Apart

variable {a b c : P}

lemma symm (h : Apart a b) : Apart b a := (inf_comm ..).trans h

lemma fst (h : Apart a b) : 0 ≤ a := h.ge.trans inf_le_left

lemma snd (h : Apart a b) : 0 ≤ b := h.symm.fst

lemma zero (ha : 0 ≤ a) : Apart a 0 := inf_eq_right.mpr ha

lemma mono (h : Apart a b) (hc : 0 ≤ c) (hcb : c ≤ b) : Apart a c :=
  le_antisymm ((inf_le_inf_left _ hcb).trans h.le) (le_inf h.fst hc)

lemma poi' [Module ℝ P] (h : Apart a b) (x : ℕ) : Apart (poi x a) (poi x b) := by
  rw [Apart, ← poi_inf, h, map_zero]

lemma axes [Module ℝ P] {x y : ℕ} (hne : x ≠ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Apart (poi x a) (poi y b) := by
  apply le_antisymm _ (le_inf (poi_nonneg.mpr ha) (poi_nonneg.mpr hb))
  refine ⟨fun i => ?_, fun i => ?_⟩
  · change (poi x a).1 i ⊓ (poi y b).1 i ≤ 0
    rcases eq_or_ne x i with rfl | hn
    · exact inf_le_right.trans (by simp [hne])
    · exact inf_le_left.trans (by simp [hn.symm])
  · exact inf_le_left.trans (by change (poi x a).2 i ≤ 0; simp)

variable [IsOrderedAddMonoid P]

lemma add (h : Apart a b) (h' : Apart a c) : Apart a (b + c) := by
  apply le_antisymm _ (le_inf h.fst (add_nonneg h.snd h'.snd))
  apply le_trans _ h'.le
  refine le_inf inf_le_left (sub_nonpos.mp ?_)
  exact le_trans (le_inf ((sub_le_self _ h'.snd).trans inf_le_left)
    (sub_le_iff_le_add.mpr inf_le_right)) h.le

lemma sum {ι : Type} {s : Finset ι} {p : ι → P} (ha : 0 ≤ a)
    (h : ∀ i ∈ s, Apart a (p i)) : Apart a (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero ha
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h _ (by simp)) (ih (fun i hi => h i (by simp [hi])))

lemma meet (h : Apart a b) (d : P) : (d - a) ⊓ (d - b) = d - (a + b) := by
  have := add_inf b a (d - (a + b))
  rw [h.symm, add_zero, ← sub_sub, sub_add_cancel, sub_right_comm, sub_add_cancel] at this
  simpa only [sub_sub, add_comm b a] using this.symm

lemma restrict (h : Apart a b) (d : P) : d ⊓ (d + b - a) = d - a := by
  simpa [← sub_sub] using h.symm.meet (d + b)

lemma nsmul (h : Apart a b) (n : ℕ) : Apart a (n • b) := by
  induction n with
  | zero => rw [zero_smul]; exact zero h.fst
  | succ n ih => rw [succ_nsmul]; exact ih.add h

lemma smul [Module ℝ P] [PosSMulMono ℝ P] (h : Apart a b) {t : ℝ} (ht : 0 ≤ t) :
    Apart a (t • b) := by
  obtain ⟨n, hn⟩ := exists_nat_ge t
  apply (h.nsmul n).mono (smul_nonneg ht h.snd)
  simpa only [Nat.cast_smul_eq_nsmul] using smul_le_smul_of_nonneg_right hn h.snd

end Apart

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
