module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
import Mathlib.Tactic.Linarith

/-!
# Partitions of frequency intervals

Useful lemmas: `FBand.exists_partition`, `FBand.Partition.induction`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
namespace FBand

open Set

variable {L M a b c : ℝ}

section
variable (I J : FBand L)

lemma interior_subset_region : I.interior ⊆ I.region := Ioo_subset_Ioc_self

lemma region_nonempty : I.region.Nonempty := nonempty_Ioc.mpr I.lt

lemma hi_mem : I.hi ∈ I.region := ⟨I.lt, le_rfl⟩

@[simp] lemma region_subset_iff : I.region ⊆ J.region ↔ I ≤ J :=
  (Ioc_subset_Ioc_iff I.lt).trans and_comm

lemma disjoint_region_iff :
    Disjoint I.region J.region ↔ I.hi ≤ J.lo ∨ J.hi ≤ I.lo := by
  rw [region, region, Ioc_disjoint_Ioc]
  simp [I.lt.not_ge, J.lt.not_ge, or_comm]

lemma not_disjoint_region :
    ¬Disjoint I.region I.region := fun h ↦ I.region_nonempty.ne_empty h.eq_bot_of_self

lemma len_mono {I J : FBand L} (h : I ≤ J) : I.len ≤ J.len :=
  sub_le_sub h.2 h.1

lemma shift_lower (t : ℝ) : (I.shift t).lower = I.lower * Real.exp t :=
  Real.exp_add _ _

lemma shift_upper (t : ℝ) : (I.shift t).upper = I.upper * Real.exp t :=
  Real.exp_add _ _

lemma shift_moment (t : ℝ) : (I.shift t).moment = I.moment * Real.exp t := by
  simp only [moment, shift_lower, shift_upper, sub_mul]

lemma mem_shift_region (t x : ℝ) : x ∈ (I.shift t).region ↔ x-t ∈ I.region := by
  simp [region, lt_sub_iff_add_lt]

lemma shift_injective (t : ℝ) :
    Function.Injective (fun I : FBand L ↦ I.shift t) := by
  intro I J h
  simpa [← shift_add] using congrArg (fun I ↦ FBand.shift I (-t)) h

@[simp] lemma shift_neg_shift (t : ℝ) : (I.shift t).shift (-t) = I := by simp [← shift_add]
@[simp] lemma shift_shift_neg (t : ℝ) : (I.shift (-t)).shift t = I := by simp [← shift_add]

end

namespace Partition

variable {I J : FBand L} {s t : Finset (FBand L)}

lemma mem (h : Partition s a b) (x : ℝ) :
    (∃ I ∈ s, x ∈ I.region) ↔ x ∈ Ioc a b := by
  rw [← h.union_eq]
  simp

lemma subset (h : Partition s a b) (hI : I ∈ s) : I.region ⊆ Ioc a b :=
  fun x hx ↦ (h.mem x).mp ⟨I,hI,hx⟩

lemma lo (h : Partition s a b) (hI : I ∈ s) : a ≤ I.lo :=
  ((Ioc_subset_Ioc_iff I.lt).mp (h.subset hI)).2

lemma hi (h : Partition s a b) (hI : I ∈ s) : I.hi ≤ b :=
  ((Ioc_subset_Ioc_iff I.lt).mp (h.subset hI)).1

lemma bound (h : Partition s J.lo J.hi) (hI : I ∈ s) : I ≤ J :=
  ⟨h.lo hI, h.hi hI⟩

lemma empty (a : ℝ) : Partition (∅ : Finset (FBand L)) a a :=
  ⟨by simp, by simp, le_rfl⟩

lemma singleton (I : FBand L) : Partition {I} I.lo I.hi :=
  ⟨by simp, by simp [region], I.lt.le⟩

lemma eq_empty (h : Partition s a a) : s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro I hI
  exact lt_irrefl _ ((h.lo hI).trans_lt (I.lt.trans_le (h.hi hI)))

lemma disjoint_next (h : Partition s a b) (k : Partition t b c) : Disjoint s t :=
  Finset.disjoint_left.mpr fun _ hI hJ ↦ lt_irrefl _ ((h.hi hI).trans_lt
    ((k.lo hJ).trans_lt (FBand.lt _)))

variable [DecidableEq (FBand L)]

lemma union (h : Partition s a b) (k : Partition t b c) :
    Partition (s ∪ t) a c := by
  refine ⟨?_, ?_, h.le.trans k.le⟩
  · rw [Finset.coe_union]
    exact h.disjoint.union k.disjoint fun I hI J hJ _ ↦ (disjoint_region_iff ..).mpr
      (.inl ((h.hi hI).trans (k.lo hJ)))
  · rw [← Ioc_union_Ioc_eq_Ioc h.le k.le, ← h.union_eq, ← k.union_eq]
    ext; simp [or_and_right, exists_or]

lemma append (h : Partition s a I.lo) :
    Partition (insert I s) a I.hi := by
  simpa [Finset.union_comm s] using h.union (singleton I)

lemma tail (h : Partition s a I.hi) (hI : I ∈ s) :
    Partition (s.erase I) a I.lo := by
  refine ⟨h.disjoint.subset (Finset.coe_subset.mpr (Finset.erase_subset ..)), ?_, h.lo hI⟩
  ext x
  simp only [mem_iUnion, Finset.mem_erase, exists_prop]
  constructor
  · rintro ⟨J,⟨hne,hJ⟩,hx⟩
    obtain ⟨h₁,h₂⟩ := h.subset hJ hx
    exact ⟨h₁, not_lt.mp fun hl ↦ Set.disjoint_left.mp (h.disjoint hJ hI hne) hx ⟨hl,h₂⟩⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨J,hJ,hx⟩ := (h.mem x).mpr ⟨h₁,h₂.trans I.lt.le⟩
    refine ⟨J,⟨?_,hJ⟩,hx⟩
    rintro rfl; exact h₂.not_gt hx.1

@[elab_as_elim]
lemma induction {motive : (s : Finset (FBand L)) → (b : ℝ) → Partition s a b → Prop}
    (empty : motive ∅ a (.empty a))
    (append : ∀ {s} (I), (h : Partition s a (FBand.lo I)) → I ∉ s → motive s I.lo h →
      motive (insert I s) I.hi h.append)
    {s b} (h : Partition s a b) : motive s b h := by
  induction s using Finset.strongInductionOn generalizing b
  rename_i s ih
  rcases lt_or_eq_of_le h.le with hl|rfl
  · obtain ⟨I,hI,hb⟩ := (h.mem b).mpr ⟨hl,le_rfl⟩
    have := le_antisymm hb.2 (h.hi hI)
    subst b
    have h' := h.tail hI
    simpa [hI] using append I h' (Finset.notMem_erase _ _)
      (ih _ (Finset.erase_ssubset hI) h')
  · obtain rfl := h.eq_empty
    exact empty

lemma shift (h : Partition s a b) (u : ℝ) :
    Partition (s.image (·.shift u)) (a+u) (b+u) := by
  induction h using Partition.induction with
  | empty => simpa using Partition.empty (a+u)
  | append I h _ ih =>
    rw [Finset.image_insert]
    exact (ih : Partition _ (a+u) (I.shift u).lo).append

omit [DecidableEq (FBand L)] in
lemma telescoping {G : Type*} [AddCommGroup G] (h : Partition s a b) (f : ℝ → G) :
    ∑ I ∈ s, (f I.hi - f I.lo) = f b - f a := by
  classical
  induction h using Partition.induction with
  | empty => simp
  | append I _ hx ih => rw [Finset.sum_insert hx, ih]; abel

omit [DecidableEq (FBand L)] in
lemma sum_len (h : Partition s a b) : ∑ I ∈ s, I.len = b - a :=
  h.telescoping id

omit [DecidableEq (FBand L)] in
lemma sum_moment (h : Partition s a b) : ∑ I ∈ s, I.moment = Real.exp b - Real.exp a :=
  h.telescoping Real.exp

end Partition

/-- Partition any interval into bands of length `c`, allowing one shorter band abutting
the left endpoint. -/
lemma exists_tiling (hab : a ≤ b) (hc : 0 < c) (hL : c ≤ L) :
    ∃ s : Finset (FBand L), Partition s a b ∧
      ∀ I ∈ s, I.len = c ∨ (I.lo = a ∧ I.len ≤ c) := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/c)
  rw [div_lt_iff₀ hc] at hn
  induction n generalizing b with
  | zero => simp at hn; exact (hab.not_gt hn).elim
  | succ n ih =>
    rcases lt_or_eq_of_le hab with h|rfl
    case inr => exact ⟨∅, .empty a, by simp⟩
    by_cases h' : b-a ≤ c
    · let I : FBand L := ⟨a,b,h,h'.trans hL⟩
      exact ⟨{I}, .singleton I, by simpa using Or.inr ⟨show I.lo = a from rfl, h'⟩⟩
    · push_cast at hn
      obtain ⟨s,p,H⟩ := ih (b := b-c) (by linarith) (by linarith)
      let I : FBand L := ⟨b-c,b,by linarith,by linarith⟩
      refine ⟨insert I s, (p : Partition s a I.lo).append, fun J hJ ↦ ?_⟩
      rcases Finset.mem_insert.mp hJ with rfl|hJ
      · left
        simp [I, len]
      · exact H J hJ

lemma exists_partition (hab : a ≤ b) (hL : 0 < L) :
    ∃ s : Finset (FBand L), Partition s a b := by
  obtain ⟨s,h,_⟩ := exists_tiling hab hL le_rfl
  exact ⟨s,h⟩

lemma exists_partition_small (hab : a ≤ b) (hL : 0 < L) (hc : 0 < c) :
    ∃ s : Finset (FBand L), Partition s a b ∧ ∀ I ∈ s, I.len ≤ c := by
  obtain ⟨s,h,H⟩ := exists_tiling hab (lt_min hL hc) (min_le_left ..)
  exact ⟨s,h,fun I hI ↦ le_trans ((H I hI).elim Eq.le And.right) (min_le_right ..)⟩

/-- Extend a disjoint family to a partition. -/
lemma exists_partition_superset (hab : a ≤ b) (hL : 0 < L) {s : Finset (FBand L)}
    (dis : (s : Set (FBand L)).PairwiseDisjoint region)
    (low : ∀ I ∈ s, a ≤ I.lo) (high : ∀ I ∈ s, I.hi ≤ b) :
    ∃ t : Finset (FBand L), Partition t a b ∧ s ⊆ t := by
  classical
  induction s using Finset.strongInductionOn generalizing b
  rename_i s ih
  rcases s.eq_empty_or_nonempty with rfl|hne
  · obtain ⟨t,ht⟩ := exists_partition hab hL
    exact ⟨t,ht,Finset.empty_subset _⟩
  obtain ⟨I,hI,hmax⟩ := s.exists_max_image hi hne
  have ss := Finset.erase_subset I s
  have H (J) (hJ : J ∈ s.erase I) : J.hi ≤ I.lo :=
    ((disjoint_region_iff ..).mp (dis (ss hJ) hI (Finset.mem_erase.mp hJ).1)).resolve_right
      (J.lt.trans_le (hmax _ (ss hJ))).not_ge
  obtain ⟨u,hu,sub⟩ := ih _ (Finset.erase_ssubset hI) (low I hI)
    (dis.subset ss) (fun _ h ↦ low _ (ss h)) H
  obtain ⟨v,hv⟩ := exists_partition (high I hI) hL
  refine ⟨_, hu.append.union hv, ?_⟩
  refine fun J hJ ↦ Finset.mem_union_left _ (Finset.mem_insert.mpr ?_)
  exact or_iff_not_imp_left.mpr fun h ↦ sub (Finset.mem_erase.mpr ⟨h,hJ⟩)

lemma exists_partition_mem (I : FBand L) (ha : a ≤ I.lo) (hb : I.hi ≤ b) :
    ∃ t : Finset (FBand L), Partition t a b ∧ I ∈ t := by
  classical
  have hL := I.len_pos.trans_le I.len_le
  obtain ⟨u,hu⟩ := exists_partition ha hL
  obtain ⟨v,hv⟩ := exists_partition hb hL
  exact ⟨_, hu.append.union hv, by simp⟩

end FBand
end OAI.NumberTheory.Langlands.ArithmeticIntersections
