module

public import OAI.NumberTheory.Langlands.BZ.SegmentBasic

/-!
# Elementary unlinkage criteria
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]

namespace Seg

variable {s t : Seg K}

lemma unlinked_self (s : Seg K) : s.Unlinked s := .inl (fun _ h => h)

@[symm] lemma Unlinked.symm (h : s.Unlinked t) : t.Unlinked s := by
  rcases h with h|h|h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr fun y hy x hx =>
      let H := h x hx y hy
      ⟨H.1.symm, H.2.2, H.2.1⟩)

lemma unlinked_comm : s.Unlinked t ↔ t.Unlinked s := ⟨.symm, .symm⟩

/-- Same translation orbit. -/
def Aligned (s t : Seg K) : Prop :=
  s.base = t.base ∧ ∃ d : ℤ, (s.letter 0).exp - (t.letter 0).exp = d

lemma aligned_self (s : Seg K) : s.Aligned s := ⟨rfl, 0, by simp⟩

@[symm] lemma Aligned.symm (h : s.Aligned t) : t.Aligned s := by
  obtain ⟨h, d, hd⟩ := h
  exact ⟨h.symm, -d, by rw [Int.cast_neg, ← hd, neg_sub]⟩

lemma Aligned.trans {u : Seg K} (h : s.Aligned t) (k : t.Aligned u) : s.Aligned u := by
  obtain ⟨h, d, hd⟩ := h
  obtain ⟨k, e, he⟩ := k
  exact ⟨h.trans k, d+e, by rw [Int.cast_add, ← hd, ← he, sub_add_sub_cancel]⟩

lemma aligned_of_shift {x y : Letter K} (hx : x ∈ s.letters) (hy : y ∈ t.letters)
    (d : ℤ) (he : x.shift d = y) : s.Aligned t := by
  obtain ⟨i, _, rfl⟩ := s.mem_letters.mp hx
  obtain ⟨j, _, rfl⟩ := t.mem_letters.mp hy
  have hb := congrArg Letter.base he
  refine ⟨hb, i - j - d, ?_⟩
  have h := congrArg Letter.exp he
  simp only [Letter.exp_shift, exp_letter] at *
  push_cast
  linarith

lemma unlinked_of_not_aligned (h : ¬ s.Aligned t) : s.Unlinked t := by
  refine .inr (.inr fun x hx y hy => ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩)
  · exact aligned_of_shift hx hy 0 (by simpa using e)
  · exact aligned_of_shift hx hy 1 (by simpa using e)
  · exact (aligned_of_shift hy hx 1 (by simpa using e)).symm

lemma unlinked_of_ne_base (h : s.base ≠ t.base) : s.Unlinked t :=
  unlinked_of_not_aligned (fun e => h e.1)

lemma subset_of_diff (hb : s.base = t.base) (i : ℕ)
    (he : (s.letter 0).exp - (t.letter 0).exp = i) (hi : i + t.ht ≤ s.ht) :
    t.letters ⊆ s.letters := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := t.mem_letters.mp hx
  refine s.mem_letters.mpr ⟨i+j, by omega, Letter.ext hb ?_⟩
  rw [exp_letter, exp_letter] at *
  push_cast at *
  linarith

lemma Aligned.subset_of_close (h : s.Aligned t) (hlt : |s.exp - t.exp| < 1)
    (ht : t.ht ≤ s.ht) :
    t.letters ⊆ s.letters := by
  obtain ⟨hb, d, hd⟩ := h
  have he := hd
  simp only [exp_letter, Nat.cast_zero, sub_zero] at hd
  have ht' : (t.ht : ℝ) ≤ s.ht := by exact_mod_cast ht
  rcases abs_lt.mp hlt with ⟨hl, hr⟩
  have h₀ : 0 ≤ d := by
    have H : -1 < d := by exact_mod_cast (show (-1 : ℝ) < d by linarith)
    omega
  refine subset_of_diff hb d.toNat (by rw [he]; norm_cast; omega) ?_
  have H : d + (t.ht : ℤ) < s.ht + 1 := by
    exact_mod_cast (show (d : ℝ) + t.ht < s.ht + 1 by linarith)
  omega

lemma unlinked_of_close (h : |s.exp - t.exp| < 1) : s.Unlinked t := by
  by_cases ha : s.Aligned t
  · rcases le_total t.ht s.ht with ht | ht
    · exact .inr (.inl (ha.subset_of_close h ht))
    · rw [abs_sub_comm] at h
      exact .inl (ha.symm.subset_of_close h ht)
  · exact unlinked_of_not_aligned ha

lemma unlinked_of_eq_exp (h : s.exp = t.exp) : s.Unlinked t :=
  unlinked_of_close (by rw [h]; simp)

end Seg

lemma unlinked_toSeg_iff (x y : Letter K) :
    x.toSeg.Unlinked y.toSeg ↔ x.shift 1 ≠ y ∧ y.shift 1 ≠ x := by
  by_cases h : x = y
  · subst y
    have hx : x.shift 1 ≠ x := by
      intro e
      have he := congrArg Letter.exp e
      simp at he
    exact iff_of_true (Seg.unlinked_self _) ⟨hx, hx⟩
  · simp [Seg.Unlinked, List.subset_def, h, Ne.symm h]

namespace PairwiseUnlinked

variable {m m' : Multiset (Seg K)}

lemma of_close (h : ∀ s ∈ m, ∀ t ∈ m, |s.exp - t.exp| < 1) :
    PairwiseUnlinked m :=
  fun s hs t ht => Seg.unlinked_of_close (h s hs t ht)

lemma of_eq_exp (b : ℝ) (h : ∀ s ∈ m, s.exp = b) : PairwiseUnlinked m :=
  fun s hs t ht => Seg.unlinked_of_eq_exp ((h s hs).trans (h t ht).symm)

lemma of_abs_lt (h : ∀ s ∈ m, |s.exp| < 1/2) : PairwiseUnlinked m :=
  of_close (fun s hs t ht => (abs_sub _ _).trans_lt (by linarith [h s hs, h t ht]))

lemma subset (h : PairwiseUnlinked m) (h' : m' ⊆ m) : PairwiseUnlinked m' :=
  fun s hs t ht => h s (h' hs) t (h' ht)

lemma zero : PairwiseUnlinked (K := K) 0 := by simp [PairwiseUnlinked]

lemma singleton (s : Seg K) : PairwiseUnlinked {s} := by simp [PairwiseUnlinked, Seg.unlinked_self]

lemma add (h : PairwiseUnlinked m) (h' : PairwiseUnlinked m')
    (hc : ∀ s ∈ m, ∀ t ∈ m', s.Unlinked t) :
    PairwiseUnlinked (m + m') := by
  intro s hs t ht
  rcases Multiset.mem_add.mp hs with hs|hs <;> rcases Multiset.mem_add.mp ht with ht|ht
  · exact h s hs t ht
  · exact hc s hs t ht
  · exact (hc t ht s hs).symm
  · exact h' s hs t ht

lemma cons {s : Seg K} (h : PairwiseUnlinked m) (hs : ∀ t ∈ m, s.Unlinked t) :
    PairwiseUnlinked (s ::ₘ m) := by
  rw [← Multiset.singleton_add]
  exact (singleton s).add h (by simpa using hs)

end PairwiseUnlinked

end OAI.NumberTheory.Langlands.BZ
