module

public import OAI.NumberTheory.Langlands.BZ.Segment

/-!
# Elementary API for segments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]

namespace Letter

variable (x : Letter K)

@[simp] lemma shift_zero : x.shift 0 = x :=
  Letter.ext rfl (add_zero _)

lemma shift_shift (a b : ℝ) : (x.shift a).shift b = x.shift (a + b) :=
  Letter.ext rfl (add_assoc _ _ _)

@[simp] lemma letter_toSeg_zero : x.toSeg.letter 0 = x := by
  refine Letter.ext rfl ?_
  simp

@[simp] lemma letters_toSeg : x.toSeg.letters = [x] := by
  simp [Seg.letters]

end Letter

namespace Seg

variable (s : Seg K)

lemma letter_injective : Function.Injective s.letter := by
  intros i j h
  have he := congrArg Letter.exp h
  rw [exp_letter, exp_letter] at he
  exact_mod_cast sub_right_injective (add_left_cancel he)

lemma nodup_letters : s.letters.Nodup :=
  List.nodup_range.map s.letter_injective

lemma sum_letters_rank : (s.letters.map Letter.rank).sum = s.rank := by
  simp [letters, rank, Function.comp_def]

lemma letter_mem (i : ℕ) (hi : i ≤ s.ht) : s.letter i ∈ s.letters :=
  s.mem_letters.mpr ⟨i, hi, rfl⟩

variable {s}

lemma base_of_mem {x : Letter K} (hx : x ∈ s.letters) : x.base = s.base := by
  obtain ⟨_, _, rfl⟩ := s.mem_letters.mp hx; rfl

lemma rank_of_mem {x : Letter K} (hx : x ∈ s.letters) : x.rank = s.base.rank := by
  obtain ⟨_, _, rfl⟩ := s.mem_letters.mp hx; rfl

@[simp] lemma toSeg_toLetter_iff : s.toLetter.toSeg = s ↔ s.ht = 0 :=
  ⟨fun h => congrArg Seg.ht h.symm, fun h => ext rfl h.symm⟩

end Seg

@[simp] lemma expand_zero : expand (K := K) 0 = 0 := by simp [expand]

@[simp] lemma expand_singleton (s : Seg K) : expand {s} = ↑s.letters := by simp [expand]

lemma expand_add (m m' : Multiset (Seg K)) : expand (m + m') = expand m + expand m' := by
  simp [expand]

lemma expand_cons (s : Seg K) (m : Multiset (Seg K)) :
    expand (s ::ₘ m) = ↑s.letters + expand m := by
  simp [expand]

@[simp] lemma expand_map_toSeg (m : Multiset (Letter K)) : expand (m.map Letter.toSeg) = m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons x m ih => simp [expand_cons, ih]

lemma mem_expand {x : Letter K} {m : Multiset (Seg K)} :
    x ∈ expand m ↔ ∃ s ∈ m, x ∈ s.letters := by simp [expand]

lemma sum_expand_rank (m : Multiset (Seg K)) :
    ((expand m).map Letter.rank).sum = (m.map Seg.rank).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons s m ih => simp [expand_cons, ih, s.sum_letters_rank]

lemma Seg.exists_ascending (m : Multiset (Seg K)) :
    ∃ l : List (Seg K), ↑l = m ∧ l.Pairwise (fun s t => s.exp ≤ t.exp) := by
  induction m using Quotient.inductionOn with
  | _ l =>
    let r (s t : Seg K) := decide (s.exp ≤ t.exp)
    refine ⟨l.mergeSort r, Multiset.coe_eq_coe.mpr (l.mergeSort_perm _), ?_⟩
    apply List.Pairwise.imp _ (List.pairwise_mergeSort (le := r) ?_ ?_ l)
    · exact fun h => of_decide_eq_true h
    · simp only [r, decide_eq_true_eq]; exact fun _ _ _ => le_trans
    · simp only [r, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _

lemma Seg.exists_descending (m : Multiset (Seg K)) :
    ∃ l : List (Seg K), ↑l = m ∧ l.Pairwise (fun s t => t.exp ≤ s.exp) := by
  obtain ⟨l, rfl, hl⟩ := Seg.exists_ascending m
  exact ⟨l.reverse, by simp, List.pairwise_reverse.mpr hl⟩

end OAI.NumberTheory.Langlands.BZ
