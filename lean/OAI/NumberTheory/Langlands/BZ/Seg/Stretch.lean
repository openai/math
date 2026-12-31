module

public import OAI.NumberTheory.Langlands.BZ.Unlinked

/-!
# Greedy decomposition into unlinked segments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ.Seg

variable {K : Type} [NontriviallyNormedField K]

/-- The letter multiset. -/
def span (s : Seg K) : Multiset (Letter K) := s.letters

@[simp] lemma card_span (s : Seg K) : s.span.card = s.ht + 1 := by simp [span]
lemma nodup_span (s : Seg K) : s.span.Nodup := s.nodup_letters
lemma mem_span {s : Seg K} {x : Letter K} : x ∈ s.span ↔ x ∈ s.letters := Iff.rfl

lemma shift_up (s : Seg K) (i : ℕ) : (s.letter (i+1)).shift 1 = s.letter i :=
  Letter.ext rfl (by simp; ring)

lemma up_gap (s : Seg K) : (s.letter 0).shift 1 ∉ s.span := by
  intro h
  obtain ⟨i,_,e⟩ := s.mem_letters.mp h
  have := congrArg Letter.exp e
  simp at this; linarith

lemma down_gap (s : Seg K) : s.letter (s.ht+1) ∉ s.span := by
  intro h
  obtain ⟨i,hi,e⟩ := s.mem_letters.mp h
  have := s.letter_injective e
  omega

lemma span_injective : Function.Injective (span (K := K)) := by
  intro s t e
  have g : s.ht = t.ht := by simpa using congrArg Multiset.card e
  obtain ⟨i,_,a⟩ := t.mem_letters.mp
    (mem_span.mp (e ▸ mem_span.mpr (s.letter_mem 0 (by omega))))
  obtain ⟨j,_,b⟩ := s.mem_letters.mp
    (mem_span.mp (e.symm ▸ mem_span.mpr (t.letter_mem 0 (by omega))))
  have be := congrArg Letter.base b
  refine Seg.ext (Letter.ext be ?_) g
  have := congrArg Letter.exp b
  have := congrArg Letter.exp a
  simp [g] at *
  linarith

structure Stretch (s : Seg K) (m : Multiset (Letter K)) : Prop where
  le : s.span ≤ m
  above : (s.letter 0).shift 1 ∉ m
  below : s.letter (s.ht+1) ∉ m

variable {s t : Seg K} {m : Multiset (Letter K)} {x y : Letter K}

lemma Stretch.up (h : s.Stretch m) (xs : x ∈ s.span) (ym : y ∈ m) (e : x.shift 1 = y) :
    y ∈ s.span := by
  subst y
  obtain ⟨i,hi,rfl⟩ := s.mem_letters.mp xs
  cases i with
  | zero => exact (h.above ym).elim
  | succ i => rw [shift_up]; exact s.letter_mem i (by omega)

lemma Stretch.down (h : s.Stretch m) (xs : x ∈ s.span) (ym : y ∈ m) (e : y.shift 1 = x) :
    y ∈ s.span := by
  obtain ⟨i,hi,rfl⟩ := s.mem_letters.mp xs
  have ee : y = s.letter (i+1) := by
    rw [← shift_up] at e
    exact Letter.ext (by simpa using congrArg Letter.base e) (by simpa using congrArg Letter.exp e)
  subst y
  rcases hi.eq_or_lt with rfl|l
  · exact (h.below ym).elim
  exact s.letter_mem _ l

lemma stretch_of_longest (le : s.span ≤ m) (mx : ∀ t : Seg K, t.span ≤ m → t.ht ≤ s.ht) :
    s.Stretch m := by
  refine ⟨le, fun up => ?_, fun dn => ?_⟩
  · let t : Seg K := ⟨s.toLetter.shift (1/2),s.ht+1⟩
    have te : t.exp = s.exp + (1/2) := rfl
    have th : t.ht = s.ht+1 := rfl
    refine Nat.not_succ_le_self _ (mx t
      ((Multiset.le_iff_subset t.nodup_span).mpr ?_))
    intro x hx
    obtain ⟨i,hi,rfl⟩ := t.mem_letters.mp hx
    change i ≤ s.ht+1 at hi
    cases i with
    | zero =>
      rw [show t.letter 0 = (s.letter 0).shift 1 from Letter.ext rfl (by simp [te,th]; ring)]
      exact up
    | succ i =>
      rw [show t.letter (i+1) = s.letter i from Letter.ext rfl (by simp [te,th]; ring)]
      exact Multiset.mem_of_le le (s.letter_mem _ (by omega))
  · let t : Seg K := ⟨s.toLetter.shift (-(1/2)),s.ht+1⟩
    have te : t.exp = s.exp + (-(1/2)) := rfl
    have th : t.ht = s.ht+1 := rfl
    refine Nat.not_succ_le_self _ (mx t
      ((Multiset.le_iff_subset t.nodup_span).mpr ?_))
    intro x hx
    obtain ⟨i,hi,rfl⟩ := t.mem_letters.mp hx
    rw [show t.letter i = s.letter i from Letter.ext rfl (by simp [te,th]; ring)]
    rcases hi.eq_or_lt with rfl | l
    · exact dn
    exact Multiset.mem_of_le le (s.letter_mem _ (Nat.le_of_lt_succ l))

lemma exists_stretch (ne : m ≠ 0) : ∃ s, Stretch s m := by
  let A := {n | ∃ s : Seg K, s.span ≤ m ∧ s.ht = n}
  have b : BddAbove A := by
    use m.card
    rintro _ ⟨s,l,rfl⟩
    exact le_trans (by simp) (Multiset.card_le_card l)
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero ne
  have n : A.Nonempty := ⟨_,x.toSeg,by simpa [span],rfl⟩
  obtain ⟨s,l,e⟩ := Nat.sSup_mem n b
  exact ⟨s,stretch_of_longest l (fun t k => e.symm ▸ le_csSup b ⟨_,k,rfl⟩)⟩

lemma Stretch.captures (h : s.Stretch m) (l : t.span ≤ m) (xs : x ∈ s.span) (xt : x ∈ t.span) :
    t.span ≤ s.span := by
  have mem i hi := Multiset.mem_of_le l (t.letter_mem i hi)
  obtain ⟨i,hi,rfl⟩ := t.mem_letters.mp xt
  clear xt
  have z : t.letter 0 ∈ s.span := by
    induction i with
    | zero => exact xs
    | succ i ih =>
      exact ih (by omega) (h.up xs (mem i (by omega)) (t.shift_up i))
  apply (Multiset.le_iff_subset t.nodup_span).mpr
  intro y yt
  obtain ⟨j,hj,rfl⟩ := t.mem_letters.mp yt
  clear yt
  induction j with
  | zero => exact z
  | succ j ih => exact h.down (ih (by omega)) (mem _ hj) (t.shift_up j)

lemma Stretch.unlinked (h : s.Stretch m) (l : t.span ≤ m) : s.Unlinked t := by
  right
  by_cases e : t.span ≤ s.span
  · exact Or.inl (Multiset.subset_of_le e)
  right
  intro x xs y yt
  have ym := Multiset.mem_of_le l yt
  have no : y ∉ s.span := fun ys => e (h.captures l ys yt)
  exact ⟨fun k => no (k ▸ xs),fun k => no (h.up xs ym k),fun k => no (h.down xs ym k)⟩

lemma span_le_expand {l : Multiset (Seg K)} (hs : s ∈ l) : s.span ≤ expand l :=
  (Multiset.le_iff_subset s.nodup_span).mpr fun _ hx => mem_expand.mpr ⟨_,hs,hx⟩

lemma Stretch.mem {l : Multiset (Seg K)} (h : s.Stretch (expand l)) (hl : PairwiseUnlinked l) :
    s ∈ l := by
  classical
  let x := s.letter 0
  have xs : x ∈ s.span := s.letter_mem _ (by omega)
  obtain ⟨_,u,v⟩ := mem_expand.mp (Multiset.mem_of_le h.le xs)
  have ne : l.filter (fun t => x ∈ t.span) ≠ 0 :=
    fun e => Multiset.notMem_zero _ (e ▸ Multiset.mem_filter.mpr ⟨u,v⟩)
  obtain ⟨t,tl,mx⟩ := Multiset.exists_max_image (fun t => t.span.card) ne
  obtain ⟨tl,xt⟩ := Multiset.mem_filter.mp tl
  suffices sub : s.span ≤ t.span by
    rwa [span_injective (sub.antisymm (h.captures (span_le_expand tl) xs xt))]
  apply (Multiset.le_iff_subset s.nodup_span).mpr
  intro y hy
  obtain ⟨i,hi,rfl⟩ := s.mem_letters.mp hy
  induction i with
  | zero => exact xt
  | succ i ih =>
    obtain ⟨w,a,b⟩ := mem_expand.mp (Multiset.mem_of_le h.le hy)
    rcases hl t tl w a with sub | sub | f
    · have k := mx w (Multiset.mem_filter.mpr ⟨a,sub xt⟩)
      have le : t.span ≤ w.span := (Multiset.le_iff_subset t.nodup_span).mpr sub
      rw [Multiset.eq_of_le_of_card_le le k]
      exact b
    · exact sub b
    · exact ((f _ (ih (by omega) (s.letter_mem i (by omega))) _ b).2.2 (s.shift_up i)).elim

lemma greedy (m : Multiset (Letter K)) :
    ∃! l : Multiset (Seg K), PairwiseUnlinked l ∧ expand l = m := by
  induction m using Multiset.strongInductionOn with
  | _ m ih =>
    rcases eq_or_ne m 0 with rfl | ne
    · refine ⟨0,⟨.zero,expand_zero⟩, fun l hl => ?_⟩
      by_contra n
      obtain ⟨s,hs⟩ := Multiset.exists_mem_of_ne_zero n
      have := Multiset.card_le_card (span_le_expand hs)
      simp [hl.2] at this
    obtain ⟨s,h⟩ := exists_stretch ne
    obtain ⟨m,e⟩ := exists_add_of_le h.le
    subst_vars
    have lt : m < s.span + m := by simp [pos_iff_ne_zero, ← Multiset.card_pos]
    obtain ⟨l,⟨u,rfl⟩,uniq⟩ := ih m lt
    refine ⟨s ::ₘ l, ⟨u.cons (fun t k => h.unlinked ((span_le_expand k).trans lt.le)),
      expand_cons ..⟩, fun w ⟨u',e⟩ => ?_⟩
    rw [← e] at h
    obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem (h.mem u')
    rw [expand_cons] at e
    rw [uniq w ⟨u'.subset (fun _ h => Multiset.mem_cons_of_mem h),
      add_left_cancel e⟩]

end OAI.NumberTheory.Langlands.BZ.Seg
