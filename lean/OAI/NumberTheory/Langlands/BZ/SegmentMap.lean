module

public import OAI.NumberTheory.Langlands.BZ.LetterBasic
public import OAI.NumberTheory.Langlands.BZ.SegmentBasic

/-!
# Operations on segments and multisegments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K]

namespace Letter

variable (x y : Letter K)

lemma shift_injective (r : ℝ) : Function.Injective fun x : Letter K => x.shift r := by
  refine Function.LeftInverse.injective (g := fun x => x.shift (-r)) ?_
  intro x; simp [shift_shift]

lemma shift_eq_iff (r : ℝ) : x.shift r = y ↔ x = y.shift (-r) := by
  constructor
  · rintro rfl
    simp [shift_shift]
  · rintro rfl
    simp [shift_shift]

lemma dual_shift (r : ℝ) : (x.shift r).dual = x.dual.shift (-r) :=
  Letter.ext rfl (by simp [add_comm])

lemma conjugate_shift (r : ℝ) : (x.shift r).conjugate = x.conjugate.shift r := rfl

lemma hermDual_shift (r : ℝ) : (x.shift r).hermDual = x.hermDual.shift (-r) :=
  Letter.ext rfl (by simp [add_comm])

lemma twist_shift [LocalFld K] [IsUltrametricDist K] (r : ℝ) (χ : LocalChar K) :
    (x.shift r).twist χ = (x.twist χ).shift r :=
  Letter.ext rfl (add_right_comm _ _ _)

end Letter

namespace Seg

variable (s : Seg K)

@[simp] lemma shift_zero : s.shift 0 = s :=
  ext s.toLetter.shift_zero rfl

lemma shift_shift (a b : ℝ) : (s.shift a).shift b = s.shift (a + b) :=
  ext (s.toLetter.shift_shift a b) rfl

@[simp] lemma getElem_letters (i : ℕ) (h : i < s.letters.length) :
    s.letters[i] = s.letter i := by simp [letters]

lemma letters_shift (r : ℝ) : (s.shift r).letters = s.letters.map (fun x => x.shift r) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_map, getElem_letters]
  exact Letter.ext rfl (add_right_comm _ _ _)

lemma letters_conjugate : s.conjugate.letters = s.letters.map Letter.conjugate := by
  simp only [letters, List.map_map]
  rfl

lemma letters_twist [LocalFld K] [IsUltrametricDist K] (χ : LocalChar K) :
    (s.twist χ).letters = s.letters.map (fun x => x.twist χ) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  simp only [List.getElem_map, getElem_letters, letter, toLetter_twist, ht_twist,
    Letter.twist_shift]

private lemma letters_rev (t : Seg K) (f : Letter K → Letter K)
    (he : t.toLetter = f s.toLetter) (hh : t.ht = s.ht)
    (hf : ∀ x r, f (x.shift r) = (f x).shift (-r)) :
    t.letters = s.letters.reverse.map f := by
  refine List.ext_getElem (by simp [hh]) fun i hi _ => ?_
  rw [List.getElem_map, List.getElem_reverse, getElem_letters, getElem_letters, length_letters]
  rw [length_letters, hh] at hi
  rw [letter, letter, he, hh, hf]
  congr 1
  rw [Nat.add_sub_cancel, Nat.cast_sub (by omega)]
  ring

lemma letters_dual : s.dual.letters = s.letters.reverse.map Letter.dual :=
  s.letters_rev _ _ rfl rfl Letter.dual_shift

lemma letters_hermDual : s.hermDual.letters = s.letters.reverse.map Letter.hermDual :=
  s.letters_rev _ _ rfl rfl Letter.hermDual_shift

end Seg

section Map

variable {K' : Type} [NontriviallyNormedField K']
  (f : Letter K → Letter K') (g : Seg K → Seg K')

lemma expand_map
    (hg : ∀ s, (↑(g s).letters : Multiset _) = (Multiset.ofList s.letters).map f)
    (m : Multiset (Seg K)) :
    expand (m.map g) = (expand m).map f := by
  induction m using Multiset.induction with
  | empty => simp
  | cons s m ih =>
    rw [Multiset.map_cons, expand_cons, expand_cons, Multiset.map_add, ih, hg]

lemma Seg.unlinked_map_iff
    (hg : ∀ s, (↑(g s).letters : Multiset _) = (Multiset.ofList s.letters).map f)
    (hf : Function.Injective f)
    (hs : (∀ x, f (x.shift 1) = (f x).shift 1) ∨ (∀ x, f (x.shift (-1)) = (f x).shift 1))
    (s t : Seg K) :
    (g s).Unlinked (g t) ↔ s.Unlinked t := by
  have mem (s : Seg K) (x : Letter K') :
      x ∈ (g s).letters ↔ ∃ y ∈ s.letters, f y = x := by
    rw [← Multiset.mem_coe, hg, Multiset.mem_map]
    rfl
  have mem' (t : Seg K) (x : Letter K) :
      f x ∈ (g t).letters ↔ x ∈ t.letters := by simp [mem, hf.eq_iff]
  have all (s : Seg K) (p : Letter K' → Prop) :
      (∀ x ∈ (g s).letters, p x) ↔ ∀ x ∈ s.letters, p (f x) := by simp [mem]
  have sub (s t : Seg K) :
      (g s).letters ⊆ (g t).letters ↔ s.letters ⊆ t.letters := by
    change (∀ x ∈ (g s).letters, x ∈ (g t).letters) ↔ (∀ x ∈ s.letters, x ∈ t.letters)
    simp only [all, mem']
  simp only [Unlinked, sub, all]
  rcases hs with hs|hs
  · simp only [← hs, ne_eq, hf.eq_iff]
  · have eq (x y : Letter K) : x.shift (-1) = y ↔ y.shift 1 = x := by
      rw [Letter.shift_eq_iff, neg_neg, eq_comm]
    simp only [← hs, ne_eq, hf.eq_iff, eq]
    simp only [and_comm]

end Map

lemma pairwiseUnlinked_map_iff {K' : Type} [NontriviallyNormedField K']
    (g : Seg K → Seg K') (hg : ∀ s t, (g s).Unlinked (g t) ↔ s.Unlinked t)
    (m : Multiset (Seg K)) :
    PairwiseUnlinked (m.map g) ↔ PairwiseUnlinked m := by
  simp [PairwiseUnlinked, hg]

lemma expand_shift
    (m : Multiset (Seg K)) (r : ℝ) :
    expand (m.map (fun s => s.shift r)) = (expand m).map (fun x => x.shift r) :=
  expand_map _ _
    (fun s => by rw [Seg.letters_shift]; rfl)
    m

lemma Seg.unlinked_shift_iff (r : ℝ)
    (s t : Seg K) :
    (s.shift r).Unlinked (t.shift r) ↔ s.Unlinked t :=
  unlinked_map_iff (fun x => x.shift r) (fun s => s.shift r)
    (fun s => by rw [Seg.letters_shift]; rfl)
    (Letter.shift_injective _)
    (.inl fun x => by simp [Letter.shift_shift, add_comm])
    s t

lemma pairwiseUnlinked_shift_iff
    (m : Multiset (Seg K)) (r : ℝ) :
    PairwiseUnlinked (m.map (fun s => s.shift r)) ↔ PairwiseUnlinked m :=
  pairwiseUnlinked_map_iff _ (Seg.unlinked_shift_iff r) m

lemma expand_hermDual
    (m : Multiset (Seg K)) :
    expand (m.map Seg.hermDual) = (expand m).map Letter.hermDual :=
  expand_map _ _
    (fun s => by rw [Seg.letters_hermDual, ← Multiset.map_coe, Multiset.coe_reverse])
    m

lemma Seg.unlinked_hermDual_iff
    (s t : Seg K) :
    (s.hermDual).Unlinked (t.hermDual) ↔ s.Unlinked t :=
  unlinked_map_iff Letter.hermDual Seg.hermDual
    (fun s => by rw [Seg.letters_hermDual, ← Multiset.map_coe, Multiset.coe_reverse])
    (Function.Involutive.injective Letter.hermDual_hermDual)
    (.inr fun x => by rw [Letter.hermDual_shift, neg_neg])
    s t

lemma pairwiseUnlinked_hermDual_iff
    (m : Multiset (Seg K)) :
    PairwiseUnlinked (m.map Seg.hermDual) ↔ PairwiseUnlinked m :=
  pairwiseUnlinked_map_iff _ (fun s t => Seg.unlinked_hermDual_iff s t) m

lemma expand_twist [LocalFld K] [IsUltrametricDist K]
    (m : Multiset (Seg K)) (χ : LocalChar K) :
    expand (m.map (fun s => s.twist χ)) = (expand m).map (fun x => x.twist χ) :=
  expand_map _ _
    (fun s => by rw [Seg.letters_twist]; rfl)
    m

lemma Seg.unlinked_twist_iff [LocalFld K] [IsUltrametricDist K] (χ : LocalChar K)
    (s t : Seg K) :
    (s.twist χ).Unlinked (t.twist χ) ↔ s.Unlinked t :=
  unlinked_map_iff (fun x => x.twist χ) (fun s => s.twist χ)
    (fun s => by rw [Seg.letters_twist]; rfl)
    (Letter.twist_injective _)
    (.inl fun x => x.twist_shift _ _)
    s t

lemma pairwiseUnlinked_twist_iff [LocalFld K] [IsUltrametricDist K]
    (m : Multiset (Seg K)) (χ : LocalChar K) :
    PairwiseUnlinked (m.map (fun s => s.twist χ)) ↔ PairwiseUnlinked m :=
  pairwiseUnlinked_map_iff _ (Seg.unlinked_twist_iff χ) m

lemma expand_dual
    (m : Multiset (Seg K)) :
    expand (m.map Seg.dual) = (expand m).map Letter.dual :=
  expand_map _ _
    (fun s => by rw [Seg.letters_dual, ← Multiset.map_coe, Multiset.coe_reverse])
    m

lemma Seg.unlinked_dual_iff [LocalFld K] [IsUltrametricDist K] [BasicTheory K]
    (s t : Seg K) :
    (s.dual).Unlinked (t.dual) ↔ s.Unlinked t :=
  unlinked_map_iff Letter.dual Seg.dual
    (fun s => by rw [Seg.letters_dual, ← Multiset.map_coe, Multiset.coe_reverse])
    (Function.Involutive.injective (fun x => Letter.dual_dual x))
    (.inr fun x => by rw [Letter.dual_shift, neg_neg])
    s t

lemma pairwiseUnlinked_dual_iff [LocalFld K] [IsUltrametricDist K] [BasicTheory K]
    (m : Multiset (Seg K)) :
    PairwiseUnlinked (m.map Seg.dual) ↔ PairwiseUnlinked m :=
  pairwiseUnlinked_map_iff _ (fun s t => Seg.unlinked_dual_iff s t) m

lemma expand_conjugate
    (m : Multiset (Seg K)) :
    expand (m.map Seg.conjugate) = (expand m).map Letter.conjugate :=
  expand_map _ _
    (fun s => by rw [Seg.letters_conjugate]; rfl)
    m

lemma Seg.unlinked_conjugate_iff [LocalFld K] [IsUltrametricDist K] [BasicTheory K]
    (s t : Seg K) :
    (s.conjugate).Unlinked (t.conjugate) ↔ s.Unlinked t :=
  unlinked_map_iff Letter.conjugate Seg.conjugate
    (fun s => by rw [Seg.letters_conjugate]; rfl)
    (Function.Involutive.injective (fun x => Letter.conjugate_conjugate x))
    (.inl fun x => x.conjugate_shift _)
    s t

lemma pairwiseUnlinked_conjugate_iff [LocalFld K] [IsUltrametricDist K] [BasicTheory K]
    (m : Multiset (Seg K)) :
    PairwiseUnlinked (m.map Seg.conjugate) ↔ PairwiseUnlinked m :=
  pairwiseUnlinked_map_iff _ (fun s t => Seg.unlinked_conjugate_iff s t) m

lemma card_expand (m : Multiset (Seg K)) :
    (expand m).card = m.card + (m.map Seg.ht).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons s m ih =>
    simp [expand_cons, ih]
    omega

lemma le_card_expand (m : Multiset (Seg K)) :
    m.card ≤ (expand m).card := by rw [card_expand]; omega

@[simp] lemma expand_eq_zero_iff (m : Multiset (Seg K)) :
    expand m = 0 ↔ m = 0 := by
  constructor
  · intro h
    simpa [h] using le_card_expand m
  · rintro rfl; exact expand_zero

lemma expand_eq_singleton_iff (m : Multiset (Seg K)) (x : Letter K) :
    expand m = {x} ↔ m = {x.toSeg} := by
  constructor
  · intro h
    have he : m.card = 1 := by
      have h₁ : m.card ≤ 1 := by simpa [h] using le_card_expand m
      have h₂ : m.card ≠ 0 := by
        intro h₂; rw [Multiset.card_eq_zero] at h₂; simp [h₂] at h
      omega
    obtain ⟨s, rfl⟩ := Multiset.card_eq_one.mp he
    rw [expand_singleton] at h
    have hs := congrArg Multiset.card h
    have hs' : s.ht = 0 := by simpa using hs
    rw [← s.toSeg_toLetter_iff.mpr hs'] at h ⊢
    simp at h
    rw [h]
  · rintro rfl; simp

end OAI.NumberTheory.Langlands.BZ
