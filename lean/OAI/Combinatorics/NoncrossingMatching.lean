import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
Opening words distinguish noncrossing matchings. The two-colour cup matrix has independent columns,
and Dyck words give a Catalan lower bound on the number of matchings.
-/

namespace OAI.Combinatorics.NoncrossingMatching

open Function Finset Matrix
noncomputable section

@[ext]
structure Pairing (n : ℕ) where
  partner : Fin n → Fin n
  partner_involutive : Involutive partner
  partner_ne : ∀ i, partner i ≠ i
  nested : ∀ (i j : Fin n), i < j → j < partner i →
    i < partner j ∧ partner j < partner i

variable {n : ℕ}

instance : Finite (Pairing n) := Finite.of_injective Pairing.partner (fun _ _ => Pairing.ext)

instance : Fintype (Pairing n) := Fintype.ofFinite _

def openingWord (m : Pairing n) (i : Fin n) : Bool := decide (i < m.partner i)

private lemma openingWord_eq_true (m : Pairing n) (i : Fin n) :
    openingWord m i ↔ i < m.partner i := by
  simp [openingWord]

private lemma openingWord_eq_false (m : Pairing n) (i : Fin n) :
    openingWord m i = false ↔ m.partner i < i := by
  simp [openingWord]; exact (le_iff_lt_or_eq).trans (by simp [m.partner_ne])

lemma openingWord_injective : Injective (openingWord (n := n)) := by
  intro m p h
  have eq_at_close : ∀ i : Fin n, openingWord p i = false → m.partner i = p.partner i := by
    intro i
    induction i using WellFoundedLT.induction with | _ i ih
    intro hi
    have ih' (k : Fin n) (a : k < i) := ih k a
    have pm : m.partner i < i := (openingWord_eq_false m i).1 (by rwa [h])
    have pp := (openingWord_eq_false ..).1 hi
    have asymm : ∀ a b : Pairing n, a.partner i < i → b.partner i < i →
        openingWord a = openingWord b → a.partner i < b.partner i →
        (∀ k < i, a.partner k < k → a.partner k = b.partner k) → False := by
      intro a b ha hb ab hp ih
      let u := b.partner i
      change _ < u at hp
      have hk :=
        a.nested _ _ hp (show u < a.partner
            (a.partner i) by simpa [a.partner_involutive _] using hb)
      simp only [a.partner_involutive _] at hk
      have v : u < a.partner u := (openingWord_eq_true ..).1 (by
        rw [ab]; exact (openingWord_eq_true ..).2 (by rw [show b.partner u = i from b.partner_involutive i]; exact hb))
      specialize ih (a.partner u) hk.2 (by rw [a.partner_involutive]; exact v)
      rw [a.partner_involutive] at ih
      have e : a.partner u = b.partner u := by nth_rw 2 [ih]; rw [b.partner_involutive]
      rw [e, show b.partner u = i from b.partner_involutive i] at hk; exact lt_irrefl _ hk.2
    by_contra hk
    rcases lt_or_gt_of_ne hk with ha|ha
    · exact asymm m p pm pp h ha (fun k hk ek => ih' k hk (h ▸ (openingWord_eq_false ..).2 ek))
    exact asymm p m pp pm h.symm ha (fun k hk ek => (ih' k hk
          ((openingWord_eq_false ..).2 ek)).symm)
  refine Pairing.ext (funext fun i => ?_)
  by_cases hi : p.partner i < i
  · exact eq_at_close i ((openingWord_eq_false ..).2 hi)
  · specialize eq_at_close (p.partner i) ((openingWord_eq_false ..).2 (by
      rw [p.partner_involutive]; exact lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (p.partner_ne i))))
    rw [p.partner_involutive] at eq_at_close
    nth_rw 1 [← eq_at_close]
    rw [m.partner_involutive]

/-- For alternating orientation, each arc can be oriented. Use ordinary cups of V ≅ k². At an
oriented cup the two matrix indices have to be the same. -/
def cupWeight (m : Pairing n) (w : Fin n → Bool) : ℂ :=
  open scoped Classical in
  if ∀ i, w (m.partner i) = w i then 1 else 0

def oppositeColorMatrix : Matrix (Fin n → Bool) (Pairing n) ℂ :=
  open scoped Classical in
  of fun w m => if ∀ i, w (m.partner i) = !(w i) then 1 else 0

lemma openingWord_partner (m : Pairing n) (i : Fin n) :
    openingWord m (m.partner i) = !(openingWord m i) := by
  by_cases h : openingWord m i = true
  · obtain hm := (openingWord_eq_true m i).1 h
    rw [h, Bool.not_true]
    apply (openingWord_eq_false ..).2
    simpa [m.partner_involutive _]
  · have h : openingWord m i = false := by simpa using h
    rw [h, Bool.not_false]
    exact (openingWord_eq_true ..).2
      (by simpa [m.partner_involutive _] using (openingWord_eq_false m i).1 h)

lemma le_openingWord_of_oppositeColorMatrix_ne_zero (m : Pairing n) {w : Fin n → Bool}
    (h : oppositeColorMatrix w m ≠ 0) :
    toLex w ≤ toLex (openingWord m) := by
  classical
  rw [oppositeColorMatrix, of_apply] at h
  split at h
  swap
  · contradiction
  rename_i eqn
  apply le_of_not_gt
  rintro ⟨i, pre, h⟩
  change openingWord m i < w i at h
  have hi : openingWord m i = false := by simpa using h.ne_top
  have wi : w i = true := by simpa using h.ne_bot
  specialize pre (m.partner i) ((openingWord_eq_false ..).1 hi)
  change openingWord m (m.partner i) = w (m.partner i) at pre
  have c := pre
  rw [openingWord_partner, hi, eqn i, wi] at c
  contradiction

lemma oppositeColorMatrix_openingWord (m : Pairing n) :
    oppositeColorMatrix (openingWord m) m = 1 := by
  classical
  simp [oppositeColorMatrix, openingWord_partner]

lemma oppositeColorMatrix_mulVec_injective (n : ℕ) :
    Injective (oppositeColorMatrix (n := n)).mulVec := by
  classical
  intro x y e
  by_contra ne
  have : ∃ m, x m ≠ y m := Function.ne_iff.mp ne
  let s := {m | x m ≠ y m}
  obtain ⟨m, xm, bound⟩ := Set.Finite.exists_maximalFor (fun p => toLex (openingWord p)) s
    (Set.toFinite _) this
  have z : (oppositeColorMatrix *ᵥ (x-y)) (openingWord m) = 0 := by rw [mulVec_sub,e,sub_self];rfl
  rw [mulVec, dotProduct, Finset.sum_eq_single m, oppositeColorMatrix_openingWord, one_mul] at z
  · exact xm (sub_eq_zero.mp z)
  swap
  · simp
  intro p _ hm
  rcases eq_or_ne (x p) (y p) with zz|hz
  · simp [zz]
  by_cases h : oppositeColorMatrix (openingWord m) p = 0
  · rw [h, zero_mul]
  obtain b := le_openingWord_of_oppositeColorMatrix_ne_zero p h
  have c : m = p := openingWord_injective (toLex_inj.mp (le_antisymm b (bound hz b)))
  exact (hm c.symm).elim

lemma even_card_Ioo_partner (m : Pairing n) (i : Fin n) : Even (#(Ioo i (m.partner i))) := by
  let s := Ioo i (m.partner i)
  let a := s.filter fun j => j < m.partner j
  let b := s.filter fun j => ¬ j < m.partner j
  have sz : #a+#b=#s := card_filter_add_card_filter_not _
  have eq : #a=#b := by
    refine card_bij (fun j _ => m.partner j) ?_ (fun _ _ _ _ h => m.partner_involutive.injective h)
      ?_
    · intro j hj
      simp only [a, mem_filter, s, mem_Ioo] at hj
      simp [b, s, m.nested _ _ hj.1.1 hj.1.2, m.partner_involutive _, hj.2.le]
    intro j hj
    simp only [b, mem_filter, s, mem_Ioo] at hj
    refine ⟨m.partner j, mem_filter.mpr ⟨mem_Ioo.mpr (m.nested _ _ hj.1.1 hj.1.2), ?_⟩,
        m.partner_involutive _⟩
    simpa [m.partner_involutive _] using lt_of_le_of_ne (not_lt.mp hj.2) (m.partner_ne _)
  exact ⟨#a, by rw [← show s = Ioo _ _ from rfl, ← sz, eq]⟩

def parityBit (i : Fin n) : Bool := decide (i.val % 2 = 1)

lemma parityBit_partner (m : Pairing n) (i : Fin n) :
    parityBit (m.partner i) = !(parityBit i) := by
  have lt (j : Fin n) (h : j < m.partner j) : parityBit (m.partner j) = !(parityBit j) := by
    have e := even_card_Ioo_partner m j
    rw [Fin.card_Ioo] at e
    obtain ⟨k, e⟩ := e
    change j.val < _ at h
    apply Bool.eq_iff_iff.mpr
    simp [parityBit]
    omega
  rcases lt_or_gt_of_ne (m.partner_ne i) with hl|hl
  · obtain e := lt (m.partner i) (by simpa [m.partner_involutive _])
    rw [m.partner_involutive] at e
    rw [e]
    simp
  exact lt i hl

private def flipOdd (w : Fin n → Bool) (i : Fin n) : Bool := Bool.xor (w i) (parityBit i)

lemma cupWeight_eq_oppositeColorMatrix (w : Fin n → Bool) (m : Pairing n) :
    cupWeight m w = oppositeColorMatrix (flipOdd w) m := by
  classical
  have hj : (∀ i, flipOdd w (m.partner i) = !(flipOdd w i)) ↔ ∀ i, w (m.partner i) = w i := by
    apply forall_congr'; intro i; simp only [flipOdd, parityBit_partner]
    cases parityBit i <;> cases w i <;> cases w (m.partner i) <;> decide
  simp only [cupWeight, oppositeColorMatrix, of_apply, hj]

private def cupMatrix : Matrix (Fin n → Bool) (Pairing n) ℂ := of fun w m => cupWeight m w

lemma cupMatrix_mulVec_injective : Injective (cupMatrix (n := n)).mulVec := by
  intro x y h
  apply oppositeColorMatrix_mulVec_injective n
  funext w
  have ht := congrFun h (flipOdd w)
  have e m := cupWeight_eq_oppositeColorMatrix (flipOdd w) m
  have st : flipOdd (flipOdd w) = w := funext fun i => by
    dsimp [flipOdd]; cases w i <;> cases parityBit i <;> decide
  simpa only [mulVec, dotProduct, cupMatrix, of_apply, cupWeight_eq_oppositeColorMatrix,
      st] using ht

private def Adjacent (m p : Pairing n) (i j : Fin n) := j = m.partner i ∨ j = p.partner i
/-- Equivalence classes are exactly the circles formed by composing two crossingless matchings
on same feet. -/
private abbrev InSameLoop (m p : Pairing n) := Relation.EqvGen (Adjacent m p)

abbrev Loops (m p : Pairing n) :=
  Quotient (Setoid.mk (InSameLoop m p) (Relation.EqvGen.is_equivalence _))

noncomputable instance loopsFintype (m p : Pairing n) : Fintype (Loops m p) := Fintype.ofFinite _

end

end OAI.Combinatorics.NoncrossingMatching

namespace OAI.Combinatorics.NoncrossingMatching

open Finset Function Matrix DyckStep
open scoped Classical ComplexOrder

noncomputable section
variable {d : ℕ}

private def height (w : DyckWord) (i : ℕ) : ℤ :=
  ((w.toList.take i).count U : ℤ) - (w.toList.take i).count D

private lemma height_nonneg (w : DyckWord) (i : ℕ) : 0 ≤ height w i := by
  dsimp only [height]; apply sub_nonneg.mpr; exact_mod_cast w.count_D_le_count_U i

private lemma height_zero (w : DyckWord) : height w 0 = 0 := by simp [height]

private lemma height_length (w : DyckWord) : height w w.toList.length = 0 := by
  simp [height, w.count_U_eq_count_D]

private lemma height_succ (w : DyckWord) (i : ℕ) (h : i < w.toList.length) :
    height w (i+1) = height w i + if w.toList[i] = U then 1 else -1 := by
  unfold height
  rw [List.take_succ_eq_append_getElem h]
  cases he : w.toList[i] <;> simp_all <;> omega

private abbrev Words (d : ℕ) := {p : DyckWord // p.semilength = d}

private theorem Words.length_eq (w : Words d) : w.1.toList.length = 2*d :=
  w.1.two_mul_semilength_eq_length ▸ by rw [w.2]

private def IsUp (w : Words d) (i : Fin (2*d)) : Prop :=
  w.1.toList[i.val]'(by rw [w.length_eq]; exact i.isLt) = U

private lemma isUp_iff_height_lt (w : Words d) (i : Fin (2*d)) :
    IsUp w i ↔ height w.1 i.val < height w.1 (i.val+1) := by
  rw [height_succ w.1 i.val (by rw [w.length_eq]; exact i.isLt)]
  split <;> rename_i hj <;> dsimp only [IsUp] <;> simp [hj]

private def Chord (w : Words d) (i j : Fin (2*d)) :=
  i < j ∧ height w.1 i.val = height w.1 (j.val+1) ∧
  ∀ k : ℕ, i.val < k → k ≤ j.val → height w.1 i.val < height w.1 k

private lemma isUp_left_of_chord {w : Words d} {i j} (h : Chord w i j) : IsUp w i :=
  (isUp_iff_height_lt ..).2 (h.2.2 _ (by simp) h.1)

private lemma not_isUp_right_of_chord {w : Words d} {i j} (h : Chord w i j) : ¬ IsUp w j := by
  intro n
  exact (h.2.1.ge).not_gt ((h.2.2 _ h.1 le_rfl).trans ((isUp_iff_height_lt ..).1 n))

private lemma chord_nested {w : Words d} {i j a b} (h : Chord w i j) (g : Chord w a b) (h₁ : i < a)
    (h₂ : a < j) : b < j := by
  apply lt_of_not_ge
  intro hj
  have v := h.2.2 _ h₁ (le_of_lt h₂)
  rcases lt_or_eq_of_le hj with r|r
  · exact (h.2.1.ge.not_gt) (v.trans (g.2.2 (j.val+1) (Nat.lt_succ_of_le h₂.le) r))
  subst b
  rw [h.2.1, ←g.2.1] at v
  exact lt_irrefl _ v

private lemma chord_left_unique {w : Words d} {i₁ i₂ j} (h : Chord w i₁ j) (g : Chord w i₂ j) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with e|e|e
  · exact ((lt_irrefl j) (chord_nested h g e g.1)).elim
  · exact e
  · exact ((lt_irrefl j) (chord_nested g h e h.1)).elim

private lemma chord_right_unique {w : Words d} {i j₁ j₂} (h : Chord w i j₁) (g : Chord w i j₂) :
    j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with e|e|e
  · exact ((le_of_eq h.2.1.symm).not_gt (g.2.2 _ (Nat.lt_succ_of_le h.1.le) e)).elim
  · exact e
  · exact ((le_of_eq g.2.1.symm).not_gt (h.2.2 _ (Nat.lt_succ_of_le g.1.le) e)).elim

private lemma exists_chord_of_isUp {w : Words d} {i} (hi : IsUp w i) : ∃ j, Chord w i j := by
  classical
  let P : ℕ → Prop := fun k => i.val < k ∧ height w.1 k ≤ height w.1 i.val
  have hex : ∃ k, P k := ⟨2*d, i.isLt, by rw [show height w.1 (2*d) = 0 from (w.length_eq ▸ height_length w.1)]; exact height_nonneg ..⟩
  let k := Nat.find hex
  have h : P k := Nat.find_spec hex
  have h₁ : i.val < k := h.1
  have h₂ : height w.1 k ≤ height w.1 i.val := h.2
  have hn := Nat.find_min' hex (show P (2*d) from ⟨i.isLt, by rw [show height w.1 (2*d) = 0 from (w.length_eq ▸ height_length w.1)]; exact height_nonneg ..⟩)
  change k ≤ _ at hn
  have hg : i.val+1 < k := lt_of_le_of_ne h₁ (fun e => by rw [←e] at h₂; exact h₂.not_gt ((isUp_iff_height_lt ..).1 hi))
  have ek : k-1+1 = k := by omega
  have all (j : ℕ) (u : i.val < j) (v : j < k) : height w.1 i.val < height w.1 j :=
    lt_of_not_ge (fun c => Nat.find_min hex v (And.intro u c))
  refine ⟨⟨k-1, by omega⟩, ?_⟩
  refine ⟨show i.val < k-1 from Nat.lt_pred_iff.mpr hg, ?_, fun j u v => all j u ?_⟩
  · dsimp only; rw [ek]
    have E := height_succ w.1 (k-1) (by rw [w.length_eq]; omega)
    rw [ek] at E
    have := all (k-1) (by omega) (by omega)
    split at E <;> omega
  simp only at v; omega

private lemma exists_chord_of_not_isUp {w : Words d} {j} (hj : ¬ IsUp w j) : ∃ i, Chord w i j := by
  classical
  let s : Finset ℕ := filter (fun i => height w.1 i ≤ height w.1 (j.val+1)) (Icc 0 j.val)
  have hs : s.Nonempty := ⟨0, mem_filter.mpr ⟨mem_Icc.mpr (by simp), by rw [height_zero]; exact height_nonneg .. ⟩⟩
  let i := s.max' hs
  have h := mem_filter.mp (show i ∈ s from max'_mem s hs)
  have hi : i ≤ j.val := (mem_Icc.mp h.1).2
  have h₁ : height w.1 (j.val+1) < height w.1 j.val := by
    dsimp only [IsUp] at hj
    rw [height_succ w.1 j.val (by rw [w.length_eq]; exact j.isLt), ite_eq_right hj]
    omega
  have h₂ : height w.1 i ≤ height w.1 (j.val+1) := h.2
  have g : i < j.val := lt_of_le_of_ne hi (fun e => by rw [e] at h₂; exact h₁.not_ge h₂)
  have all (k : ℕ) (u : i < k) (v : k ≤ j.val) : height w.1 (j.val+1) < height w.1 k :=
    lt_of_not_ge (fun c => u.not_ge (le_max' _ _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, v⟩, c⟩)))
  have e : height w.1 i = height w.1 (j.val+1) := by
    have E := height_succ w.1 i (by rw [w.length_eq]; exact g.trans j.isLt)
    have := all (i+1) (by omega) g
    split at E <;> omega
  exact ⟨⟨i, g.trans j.isLt⟩, g, e, fun k u v => e.symm ▸ all k u v⟩

private def Paired (w : Words d) (i j : Fin (2*d)) := Chord w i j ∨ Chord w j i

private theorem paired_unique (w : Words d) (i j k) (g : Paired w i j) (h : Paired w i k) :
    j = k := by
  rcases g with g|g <;> rcases h with h|h
  · exact chord_right_unique g h
  · exact False.elim (not_isUp_right_of_chord h (isUp_left_of_chord g))
  · exact False.elim (not_isUp_right_of_chord g (isUp_left_of_chord h))
  exact chord_left_unique g h

private theorem exists_paired (w : Words d) (i) : ∃ j, Paired w i j := by
  by_cases h : IsUp w i
  · obtain ⟨j, hj⟩ := exists_chord_of_isUp h; exact ⟨j, Or.inl hj⟩
  obtain ⟨j, hj⟩ := exists_chord_of_not_isUp h; exact ⟨j, Or.inr hj⟩

private def ofDyckWord (w : Words d) : Pairing (2*d) where
  partner i := (exists_paired w i).choose
  partner_involutive i := paired_unique w _ _ _ ((exists_paired _ _).choose_spec) (Or.symm ((exists_paired _ _).choose_spec))
  partner_ne i e := by
    have h := (exists_paired w i).choose_spec
    rw [e] at h; rcases h with h|h <;> exact lt_irrefl _ h.1
  nested i j p q := by
    rcases (exists_paired w i).choose_spec with h|h
    · rcases (exists_paired w j).choose_spec with g|g
      · exact ⟨p.trans g.1, chord_nested h g p q⟩
      refine ⟨lt_of_not_ge ?_, g.1.trans q⟩
      intro c
      rcases c.lt_or_eq with r|r
      · exact q.not_gt (chord_nested g h r p)
      rw [r] at g
      exact q.ne (chord_right_unique g h)
    exact (lt_irrefl _ ((p.trans q).trans h.1)).elim

private theorem isUp_iff_lt_partner (w : Words d) (i) :
    IsUp w i ↔ i < (ofDyckWord w).partner i := by
  rcases (exists_paired w i).choose_spec with g|g
  · exact ⟨fun _ => g.1, fun _ => isUp_left_of_chord g⟩
  exact ⟨fun e => (not_isUp_right_of_chord g e).elim, fun e => (g.1.not_gt e).elim⟩

private theorem ofDyckWord_injective : Injective (ofDyckWord (d := d)) := by
  intro w w' e
  refine Subtype.ext (DyckWord.ext (List.ext_getElem (by rw [w.length_eq, w'.length_eq]) ?_))
  intro i h h'
  have hi : i < 2*d := by rwa [← w.length_eq]
  have q : w.1.toList[i] = U ↔ w'.1.toList[i] = U :=
    (isUp_iff_lt_partner w ⟨i, hi⟩).trans (by rw [e]; exact (isUp_iff_lt_partner ..).symm)
  cases u : w.1.toList[i] <;> cases v : w'.1.toList[i] <;> simp_all

lemma catalan_le_card_pairing (d : ℕ) : catalan d ≤ Fintype.card (Pairing (2*d)) := by
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan]
  exact Fintype.card_le_of_injective ofDyckWord ofDyckWord_injective

end

end OAI.Combinatorics.NoncrossingMatching
