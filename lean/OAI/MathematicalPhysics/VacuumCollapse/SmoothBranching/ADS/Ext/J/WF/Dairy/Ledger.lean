module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Grocery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.DairyGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Assigning interaction sectors

Arithmetic of short balanced products (ADS janchor "Angular rates of
balanced products"). Given the catalog and an exposure (a balanced
multiset, on one side and with few high occurrences), we assign the
addresses used in scalar fusion. To each relevant subterm:

* Nominal toric label and pitch,
* Number of costly leaves (degree),
* Signed net count by family (word).

Here families are representatives of the nearby-high-wave equivalence
classes present among high waves. We only need the assignment
for active subterms (those whose *reduced* word is local). An active
subterm with zero axial charge must itself be balanced: indeed a
nontrivial clear payload needs ≥5 high occurrences. In a collision of
two active subterms we get closure and pitch proximity (we shall combine
this with support control). The arithmetic also tells us what happens
at a slot of a primary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]

def leaves (b : Book) (m : Ink b.Wave) : ℕ :=
  m.countP (fun i => (b.weight i.2).high)

variable [Request] [Design] [Forecast]

/-- Bundle bookkeeping inputs for nominal labels. -/
structure Ledger where
  s : Stage
  valid : s.Valid
  b : Book
  book : b.Valid s
  wf : b.ReserveWF s
  laws : b.Laws s
  e : Ink b.Wave
  exposure : b.Exposure s e
  w : ℝ
  pos : 0 < w
  hi : w ≤ s.fy s.b'
  plane : s.toPlane.Valid w

namespace Ledger
variable (d : Ledger)

def lab (m : Ink d.b.Wave) : Label := d.s.frame.lab (d.b.charge m.word)
abbrev degree (m : Ink d.b.Wave) : ℕ := leaves d.b m
def Active (m : Ink d.b.Wave) : Prop := d.b.Local d.s m.word.ink

structure Bounds : Prop where
  room : d.s.shelves + 1 ≤ d.s.storeCap
  width : d.s.belt ≤ d.s.pitchR
  far : d.s.bandN < d.s.belt
  gap : d.s.bandN ≤ d.s.ny 10

lemma bounds : d.Bounds := by
  constructor <;> eprice [d.s.weight_pos]

/-! ## Few high leaves -/

def Present (i : d.b.Wave) : Prop := ∃ u, (u, i) ∈ d.e

variable {m n : Ink d.b.Wave} {i j : d.b.Wave}

lemma big (i) :
    (d.b.weight i).high ↔ d.b.weight i = .resHi ∨ d.b.team i = .tanner := by
  simp [Weight.high, Book.team]

lemma sides :
    ((∀ i, d.Present i → (d.b.weight i).high → d.b.weight i = .resHi) ∧ d.degree d.e ≤ 4) ∨
    d.degree d.e ≤ 2 := by
  rcases d.exposure.2.2 with ⟨ha, h⟩ | ⟨ha, h⟩
  · left
    have iff (a) (h' : a ∈ d.e) :
        (d.b.weight a.2).high ↔ d.b.weight a.2 = .resHi := by
      rw [d.big, or_iff_left]
      intro ht
      have he : (d.b.team a.2).side = -1 := ha a h'
      rw [ht] at he
      exact (by decide : Team.tanner.side ≠ -1) he
    refine ⟨fun i ⟨_, hi⟩ => (iff _ hi).mp, ?_⟩
    exact le_of_eq_of_le (Multiset.countP_congr rfl (fun _ hx => propext (iff _ hx))) h
  · right
    refine le_of_eq_of_le (Multiset.countP_congr rfl (fun a hx => propext ?_)) h
    rw [d.big, or_iff_right]
    intro ht
    have he : (d.b.weight a.2).side = 1 := ha a hx
    rw [ht] at he
    exact (by decide : Weight.resHi.side ≠ 1) he

lemma budget : d.degree d.e ≤ 4 :=
  d.sides.elim (·.2) (·.trans (by decide))

def costly (m : Ink d.b.Wave) : Ink d.b.Wave :=
  m.filter (fun i => (d.b.weight i.2).high)

lemma card_costly (m) : (d.costly m).card = d.degree m :=
  (Multiset.countP_eq_card_filter ..).symm

lemma present_both (hi : d.Present i) :
    (1, i) ∈ d.e ∧ (-1, i) ∈ d.e := by
  classical
  have ha := d.e.word_apply i
  rw [d.exposure.2.1, Finsupp.coe_zero, Pi.zero_apply] at ha
  simp only [← Multiset.count_pos]
  obtain ⟨u, hu⟩ := hi
  rw [← Multiset.count_pos] at hu
  rcases Int.units_eq_one_or u with rfl | rfl <;> omega

lemma solo (hd : d.degree d.e ≤ 2)
    (hi : d.Present i) (hj : d.Present j)
    (mi : (d.b.weight i).high) (mj : (d.b.weight j).high) : j = i := by
  classical
  have mi₁ : (1, i) ∈ d.costly d.e := Multiset.mem_filter.mpr ⟨(d.present_both hi).1, mi⟩
  have mi₂ : (-1, i) ∈ d.costly d.e := Multiset.mem_filter.mpr ⟨(d.present_both hi).2, mi⟩
  have mj : (1, j) ∈ d.costly d.e := Multiset.mem_filter.mpr ⟨(d.present_both hj).1, mj⟩
  rw [← d.card_costly] at hd
  obtain ⟨m, h⟩ := Multiset.exists_cons_of_mem mi₁
  rw [h] at mi₂ mj hd
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_cons.mp mi₂ |>.resolve_left
    (fun he => (by decide : (-1 : ℤˣ) ≠ 1) (congrArg Prod.fst he)))
  simp only [Multiset.card_cons] at hd
  obtain rfl : n = 0 := Multiset.card_eq_zero.mp (by omega)
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at mj
  exact mj.elim (congrArg Prod.snd ·) (congrArg Prod.snd ·)

lemma degree_zero : d.degree 0 = 0 := rfl

lemma degree_add (m n) : d.degree (m + n) = d.degree m + d.degree n :=
  Multiset.countP_add ..

lemma degree_mono (h : m ≤ n) : d.degree m ≤ d.degree n :=
  Multiset.countP_le_of_le _ h

lemma degrees (h : m ≤ d.e) :
    d.degree m ≤ 4 ∧
    d.degree m.word.ink ≤ 2 ∧
    d.degree m + d.degree m.word.ink ≤ 4 := by
  obtain ⟨n, he⟩ := exists_add_of_le h
  have hd := d.budget
  rw [he, d.degree_add] at hd
  have hm := d.degree_mono m.ink_word_le
  have hn : d.degree m.word.ink ≤ d.degree n := by
    have hb := d.exposure.2.1
    rw [he, Ink.word_add] at hb
    have hw : m.word = n.flip.word := by
      rw [Ink.word_flip]
      exact eq_neg_of_add_eq_zero_left hb
    rw [hw]
    exact (d.degree_mono n.flip.ink_word_le).trans_eq
      ((Multiset.countP_map ..).trans (d.card_costly n))
  omega

lemma card (h : m ≤ d.e) : m.card ≤ d.s.shelves :=
  (Multiset.card_le_card h).trans d.exposure.1

lemma cap (h : m ≤ d.e) : m.card ≤ d.s.storeCap :=
  (d.card h).trans ((Nat.le_succ _).trans d.bounds.room)

lemma clear (h : m ≤ d.e) (hc : d.b.Clear m) : m.word = 0 :=
  d.laws.no_clear' (d.cap h) hc ((d.degrees h).2.1.trans (by decide))

/-! ## Local interactions -/

lemma sector (h : m ≤ d.e) (g : d.b.Sector d.s m) : d.Active m := by
  obtain ⟨n, r, rfl, hn, hr⟩ := g
  have hw := d.clear ((le_add_self : r ≤ n + r).trans h) hr
  rw [Active, Ink.word_add, hw, add_zero]
  exact fun _ hi _ hj => hn _ (Multiset.mem_of_le n.ink_word_le hi) _
    (Multiset.mem_of_le n.ink_word_le hj)

def labHom : Freq →+ Label where
  toFun := d.s.frame.lab
  map_zero' := by simp [Frame.lab]
  map_add' := d.s.frame.lab_add

lemma lab_add (m n) : d.lab (m + n) = d.lab m + d.lab n := by
  unfold lab Book.charge
  rw [Ink.word_add, Word.add_dot, Frame.lab_add]

lemma balanced (h : m.word = 0) : d.Active m ∧ d.lab m = 0 := by
  rw [Active, lab, Book.charge, h, Word.ink_zero, Word.zero_dot]
  exact ⟨fun _ hi => (Multiset.notMem_zero _ hi).elim, map_zero d.labHom⟩

lemma axial (m) : (d.b.charge m.word).2 = 0 ↔ (d.lab m).q = 0 := by
  have hc := mul_ne_zero (pow_ne_zero 2 d.valid.frame.α_pos.ne') d.valid.frame.drift.cu_ne
  exact (mul_eq_zero_iff_left hc).symm

lemma ink_axial (m : Ink d.b.Wave) :
    (d.b.charge m.word.ink.word).2 = 0 ↔ (d.lab m).q = 0 := by
  rw [Word.word_ink, d.axial]

lemma zero_run (h : m ≤ d.e) (g : d.Active m) (z : (d.lab m).q = 0) :
    m.word = 0 := by
  have h' := m.ink_word_le.trans h
  exact (Word.word_ink _).symm.trans
    (d.clear h' (d.book.clear (d.cap h') g ((d.ink_axial m).mpr z)))

lemma q_nonzero (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0) :
    (d.lab m).q ≠ 0 :=
  fun he => z (d.balanced (d.zero_run h g he)).2

lemma near (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0) :
    ∀ a ∈ m.word.ink, Price 0 ((d.lab m).pitch - d.b.pitch d.s a.2) := by
  have hh := d.book.near (d.cap (m.ink_word_le.trans h)) g
    ((d.ink_axial m).not.mpr (d.q_nonzero h g z))
  rwa [Word.word_ink] at hh

lemma band (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0) :
    Book.qBand d.s (d.lab m).q := by
  have hh := (d.book.q_band (d.cap (m.ink_word_le.trans h)) g
    ((d.ink_axial m).not.mpr (d.q_nonzero h g z))).1
  rwa [Word.word_ink] at hh

lemma in_ink {a} (h : m ≤ d.e) (ha : a ∈ m.word.ink) : d.Present a.2 :=
  ⟨_, Multiset.mem_of_le (m.ink_word_le.trans h) ha⟩

lemma has_ink (z : d.lab m ≠ 0) : ∃ a, a ∈ m.word.ink :=
  Multiset.exists_mem_of_ne_zero (Word.ink_eq_zero.not.mpr (fun he => z (d.balanced he).2))

def Within (m : Ink d.b.Wave) (y : K) : Prop :=
  ∀ a ∈ m.word.ink, Price 0 (y - d.b.pitch d.s a.2)

lemma within_iff (h : m ≤ d.e) (y) :
    d.Within m y ↔ d.Active m ∧ Near (d.lab m) y := by
  constructor
  · intro hy
    have g : d.Active m := fun _ ha _ hb => (hy _ ha).sub_symm.sub_trans (hy _ hb)
    refine ⟨g, or_iff_not_imp_left.mpr (fun z => ?_)⟩
    obtain ⟨a, ha⟩ := d.has_ink z
    exact (d.near h g z a ha).sub_trans (hy _ ha).sub_symm
  · rintro ⟨g, hy⟩
    by_cases z : d.lab m = 0
    · rw [Within, d.zero_run h g (by rw [z]; rfl), Word.ink_zero]
      exact fun _ ha => (Multiset.notMem_zero _ ha).elim
    have hy : Price 0 ((d.lab m).pitch - y) := Or.resolve_left hy z
    exact fun _ ha => hy.sub_symm.sub_trans (d.near h g z _ ha)

lemma collision (h : m + n ≤ d.e) (gm : d.Active m) (gn : d.Active n)
    {y} (hm : Near (d.lab m) y) (hn : Near (d.lab n) y) :
    d.Active (m + n) ∧ Near (d.lab (m + n)) y := by
  apply (d.within_iff h _).mp
  rw [Within, Ink.word_add]
  intro a ha
  rcases Multiset.mem_add.mp (Multiset.mem_of_le (Word.ink_add_le _ _) ha) with ha | ha
  · exact (d.within_iff (le_self_add.trans h) y).mpr ⟨gm, hm⟩ a ha
  · exact (d.within_iff (le_add_self.trans h) y).mpr ⟨gn, hn⟩ a ha

lemma lab_letter (u : ℤˣ) (i) :
    d.lab {(u, i)} = (u : ℤ) • (d.b.lab d.s i) := by
  rw [lab, Ink.word_singleton, Book.charge, Word.single_dot]
  exact map_zsmul d.labHom _ _

lemma lab_red (m : Ink d.b.Wave) : d.lab m.word.ink = d.lab m := by
  rw [lab, Word.word_ink]
  rfl

/-- At a primary slot with the right frequency and location, the net
word must reduce to the primary letter (or its opposite). Otherwise
we could pair off that charge, giving a short payload. -/
lemma primary (h : m ≤ d.e) (g : d.Active m)
    (q : |(d.lab m).q| = (d.b.lab d.s i).q)
    (p : Price 0 ((d.lab m).pitch - d.b.pitch d.s i)) :
    ∃ u, m.word.ink = {(u, i)} := by
  have z : d.lab m ≠ 0 := Dairy.q_nonzero (abs_ne_zero.mp
    (q ▸ (d.book.q_pos i).ne'))
  obtain ⟨u, hu⟩ : ∃ u, (d.lab (m.word.ink + {(u, i)})).q = 0 := by
    simp only [d.lab_add, d.lab_red, d.lab_letter]
    rcases abs_choice (d.lab m).q with ha | ha
    · refine ⟨-1, ?_⟩
      rw [Units.val_neg, Units.val_one, neg_one_smul]
      exact add_neg_eq_zero.mpr (ha.symm.trans q)
    · refine ⟨1, ?_⟩
      rw [Units.val_one, one_smul]
      exact neg_eq_iff_add_eq_zero.mp (ha.symm.trans q)
  let t := m.word.ink + {(u, i)}
  have ht : t.card ≤ d.s.shelves + 1 := by
    rw [Multiset.card_add, Multiset.card_singleton]
    exact Nat.add_le_add_right (d.card (m.ink_word_le.trans h)) _
  have lc : d.b.Local d.s t := by
    have hr : ∀ a ∈ t, Price 0 ((d.lab m).pitch - d.b.pitch d.s a.2) := by
      intro a ha
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact d.near h g z a ha
      · obtain rfl := Multiset.mem_singleton.mp ha
        exact p
    exact fun _ ha _ hb => (hr _ ha).sub_symm.sub_trans (hr _ hb)
  have light : d.degree t.word.ink ≤ 4 := by
    refine (d.degree_mono t.ink_word_le).trans ?_
    rw [d.degree_add]
    have : d.degree {(u, i)} ≤ 1 := Multiset.countP_le_card _ _
    exact (Nat.add_le_add (d.degrees h).2.1 this).trans (by decide)
  have cap := ht.trans d.bounds.room
  have bal := d.laws.no_clear' cap (d.book.clear cap lc ((d.axial t).mpr hu)) light
  rw [Ink.word_add, Word.word_ink, Ink.word_singleton] at bal
  refine ⟨-u, ?_⟩
  rw [eq_neg_of_add_eq_zero_left bal, Word.ink_neg, Word.ink_single_unit, Ink.flip_singleton]

/-! ## Representatives and chambers -/

def HighWave (i : d.b.Wave) : Prop := d.Present i ∧ (d.b.weight i).high

abbrev close (i j : d.b.Wave) : Prop :=
  Trio.Close d.s.bandN (d.b.trio d.s i) (d.b.trio d.s j)

lemma close_refl (i) : d.close i i := by
  constructor
  · rw [sub_self]; exact Price.zero
  constructor <;> rw [sub_self] <;> exact Price.zero

lemma close_symm (h : d.close i j) : d.close j i :=
  ⟨h.1.sub_symm, h.2.1.sub_symm, h.2.2.sub_symm⟩

lemma close_trans {k} (h : d.close i j) (h' : d.close j k) : d.close i k :=
  ⟨h.1.sub_trans h'.1, h.2.1.sub_trans h'.2.1, h.2.2.sub_trans h'.2.2⟩

def select (i : d.b.Wave) : d.b.Wave :=
  haveI : Nonempty d.b.Wave := ⟨i⟩
  Classical.epsilon (fun j => d.HighWave j ∧ d.close i j)

lemma selected (hi : d.HighWave i) :
    d.HighWave (d.select i) ∧ d.close i (d.select i) :=
  Classical.epsilon_spec (p := fun j => d.HighWave j ∧ d.close i j)
    ⟨i, hi, d.close_refl i⟩

lemma select_eq (h : d.close i j) : d.select i = d.select j := by
  have hd : d.close i = d.close j :=
    funext fun _ => propext ⟨d.close_trans (d.close_symm h), d.close_trans h⟩
  unfold select
  rw [hd]

def family (i : d.b.Wave) : Trio := d.b.trio d.s (d.select i)

def cellar : Cellar where
  chamber y := ∃ i, d.Present i ∧ Price 0 (y - d.b.pitch d.s i)
  family t := ∃ i, d.HighWave i ∧ d.family i = t

lemma large (hi : (d.b.weight i).high) :
    Trio.Large d.s.bandN (d.b.trio d.s i) := by
  have voice := d.book.voice_valid i
  have hh := d.wf.high i ((d.big i).mp hi)
  exact ⟨(margins d.s).n, by simpa [Book.trio, hi] using d.book.q_price i, hh, d.book.q_pos i,
    lt_of_le_of_ne voice.nonneg (Ne.symm hh.ne_zero), voice.int⟩

lemma Tanner (hi : d.Present i) (hj : d.Present j)
    (ti : d.b.team i = .tanner) (tj : d.b.team j = .tanner) : j = i := by
  have mi := (d.big i).mpr (.inr ti)
  rcases d.sides with h | h
  · rw [Book.team, h.1 _ hi mi] at ti
    contradiction
  · exact d.solo h hi hj mi ((d.big j).mpr (.inr tj))

lemma gap (hi : d.Present i) (hj : d.Present j)
    (h : Price (-d.s.bandN) (d.b.pitch d.s i - d.b.pitch d.s j)) :
    Price 0 (d.b.pitch d.s i - d.b.pitch d.s j) := by
  have hp := h.mono (neg_le_neg d.bounds.gap)
  by_cases ti : d.b.team i ≠ .tanner
  · exact d.book.spacing _ _ ti hp
  by_cases tj : d.b.team j ≠ .tanner
  · exact (d.book.spacing _ _ tj hp.sub_symm).sub_symm
  rw [d.Tanner hi hj (not_not.mp ti) (not_not.mp tj), sub_self]
  exact Price.zero

lemma radius {y} (hy : d.cellar.chamber y) : ExactPrice (-d.s.belt) y := by
  obtain ⟨i, _, hy⟩ := hy
  have h := (d.laws.exact_pitch i).sub
    (hy.sub_symm.high (neg_neg_of_pos ((margins d.s).n.trans d.bounds.far)))
  rwa [sub_sub_cancel] at h

lemma env : Env d.s d.w d.cellar where
  valid := d.valid
  pos := d.pos
  upper := d.hi
  plane := d.plane
  reach hy := (d.radius hy).price.mono (neg_le_neg d.bounds.width)
  far hy := (d.radius hy).price_iff.not.mpr (neg_lt_neg d.bounds.far).not_ge
  gap := by
    rintro y z ⟨i, hi, hy⟩ ⟨j, hj, hz⟩ h
    have nn := neg_nonpos.mpr (margins d.s).n.le
    have hp := d.gap hi hj (((hy.sub_symm.mono nn).sub_trans h).sub_trans (hz.mono nn))
    exact (hy.sub_trans hp).sub_trans hz.sub_symm
  nearby := by
    rintro y z ⟨i, hi, hy⟩ h
    exact ⟨i, hi, h.sub_symm.sub_trans hy⟩
  large := by
    rintro _ ⟨i, hi, rfl⟩
    exact d.large (d.selected hi).1.2
  chamber := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, (d.selected hi).1.1, show Price 0 (_ - _) from by
      unfold family Book.trio
      simpa only [sub_self] using Price.zero⟩
  nest := by
    rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩ hn h
    obtain ⟨⟨ri, mi⟩, ci⟩ := d.selected hi
    obtain ⟨⟨rj, mj⟩, cj⟩ := d.selected hj
    have diff : d.select i ≠ d.select j := fun he => hn (congrArg (d.b.trio d.s) he)
    rcases d.sides with ha | ha
    · refine (d.wf.pair _ _ (ha.1 _ ri mi) (ha.1 _ rj mj) h).resolve_left ?_
      intro c
      exact diff (d.select_eq (d.close_trans (d.close_trans ci c) (d.close_symm cj)))
    · exact (diff (d.solo ha rj ri mj mi)).elim

lemma chamber (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0) :
    d.cellar.chamber (d.lab m).pitch := by
  obtain ⟨a, ha⟩ := d.has_ink z
  exact ⟨_, d.in_ink h ha, d.near h g z a ha⟩

/-! ## The signed mark -/

def letter (i : d.b.Wave) : Word Trio :=
  if (d.b.weight i).high then Word.one (d.family i) else 0

def mark (m : Ink d.b.Wave) : Word Trio := m.word.dot d.letter

lemma mark_red (m : Ink d.b.Wave) : d.mark m.word.ink = d.mark m := by
  rw [mark, Word.word_ink]
  rfl

lemma mark_add (m n) : d.mark (m + n) = d.mark m + d.mark n := by
  rw [mark, Ink.word_add, Word.add_dot]
  rfl

lemma mark_ink (m) : d.mark m = ((d.costly m).push d.family).word := by
  induction m using Multiset.induction with
  | empty => simp [mark, costly]
  | cons a m ih =>
    rw [mark, Ink.word_cons, Word.add_dot, Word.single_dot, ← mark, ih]
    unfold costly
    rw [Multiset.filter_cons, letter]
    split
    · rw [Multiset.singleton_add, Ink.push_cons, Ink.word_cons, Word.one, Finsupp.smul_single,
        zsmul_eq_mul, mul_one, Int.cast_id]
    · rw [smul_zero, zero_add, zero_add]

lemma mark_short (m) : (d.mark m).len ≤ d.degree m := by
  rw [d.mark_ink, ← d.card_costly]
  exact (Ink.len_word_le _).trans_eq (Ink.card_push ..)

omit [Zoom] [Request] [Design] [Forecast] in
lemma parity {A : Type} (m : Ink A) :
    m.word.len % 2 = m.card % 2 := by
  have aux (n : Ink A) : n.word.dot (fun _ => (1 : ℤ)) % 2 = (n.card : ℤ) % 2 := by
    induction n using Multiset.induction with
    | empty => simp
    | cons a n ih =>
      rw [Ink.word_cons, Word.add_dot, Word.single_dot, zsmul_eq_mul, mul_one, Multiset.card_cons]
      rcases Int.units_eq_one_or a.1 with h | h
      · rw [h, Units.val_one, Int.cast_one]
        omega
      · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        omega
  have hm := aux m
  have hn := aux m.word.ink
  rw [Word.word_ink] at hn
  unfold Word.len
  omega

lemma shape (h : m ≤ d.e) :
    ((d.mark m).len = 0 ∧ (d.degree m = 0 ∨ d.degree m = 2 ∨ d.degree m = 4)) ∨
    ((d.mark m).len = 1 ∧ (d.degree m = 1 ∨ d.degree m = 3)) ∨
    ((d.mark m).len = 2 ∧ d.degree m = 2) := by
  have hd := d.degrees h
  have hr := d.mark_short m.word.ink
  rw [d.mark_red] at hr
  have hp := parity ((d.costly m).push d.family)
  rw [← d.mark_ink, Ink.card_push, d.card_costly] at hp
  have := d.mark_short m
  omega

lemma stamp (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0)
    {a : Stamp} (ha : a ∈ (d.mark m).ink) :
    d.cellar.family a.2 ∧ Price 0 ((d.lab m).pitch - a.2.y) := by
  obtain ⟨u, t⟩ := a
  rw [← d.mark_red m, d.mark_ink] at ha
  obtain ⟨i, hi, rfl⟩ := (Ink.mem_push _).mp (Multiset.mem_of_le (Ink.ink_word_le _) ha)
  obtain ⟨hi, mi⟩ := Multiset.mem_filter.mp hi
  have bi : d.HighWave i := ⟨d.in_ink h hi, mi⟩
  exact ⟨⟨i, bi, rfl⟩, (d.near h g z _ hi).sub_trans
    ((d.selected bi).2.2.1.mono (margins d.s).n.le)⟩

lemma eval_lab (m : Ink d.b.Wave) (f : Label →+ K) :
    f (d.lab m) = m.word.dot (fun i => f (d.b.lab d.s i)) :=
  m.word.map_dot (f.comp d.labHom) d.b.freq

omit [Request] [Design] [Forecast] in
lemma compare_dot {A : Type} (w : Word A) (f g : A → K)
    (small : ∀ a ∈ w.ink, Price 0 (f a.2 - g a.2)) :
    Price 0 (w.dot f - w.dot g) := by
  rw [← Word.dot_sub, Word.dot_def]
  refine Price.sum (fun i hi => ?_)
  obtain ⟨u, hu⟩ := Word.mem_support_iff.mp hi
  rw [zsmul_eq_mul]
  exact pmul (Price.intCast _) (small _ hu)

/-- Compare additive functionals on the labels and on the signed
family count, by checking one letter at a time. -/
lemma total {f : Label →+ K} {r : Trio → K}
    (small : ∀ a ∈ m.word.ink, Price 0 (f (d.b.lab d.s a.2) - (d.letter a.2).dot r)) :
    Price 0 (f (d.lab m) - (d.mark m).dot r) := by
  rw [d.eval_lab, mark, m.word.dot_dot]
  exact compare_dot _ _ _ small

lemma cheap (hi : ¬(d.b.weight i).high) :
    Price 0 (d.b.lab d.s i).q ∧ Price 0 (d.b.voice i).level := by
  obtain ⟨nr, nt⟩ := not_or.mp ((d.big i).not.mp hi)
  exact ⟨by simpa only [ite_eq_right hi] using (d.book.q_price i).price, d.wf.small i nr nt⟩

lemma charge (h : m ≤ d.e) :
    Price 0 ((d.lab m).q - (d.mark m).dot Trio.q) := by
  apply d.total (f := ⟨⟨Label.q, rfl⟩, fun _ _ => rfl⟩)
  intro a ha
  rw [letter]
  split
  next hi =>
    rw [Word.one_dot]
    exact (d.selected ⟨d.in_ink h ha, hi⟩).2.1
  next hi =>
    rw [Word.zero_dot, sub_zero]
    exact (d.cheap hi).1

def force (y : K) (t : Trio) : K := (t.y - y) * t.q

def thrust (y : K) : Label →+ K where
  toFun l := l.b - y * l.q
  map_zero' := by change 0 - y * 0 = 0; rw [mul_zero, sub_self]
  map_add' k l := by
    change k.b + l.b - y * (k.q + l.q) = _
    rw [mul_add, add_sub_add_comm]

omit [Request] [Design] [Forecast] in
lemma thrust_eq {l : Label} (y) (h : l.q ≠ 0) :
    thrust y l = (l.pitch - y) * l.q := by
  rw [sub_mul, Label.pitch, div_mul_cancel₀ _ h]; rfl

lemma thrust_letter (hi : d.Present i)
    {y : K} (p : Price 0 (d.b.pitch d.s i - y)) :
    Price 0 (thrust y (d.b.lab d.s i) - (d.letter i).dot (force y)) := by
  rw [thrust_eq _ (d.book.q_pos i).ne', letter]
  split
  next h =>
    obtain ⟨hj, cq, cp, _⟩ := d.selected ⟨hi, h⟩
    rw [Word.one_dot, force,
      ← sub_add_sub_cancel _ (((d.b.lab d.s i).pitch - y) * (d.family i).q) _,
      ← mul_sub, ← sub_mul, sub_sub_sub_cancel_right]
    exact (pmul p cq).add
      ((cp.mul (d.large hj.2).charge.price).mono (add_neg_cancel _).ge)
  next h =>
    rw [Word.zero_dot, sub_zero]
    exact pmul p (d.cheap h).1

lemma torque (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0) :
    Price 0 ((d.mark m).dot (force (d.lab m).pitch)) := by
  have hh := (d.total (m := m) (f := thrust (d.lab m).pitch) (fun a ha =>
    d.thrust_letter (d.in_ink h ha) (d.near h g z a ha).sub_symm)).sub_symm
  rwa [thrust_eq _ (d.q_nonzero h g z), sub_self, zero_mul, sub_zero] at hh

/-! ## Assigning an address -/

structure Address (m : Ink d.b.Wave) (a : Plaque) : Prop where
  word : d.mark m = a.word
  degree : a.Degree (d.degree m)
  addr : Addr d.s d.cellar (d.lab m) a

lemma tiny (h : m ≤ d.e) (g : d.Active m) (w : d.mark m = 0) :
    Tiny d.cellar (d.lab m) := by
  by_cases z : d.lab m = 0
  · exact .inl z
  refine .inr ⟨?_, d.chamber h g z⟩
  rcases d.band h g z with hn | hn
  · have hh := d.charge h
    rw [w, Word.zero_dot, sub_zero] at hh
    exact ((neg_neg_of_pos (margins d.s).n).not_ge (hn.price_iff.mp hh)).elim
  · exact hn

lemma nonzero (h : m ≤ d.e) (g : d.Active m) (w : (d.mark m).len ≠ 0) :
    d.lab m ≠ 0 := by
  intro z
  have hz := d.zero_run h g (by rw [z]; rfl)
  exact w (by rw [mark, hz, Word.zero_dot, Word.len_zero])

lemma high_charge {q : K} (h : ExactPrice (-d.s.bandN) q)
    {l : K} (p : Price 0 (l - q)) : ExactPrice (-d.s.bandN) l := by
  have hh := h.sub (p.sub_symm.high (neg_neg_of_pos (margins d.s).n))
  rwa [sub_sub_cancel] at hh

section
variable {a r : Stamp}

omit [Request] [Design] [Forecast] in
lemma stamp_q : a.word.dot Trio.q = a.q := by
  rw [Stamp.word, Word.single_dot, zsmul_eq_mul]
  rfl

omit [Request] [Design] [Forecast] in
lemma stamp_force (y) : a.word.dot (force y) = (a.2.y - y) * a.q := by
  rw [Stamp.word, Word.single_dot, zsmul_eq_mul, force, mul_left_comm]
  rfl

lemma similar (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0)
    (f : d.cellar.family a.2) {k}
    (unit : ExactPrice 0 k)
    (close : Price 0 ((d.lab m).q - k * a.q))
    (pt : Price 0 ((a.2.y - (d.lab m).pitch) * (k * a.q))) :
    Like d.s d.cellar (d.lab m) a k := by
  have hq := unit.mul (Stamp.q_large (i := a) (d.env.large f))
  rw [zero_add] at hq
  refine ⟨f, d.chamber h g z, d.high_charge hq close, close, ?_⟩
  have p := pt.div hq.low
  rw [mul_div_cancel_right₀ _ hq.ne_zero, zero_sub, neg_neg] at p
  exact p.sub_symm

lemma single (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0)
    (ha : a ∈ (d.mark m).ink)
    (w : d.mark m = a.word) :
    Like d.s d.cellar (d.lab m) a 1 := by
  have close := d.charge h
  have pt := d.torque h g z
  rw [w, stamp_q] at close
  rw [w, stamp_force] at pt
  apply d.similar h g z (d.stamp h g z ha).1 ExactPrice.one <;> rwa [one_mul]

lemma twin (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0)
    (ha : d.cellar.family a.2)
    (w : d.mark m = a.word + a.word) :
    Like d.s d.cellar (d.lab m) a 2 := by
  have close := d.charge h
  have pt := d.torque h g z
  rw [w, Word.add_dot, stamp_q] at close
  rw [w, Word.add_dot, stamp_force] at pt
  apply d.similar h g z ha
  · simpa only [map_ofNat] using ExactPrice.real (show (2 : ℝ) ≠ 0 by norm_num)
  · rwa [two_mul]
  · rwa [two_mul, mul_add]

lemma sum_low
    (ha : d.cellar.family a.2) (hr : d.cellar.family r.2)
    (nest : a.2.Nest d.s.toPlane d.s.bandN r.2) :
    Low (-d.s.bandN) (a.q + r.q) := by
  have pa := d.env.large ha
  have pr := d.env.large hr
  have pp : Low (-d.s.bandN) (a.2.q + r.2.q) := by
    refine pa.charge.low.of_abs_le ?_
    rw [abs_of_pos pa.charge_pos, abs_of_pos (add_pos pa.charge_pos pr.charge_pos)]
    exact le_add_of_nonneg_right pr.charge_pos.le
  unfold Stamp.q
  rcases Int.units_eq_one_or a.1 with ma | ma <;>
    rcases Int.units_eq_one_or r.1 with mr | mr <;>
    simp only [ma, mr, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  · exact pp
  · rw [← sub_eq_add_neg]; exact nest.charge
  · rw [add_comm, ← sub_eq_add_neg, ← neg_sub]
    exact nest.charge.neg
  · rw [← neg_add]
    exact pp.neg

lemma mix (h : m ≤ d.e) (g : d.Active m) (z : d.lab m ≠ 0)
    (ha : a ∈ (d.mark m).ink) (hr : r ∈ (d.mark m).ink)
    (w : d.mark m = a.word + r.word)
    (nest : a.2.Nest d.s.toPlane d.s.bandN r.2) :
    Mix d.s d.cellar (d.lab m) a r := by
  have close := d.charge h
  have pt := d.torque h g z
  rw [w, Word.add_dot, stamp_q, stamp_q] at close
  rw [w, Word.add_dot, stamp_force, stamp_force] at pt
  obtain ⟨fa, pa⟩ := d.stamp h g z ha
  obtain ⟨fr, pr⟩ := d.stamp h g z hr
  refine ⟨fa, fr, d.chamber h g z, nest, pa, pr, d.high_charge ?_ close, close, pt⟩
  exact ⟨(Stamp.q_large (d.env.large fa)).price.add (Stamp.q_large (d.env.large fr)).price,
    d.sum_low fa fr nest⟩

lemma pair (h : m ≤ d.e) (g : d.Active m) (len : (d.mark m).len = 2)
    (deg : d.degree m = 2)
    (ha : a ∈ (d.mark m).ink) (hr : r ∈ (d.mark m).ink)
    (w : d.mark m = a.word + r.word) :
    ∃ t, d.Address m t := by
  have nw : (d.mark m).len ≠ 0 := by omega
  have z := d.nonzero h g nw
  obtain ⟨fa, pa⟩ := d.stamp h g z ha
  obtain ⟨fr, pr⟩ := d.stamp h g z hr
  by_cases e : a.2 = r.2
  · rcases Stamp.either e with rfl | rfl
    · exact ⟨.twin _, w, .inl deg, d.twin h g z fa w⟩
    · rw [w, Stamp.word_opp, add_neg_cancel, Word.len_zero] at nw
      exact (nw rfl).elim
  rcases d.env.nest fa fr e (pa.sub_symm.sub_trans pr) with hn | hn
  · exact ⟨.mix a r, w, .inl deg, d.mix h g z ha hr w hn⟩
  · rw [add_comm] at w
    exact ⟨.mix r a, w, .inl deg, d.mix h g z hr ha w hn⟩

end

lemma assignment (h : m ≤ d.e) (g : d.Active m) :
    ∃ t, d.Address m t := by
  rcases d.shape h with ⟨len, deg⟩ | ⟨len, deg⟩ | ⟨len, deg⟩
  · have w := Word.len_eq_zero.mp len
    have ht := d.tiny h g w
    rcases deg with hd | hd | hd
    · exact ⟨.base, w, .inl hd, ht⟩
    · exact ⟨.two, w, .inl hd, ht⟩
    · exact ⟨.base, w, .inr hd, ht⟩
  · obtain ⟨a, e⟩ := Multiset.card_eq_one.mp len
    have w : d.mark m = Stamp.word a := by
      rw [← Word.word_ink (d.mark m), e, Ink.word_singleton]
      rfl
    have z := d.nonzero h g (by omega)
    refine ⟨.one a, w, ?_, d.single h g z (by rw [e]; exact Multiset.mem_singleton_self _) w⟩
    exact deg.imp id (fun hd => by rw [hd]; rfl)
  · obtain ⟨a, r, e⟩ := Multiset.card_eq_two.mp len
    change _ = _ ::ₘ {_} at e
    apply d.pair (a := a) (r := r) h g len deg
    · rw [e]; exact Multiset.mem_cons_self ..
    · rw [e]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)
    · rw [← Word.word_ink (d.mark m), e, Ink.word_cons, Ink.word_singleton]
      rfl

def tag (m : Ink d.b.Wave) : Plaque :=
  haveI : Nonempty Plaque := ⟨.base⟩
  Classical.epsilon (d.Address m)

lemma tag_ok (h : m ≤ d.e) (g : d.Active m) :
    d.Address m (d.tag m) :=
  Classical.epsilon_spec (d.assignment h g)

lemma odd_case (h : m ≤ d.e) (t : Plaque) (ht : d.Address m t) :
    t.grade = 1 ↔ (d.mark m).len = 1 := by
  have := t.grade_le
  have := ht.degree
  unfold Plaque.Degree at this
  have := d.shape h
  omega

lemma empty_case (h : m ≤ d.e) (t : Plaque) (ht : d.Address m t)
    (w : d.mark m = 0) :
    t = .base ∨ t = .two := by
  have odd := d.odd_case h t ht
  rw [w, Word.len_zero] at odd
  have gg : t.grade = 0 ∨ t.grade = 2 := by
    have := t.grade_le
    omega
  exact gg.imp Plaque.base_of_zero (fun g =>
    ht.addr.two_of_balance g (ht.word.symm.trans w))

lemma atom_case (h : m ≤ d.e) (t : Plaque) (ht : d.Address m t)
    {a : Stamp} (w : d.mark m = a.word) :
    t = .one a := by
  have len : (d.mark m).len = 1 := by
    rw [w, Stamp.word, Word.len, Word.ink_single_unit]
    rfl
  obtain ⟨r, rfl⟩ := Plaque.one_of_one ((d.odd_case h t ht).mpr len)
  exact congrArg Plaque.one (Stamp.word_inj (ht.word.symm.trans w))

lemma primary_level (h : m ≤ d.e) (g : d.Active m)
    (q : |(d.lab m).q| = (d.b.lab d.s i).q)
    (p : Price 0 ((d.lab m).pitch - d.b.pitch d.s i))
    (t : Plaque) (ht : d.Address m t) :
    ¬t.IsMix ∧ Price 0 ((d.b.voice i).level - t.center) := by
  obtain ⟨u, e⟩ := d.primary h g q p
  have hi : d.Present i :=
    d.in_ink (a := (u, i)) h (by rw [e]; exact Multiset.mem_singleton_self _)
  have w := d.mark_red m
  rw [e, mark, Ink.word_singleton, Word.single_dot, letter] at w
  symm at w
  split at w
  next mi =>
    rw [Word.one, Finsupp.smul_single, zsmul_eq_mul, mul_one, Int.cast_id] at w
    rw [d.atom_case h t ht (a := (u, d.family i)) w]
    exact ⟨not_false, (d.selected ⟨hi, mi⟩).2.2.2⟩
  next mi =>
    rw [smul_zero] at w
    have cheap : Price 0 ((d.b.voice i).level - 0) := (d.cheap mi).2.sub Price.zero
    rcases d.empty_case h t ht w with rfl | rfl <;> exact ⟨not_false, cheap⟩

end Ledger

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy
