module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Vec
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Preorder.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rectangles of increments

Unequal coordinates allowed. The subdivision recursion removes
one of two incomparable indices in the same coordinate at each
step, until an empty side or a top index in every coordinate. We
don't have to preserve lower closure during subdivision (terminal
tests need only lie *below* principals).

Principals are boxes too.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


abbrev Box (I : Finset ℕ) (α : Type*) := Vec I (Finset α)

namespace Box

variable {I : Finset ℕ} {α : Type*} {s t : Box I α} {i j : ℕ} {x : α}

def size (s : Box I α) := ∑ i ∈ I, (s i).card

lemma sub (h : s ≤ t) (i : ℕ) : s i ⊆ t i := Vec.val_le h i

lemma size_mono : Monotone (@size I α) :=
  fun _ _ h => Finset.sum_le_sum fun i _ => Finset.card_le_card (sub h i)

open scoped Classical

def cut (s : Box I α) (i : ℕ) (x : α) : Box I α := s.set i ((s i).erase x)

lemma cut_le (s : Box I α) (i : ℕ) (x : α) : s.cut i x ≤ s :=
  Vec.set_le (Finset.erase_subset ..)

lemma cut_self (hi : i ∈ I) {y : α} :
    y ∈ s.cut i x i ↔ y ≠ x ∧ y ∈ s i := by
  rw [cut, Vec.set_self _ hi, Finset.mem_erase]

lemma cut_ne (s : Box I α) (hne : j ≠ i) (x : α) :
    s.cut i x j = s j := Vec.set_ne _ hne _

lemma size_cut (hi : i ∈ I) (hx : x ∈ s i) :
    (s.cut i x).size + 1 = s.size := by
  rw [size,size,← Finset.sum_erase_add _ _ hi,
    ← Finset.sum_erase_add I (fun i => (s i).card) hi,add_assoc]
  exact congrArg₂ (·+·)
    (Finset.sum_congr rfl fun j hj => by rw [cut_ne _ (Finset.mem_erase.mp hj).1])
    (by rw [cut,Vec.set_self _ hi,Finset.card_erase_add_one hx])

variable [Inhabited α] {p q : Vec I α}

def Contains (s : Box I α) (p : Vec I α) := ∀ i ∈ I, p i ∈ s i

def corners (s : Box I α) := Vec.box I s

lemma mem_corners : p ∈ s.corners ↔ s.Contains p := Vec.mem_box

lemma Contains.mono (h : s.Contains p) (hle : s ≤ t) : t.Contains p :=
  fun i hi => sub hle i (h i hi)

variable [PartialOrder α]

def Under (s : Box I α) (p : Vec I α) :=
  ∀ i ∈ I, ∀ x ∈ s i, x ≤ p i

lemma Under.le (h : s.Under p) (hq : s.Contains q) : q ≤ p :=
  Vec.le_iff.mpr (fun i hi => h i hi _ (hq i hi))

/-- Subdivision principle. -/
lemma subdivide (t : Box I α) (P : Box I α → Prop)
    (empty : ∀ s ≤ t, ∀ i ∈ I, s i = ∅ → P s)
    (top : ∀ s ≤ t, ∀ p, s.Contains p → s.Under p → P s)
    (cut : ∀ s ≤ t, ∀ i ∈ I, ∀ x ∈ s i, ∀ y ∈ s i,
      ¬ x ≤ y → ¬ y ≤ x →
      P (s.cut i x) → P (s.cut i y) → P s) :
    P t := by
  suffices h : ∀ k (s : Box I α), s.size = k → s ≤ t → P s from h _ t rfl le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rintro s rfl hle
    by_cases he : ∃ i ∈ I, s i = ∅
    · obtain ⟨i,hi,e⟩ := he
      exact empty s hle i hi e
    push Not at he
    have g (i : I) := Finset.exists_maximal (he i i.2)
    let p : Vec I α := ⟨fun i => (g i).choose⟩
    have hp : s.Contains p := fun i hi => by
      rw [Vec.val_mem p hi]; exact (g ⟨i,hi⟩).choose_spec.1
    by_cases hu : s.Under p
    · exact top s hle p hp hu
    unfold Under at hu
    push Not at hu
    obtain ⟨i,hi,x,hx,hn⟩ := hu
    have hm : ¬ p i ≤ x := by
      rw [Vec.val_mem p hi] at hn ⊢
      exact fun h => hn ((g ⟨i,hi⟩).choose_spec.2 hx h)
    have step (x : α) (hx : x ∈ s i) : P (s.cut i x) :=
      ih _ (by have := size_cut hi hx; omega) _ rfl ((cut_le _ _ _).trans hle)
    exact cut s hle i hi x hx (p i) (hp i hi) hn hm (step x hx) (step _ (hp i hi))

def Closed (s : Box I α) :=
  ∀ i ∈ I, ∀ ⦃x y : α⦄, x ≤ y → y ∈ s i → x ∈ s i

lemma Closed.lower (hc : s.Closed) (hp : s.Contains p) (h : q ≤ p) :
    s.Contains q := fun i hi => hc i hi (Vec.val_le h i) (hp i hi)

variable [LocallyFiniteOrderBot α]

def rect (p : Vec I α) : Box I α := Vec.of I (fun i => Finset.Iic (p i))

lemma rect_apply (p : Vec I α) (hi : i ∈ I) : rect p i = Finset.Iic (p i) :=
  Vec.of_apply hi _

lemma mem_rect (hi : i ∈ I) : x ∈ rect p i ↔ x ≤ p i := by rw [rect_apply _ hi,Finset.mem_Iic]

lemma Under.le_rect (h : s.Under p) : s ≤ rect p :=
  Vec.le_iff.mpr fun i hi _ hx => (mem_rect hi).mpr (h i hi _ hx)

lemma rect_closed (p : Vec I α) : (rect p).Closed :=
  fun _ hi _ _ h hy => (mem_rect hi).mpr (h.trans ((mem_rect hi).mp hy))

lemma Closed.rect_le (hc : s.Closed) (hp : s.Contains p) : rect p ≤ s :=
  Vec.le_iff.mpr (fun i hi _ hx => hc i hi ((mem_rect hi).mp hx) (hp i hi))

lemma rect_contains : (rect p).Contains q ↔ q ≤ p :=
  ⟨fun h => Vec.le_iff.mpr fun i hi => (mem_rect hi).mp (h i hi),
   fun h i hi => (mem_rect hi).mpr (Vec.val_le h i)⟩

lemma rect_mono (h : p ≤ q) : rect p ≤ rect q :=
  (rect_closed q).rect_le (rect_contains.mpr h)

def pred (p : Vec I α) (i : ℕ) := (rect p).cut i (p i)

lemma pred_self (hi : i ∈ I) : x ∈ pred p i i ↔ x < p i := by
  rw [pred, cut_self hi, mem_rect hi, lt_iff_le_and_ne, and_comm]

lemma pred_ne (hne : j ≠ i) : pred p i j = rect p j := cut_ne _ hne _

lemma pred_le : pred p i ≤ rect p := cut_le _ _ _

lemma pred_closed (p : Vec I α) (i : ℕ) : (pred p i).Closed := by
  intro j hj x y h hy
  by_cases e : j = i
  · subst j
    exact (pred_self hj).mpr (h.trans_lt ((pred_self hj).mp hy))
  rw [pred_ne e] at hy ⊢
  exact rect_closed p j hj h hy

lemma pred_contains (hi : i ∈ I) :
    (pred p i).Contains q ↔ q ≤ p ∧ q i < p i := by
  constructor
  · exact fun h => ⟨rect_contains.mp (h.mono pred_le),(pred_self hi).mp (h i hi)⟩
  · rintro ⟨h,hl⟩ j hj
    by_cases e : j = i
    · subst j; exact (pred_self hi).mpr hl
    rw [pred_ne e]
    exact rect_contains.mpr h j hj

/-- If a closed subrectangle misses the top increment,
it's in a single immediate predecessor. -/
lemma pred_factor (h : s ≤ rect p) (hi : i ∈ I) (hm : p i ∉ s i) :
    s ≤ pred p i := by
  refine Vec.le_iff.mpr fun j _ => ?_
  by_cases e : j = i
  · subst j
    exact fun _ hx => (cut_self hi).mpr ⟨fun he => hm (he ▸ hx), sub h i hx⟩
  · rw [pred_ne e]
    exact sub h j

/-- A finite closed box encompassing any finite set of queries. -/
lemma exists_box {Q : Set (Vec I α)} (hf : Q.Finite) :
    ∃ s : Box I α, s.Closed ∧ ∀ p ∈ Q, s.Contains p := by
  refine ⟨Vec.of I (fun i => hf.toFinset.biUnion (fun p => (rect p) i)),?_,?_⟩
  · intro i hi x y h hy
    rw [Vec.of_apply hi,Finset.mem_biUnion] at hy ⊢
    obtain ⟨p,hp,hy⟩ := hy
    exact ⟨p,hp,rect_closed p i hi h hy⟩
  · intro p hp i hi
    rw [Vec.of_apply hi, Finset.mem_biUnion]
    exact ⟨p,hf.mem_toFinset.mpr hp,(mem_rect hi).mpr le_rfl⟩

end Box

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
