module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Weave

/-!
# Cube margins

Reasoning about one table at a time: entries of a cube (indexed
by a vector of signs). Each entry is itself an operation on
numbered slots with additional argument (`Loom`).
We record how a single anchor entry plus consistent
one-step margins control all entries, cleanliness, and vanishing.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Function (update)
open Air Mesh

variable {P Q : Type}

def drop (i : ℕ) (a : Loom) : Loom :=
  fun D k w x z => a D k w x (x i*z)

variable {s : Finset ℕ}

namespace Solid

lemma zero : Solid s 0 := fun _ _ => Clean.zero

variable {a b : Loom}

lemma add (ha : Solid s a) (hb : Solid s b) : Solid s (a+b) :=
  fun _ _ => (ha _ _).add (hb _ _)

lemma sub (ha : Solid s a) (hb : Solid s b) : Solid s (a-b) :=
  fun _ _ => (ha _ _).sub (hb _ _)

lemma drop {i} (hi : i ∈ s) (h : Solid (s.erase i) a) :
    Solid s (drop i a) := by
  intro D k
  constructor
  intro _ _ _ _ C x f z _ hx hz
  rw [← Finset.sum_erase_add _ _ hi,add_assoc]
  exact (h D k).preserve C (x := x) (fun j hj => hx j (Finset.mem_of_mem_erase hj))
    (C.mul (hx i hi) hz)

end Solid

abbrev Signs := ℕ → Bool

abbrev Cube := Signs → Loom

def toggle (ε : Signs) (i : ℕ) : Signs := update ε i (!ε i)

@[simp] lemma toggle_self (ε i) : toggle ε i i = !ε i := Function.update_self ..

lemma toggle_ne (ε) {i j} (h : j ≠ i) : toggle ε i j = ε j := Function.update_of_ne h ..

def distance (s : Finset ℕ) (p ε : Signs) := (s.filter (fun i => ε i ≠ p i)).card

lemma toggle_eq {ε} {i} {b} (h : ε i ≠ b) : toggle ε i i = b := by
  rw [toggle_self]
  cases b <;> simpa using h

lemma nearer {p ε : Signs} {i} (hi : i ∈ s) (h : ε i ≠ p i) :
    distance s p (toggle ε i) < distance s p ε := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨hj,n⟩ := Finset.mem_filter.mp hj
    by_cases e : j=i
    · subst j; exact (n (toggle_eq h)).elim
    rw [toggle_ne _ e] at n
    exact Finset.mem_filter.mpr ⟨hj,n⟩
  · intro l
    exact (Finset.mem_filter.mp (l (Finset.mem_filter.mpr ⟨hi,h⟩))).2 (toggle_eq h)

lemma walk (s : Finset ℕ) (p : Signs) {G : Signs → Prop}
    (here : ∀ ε, (∀ i ∈ s, ε i = p i) → G ε)
    (step : ∀ ε i, i ∈ s → ε i ≠ p i → G (toggle ε i) → G ε) (ε) :
    G ε := by
  induction h : distance s p ε using Nat.strong_induction_on generalizing ε with
  | h n ih =>
    by_cases g : ∀ i ∈ s, ε i = p i
    · exact here _ g
    push Not at g
    obtain ⟨i,hi,e⟩ := g
    exact step ε i hi e (ih _ ((nearer hi e).trans_eq h) _ rfl)

/-- Exact cube margin condition. -/
structure Edge (s : Finset ℕ) (a : Cube) (b : ℕ → Cube) : Prop where
  congr {ε η} : (∀ i ∈ s, ε i = η i) → a ε = a η
  total {i} : i ∈ s → ∀ ε, a ε + a (toggle ε i) = drop i (b i ε)


namespace Edge

variable {a a' : Cube} {b b' : ℕ → Cube} (h : Edge s a b)

include h

lemma change (e : ∀ i ∈ s, b i = b' i) : Edge s a b' where
  congr := h.congr
  total hi ε := by rw [h.total hi,e _ hi]

lemma from_toggle {i} (hi : i ∈ s) (ε) : a ε = drop i (b i ε) - a (toggle ε i) :=
  eq_sub_of_add_eq (h.total hi ε)

lemma unique (h' : Edge s a' b) {p} (hp : a p = a' p) : a = a' := by
  funext ε
  induction ε using walk s p with
  | here ε e => rw [h.congr e,h'.congr e,hp]
  | step ε i hi _ ih => rw [h.from_toggle hi,h'.from_toggle hi ε,ih]

lemma solid {p} (hp : Solid s (a p)) (hb : ∀ i ∈ s, ∀ η, Solid (s.erase i) (b i η))
    (ε) : Solid s (a ε) := by
  induction ε using walk s p with
  | here ε e => rw [h.congr e]; exact hp
  | step ε i hi _ ih => rw [h.from_toggle hi]; exact ((hb _ hi _).drop hi).sub ih

variable {D : Tube} {k : ℕ} {w : Shard} {x : ℕ → Air D} {z : Air D}

lemma total_val {i} (hi : i ∈ s) (ε D k w x z) :
    a ε D k w x z + a (toggle ε i) D k w x z = b i ε D k w x (x i*z) :=
  congrArg (fun u : Loom => u D k w x z) (h.total hi ε)

lemma right {i ε} (hi : i ∈ s) (wrong : a (toggle ε i) D k w x z = 0) :
    a ε D k w x z = b i ε D k w x (x i*z) := by
  rw [← h.total_val hi,wrong,add_zero]

/-- Vanishing propagates on a face if all its edge totals vanish. -/
lemma face (g : ℕ → Bool → Prop) {p : Signs} (hp : ∀ i ∈ s, g i (p i))
    (anchor : a p D k w x z = 0)
    (marg : ∀ ε : Signs, (∀ i ∈ s, g i (ε i)) →
      ∀ j ∈ s, ε j ≠ p j → b j ε D k w x (x j*z) = 0)
    {ε : Signs} (he : ∀ i ∈ s, g i (ε i)) : a ε D k w x z = 0 := by
  induction ε using walk s p with
  | here ε e => rw [h.congr e]; exact anchor
  | step ε i hi d ih =>
    refine (h.right hi (ih ?_)).trans (marg ε he i hi d)
    intro j hj
    by_cases e : j=i
    · subst j; rw [toggle_eq d]; exact hp _ hj
    rw [toggle_ne _ e]; exact he _ hj

lemma half {i} (hi : i ∈ s) {p : Signs} {wrong : Bool} (hp : p i = wrong)
    (anchor : a p D k w x z = 0)
    (marg : ∀ j ∈ s, i ≠ j → ∀ ε : Signs, ε i = wrong → b j ε D k w x (x j*z) = 0)
    {ε : Signs} (he : ε i = wrong) : a ε D k w x z = 0 := by

  refine h.face (fun j v => j = i → v = wrong) (by rintro _ _ rfl; exact hp)
    anchor ?_ (by rintro _ _ rfl; exact he)
  intro η g j hj d
  have gi := g i hi rfl
  exact marg j hj (by rintro rfl; exact d (gi.trans hp.symm)) _ gi

lemma half_iff {i} (hi : i ∈ s) (p : Signs) (wrong : Bool)
    (marg : ∀ j ∈ s, i ≠ j → ∀ ε : Signs, ε i = wrong → b j ε D k w x (x j*z) = 0) :
    (∀ ε : Signs, ε i = wrong → a ε D k w x z = 0) ↔
    a p D k w x z = if p i = wrong then 0 else b i p D k w x (x i*z) := by
  split
  · next e => exact ⟨fun g => g _ e, fun anchor _ => h.half hi e anchor marg⟩
  · next e =>
      refine ⟨fun g => h.right hi (g _ (toggle_eq e)), fun anchor _ =>
        h.half hi (toggle_eq e) ?_ marg⟩
      simpa [anchor] using h.total_val hi p D k w x z

lemma add (h' : Edge s a' b') : Edge s (a+a') (b+b') where
  congr e := congrArg₂ (· + ·) (h.congr e) (h'.congr e)
  total hi ε := by rw [Pi.add_apply,Pi.add_apply,add_add_add_comm,h.total hi,h'.total hi]; rfl

lemma sub (h' : Edge s a' b') : Edge s (a-a') (b-b') where
  congr e := congrArg₂ (· - ·) (h.congr e) (h'.congr e)
  total hi ε := by
    rw [Pi.sub_apply,Pi.sub_apply,sub_add_sub_comm,h.total hi,h'.total hi]; rfl

end Edge

def pair (p : ℕ → P) (q : ℕ → Q) := fun i => (p i, q i)

abbrev Table (P : Type) := Tile (P × Bool)

namespace Tile

variable (F : Table P)

/-- Numbered slots s with parameters p give a cube of operations. -/
def rows (s : Finset ℕ) (p : ℕ → P) : Cube :=
  fun ε => F.see s (pair p ε)

lemma rows_congr {p p' : ℕ → P} (e : ∀ i ∈ s, p i = p' i) :
    rows F s p = rows F s p' := by
  funext ε
  exact F.see_congr (fun i hi => Prod.ext (e i hi) rfl)

variable (s) in
/-- The table is coherent at this shape. -/
abbrev Even (p : ℕ → P) : Prop :=
  Edge s (rows F s p) (fun i => rows F (s.erase i) p)

end Tile

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
