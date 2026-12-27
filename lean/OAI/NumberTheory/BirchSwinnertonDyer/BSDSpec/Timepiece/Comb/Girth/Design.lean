module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Defs

/-!
# Path design

Indices and widths for the path argument. Suffixes are paths
of any length ending at the root.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

namespace Girth

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

universe v u

variable {p : Nat.Primes} {k : ℕ}

/-! ## Indices -/

/-- Vertices. Path oriented with decreasing indices. -/
abbrev V (p : Nat.Primes) := Fin ((p : ℕ) + 1)

/-- Leaf of the k-th link. -/
def leaf (k : ℕ) (hk : k < (p : ℕ)) : V p :=
  ⟨k+1, Nat.succ_lt_succ hk⟩

@[simp] lemma val_leaf (hk : k < (p : ℕ)) : (leaf k hk).val = k+1 := rfl

lemma leaf_ne (hk : k < (p : ℕ)) : leaf k hk ≠ 0 := by
  simp [Fin.ext_iff]

/-- Link k goes from k+1 to k. -/
def link (k : ℕ) (hk : k < (p : ℕ)) : Edge (V p) :=
  ⟨leaf k hk, ⟨k, by omega⟩, by simp [Fin.ext_iff]⟩

/-- From first to last vertex on a suffix. -/
def long (k : ℕ) (hk : k < (p : ℕ)) : Edge (V p) :=
  ⟨leaf k hk, 0, leaf_ne hk⟩

lemma shorter (hk : k+1 < (p : ℕ)) : k < (p : ℕ) := by omega

lemma spans (hk : k+1 < (p : ℕ)) :
    Spans (link (k+1) hk) (long k (shorter hk)) (long (k+1) hk) :=
  ⟨rfl, rfl, rfl⟩

lemma long_zero (hp : 0 < (p : ℕ)) : long 0 hp = link 0 hp := rfl

lemma away (hk : k < (p : ℕ)) {i : V p} (hi : k+1 < i.val) :
    (link k hk).Away i := by
  simp only [link, Edge.Away, Ne, Fin.ext_iff, val_leaf]
  omega

lemma links_away {j} (hj : j < (p : ℕ)) (hk : k < (p : ℕ)) (h : j < k) :
    (link j hj).Away (leaf k hk) :=
  away hj (Nat.succ_lt_succ h)

/-- Index of the first link. -/
def highest (p : Nat.Primes) : ℕ := (p : ℕ) - 1

lemma highest_add (p) : highest p + 1 = (p : ℕ) :=
  Nat.sub_add_cancel p.prop.pos

lemma highest_lt (p) : highest p < (p : ℕ) := (highest_add p).le

def first (p : Nat.Primes) : V p := leaf _ (highest_lt p)

@[simp] lemma val_first (p) : (first p).val = (p : ℕ) := highest_add p

/-- Endpoint edge of the whole path. -/
def ends (p : Nat.Primes) : Edge (V p) := long _ (highest_lt p)

@[simp] lemma ends_i (p) : (ends p).i = first p := rfl
@[simp] lemma ends_j (p) : (ends p).j = 0 := rfl

/-- Internal vertices. -/
def inside (p : Nat.Primes) : Finset (V p) :=
  (Finset.univ.erase 0).erase (first p)

lemma mem_inside {i} : i ∈ inside p ↔ (ends p).Away i := by
  simp [inside, Edge.Away]

lemma mem_inside_val {i} : i ∈ inside p ↔ 0 < i.val ∧ i.val ≤ highest p := by
  have := highest_add p
  have := i.isLt
  simp only [mem_inside, Edge.Away, ends_i, ends_j, Ne, Fin.ext_iff, val_first, Fin.val_zero]
  omega

lemma leaf_inside (hk : k < (p : ℕ)) (h : k < highest p) : leaf k hk ∈ inside p :=
  mem_inside_val.mpr ⟨Nat.succ_pos _, h⟩

lemma first_ne (p) : first p ≠ 0 := leaf_ne _

lemma card_inside (p) : (inside p).card = highest p := by
  rw [inside, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨first_ne p, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [highest, V]

lemma total_eq (x : V p → ℝ) :
    total x = x (first p) + x 0 + ∑ i ∈ inside p, x i := by
  rw [total_apply, inside, add_comm (x (first p)) (x 0), add_assoc,
    Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨first_ne p, Finset.mem_univ _⟩),
    Finset.add_sum_erase _ _ (Finset.mem_univ _)]

/-! ## Widths -/

/-- Data for a path. -/
structure Plan (p : Nat.Primes) where
  h : ℝ
  pos : 0 < h
  n : ℕ
  large : (p : ℕ) ≤ n
  pow : ∃ j : ℕ, n = (p : ℕ)^j

namespace Plan

variable (P : Plan p)

/-- Endpoint width. -/
def r : ℝ := p * P.h
/-- Step of translation, δ. -/
def step : ℝ := P.h / P.n

/-- Degree on last link. -/
def m := P.n - (p : ℕ)

/-- Degree on link k. -/
def degree : ℕ → ℕ
| 0 => P.m
| _+1 => P.n

/-- Width on link k. -/
def width (k : ℕ) : ℝ := ((P.degree k + 1 : ℕ) : ℝ) * P.step

/-- Sum of widths on suffix of k+1 links. -/
def length (k : ℕ) : ℝ := (k*(P.n+1 : ℝ) + (P.m+1 : ℝ)) * P.step

/-- Sum of degrees on the whole path. -/
def d := highest p * P.n + P.m

/-- First vertex strip width in the injectivity test. -/
def reach : ℝ := ((P.d + 1 : ℕ) : ℝ) * P.step

lemma n_pos : 0 < (P.n : ℝ) := by exact_mod_cast lt_of_lt_of_le p.prop.pos P.large

lemma step_pos : 0 < P.step := div_pos P.pos P.n_pos

lemma n_mul_step : P.n * P.step = P.h := mul_div_cancel₀ _ P.n_pos.ne'

lemma m_add : P.m + (p : ℕ) = P.n := Nat.sub_add_cancel P.large

lemma m_lt : P.m < P.n := by
  have := p.prop.pos
  have := P.m_add
  omega

lemma d_add : P.d + (p : ℕ) = p * P.n := by
  rw [d, add_assoc, P.m_add, ← add_one_mul, highest_add]

lemma width_pos (k) : 0 < P.width k := mul_pos (by positivity) P.step_pos

lemma width_le (k) : P.width k ≤ P.h + P.step := by
  rw [width, ← P.n_mul_step, ← add_one_mul]
  push_cast
  have := P.step_pos
  gcongr
  cases k
  · exact P.m_lt.le
  · exact le_rfl

lemma guard_le : P.h + P.step ≤ P.r := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  have hn : (p : ℝ) ≤ P.n := by exact_mod_cast P.large
  calc
    _ ≤ P.h + P.n * P.step :=
      add_le_add le_rfl (le_mul_of_one_le_left P.step_pos.le (by linarith))
    _ = 2 * P.h := by rw [P.n_mul_step, two_mul]
    _ ≤ P.r := mul_le_mul_of_nonneg_right hp P.pos.le

lemma length_zero : P.length 0 = P.width 0 := by
  simp [length, width, degree]

lemma length_succ (k) : P.length (k+1) = P.width (k+1) + P.length k := by
  simp only [length, width, degree]
  push_cast
  ring

lemma length_pos (k) : 0 < P.length k := by
  have := P.step_pos
  unfold length
  positivity

lemma length_full : P.length (highest p) = P.r := by
  rw [length, r, ← P.n_mul_step, ← mul_assoc]
  congr 1
  have eq : highest p * (P.n+1) + (P.m+1) = p * P.n := by
    rw [← P.d_add, d, Nat.mul_add]
    have := highest_add p
    omega
  exact_mod_cast eq

lemma gap : P.r - P.reach = highest p * P.step := by
  rw [sub_eq_iff_eq_add, reach, ← add_mul, r, ← P.n_mul_step, ← mul_assoc]
  congr 1
  have eq : p * P.n = highest p + (P.d+1) := by
    rw [← P.d_add]
    have := highest_add p
    omega
  exact_mod_cast eq

lemma reach_le : P.reach ≤ P.r :=
  sub_nonneg.mp (P.gap.symm ▸ mul_nonneg (Nat.cast_nonneg _) P.step_pos.le)

/-! ## Zones -/

/-- Coefficient support along a suffix. -/
def base (a : V p → ℝ) : (k : ℕ) → (hk : k ≤ (p : ℕ)) → Zone (V p)
| 0, _ => ⊤
| k+1, hk => base a k (Nat.le_of_succ_le hk) ⊓
    slab (ax (leaf k hk)) (a (leaf k hk)) (a (leaf k hk) + P.step)

/-- Constraints at the internal vertices. -/
def core (a : V p → ℝ) : Zone (V p) :=
  P.base a (highest p) (highest_lt p).le

/-- Test constraints. -/
def constraints (a : V p → ℝ) : Zone (V p) :=
  P.core a ⊓ slab (ax (first p)) (a (first p)) (a (first p) + P.reach)

def input (a : V p → ℝ) (t u : ℝ) : Zone (V p) :=
  slab total t u ⊓ P.constraints a

lemma mem_base {x a} (hk : k ≤ (p : ℕ)) :
    x ∈ P.base a k hk ↔ ∀ i : V p, 0 < i.val → i.val ≤ k →
      x i ∈ Set.Ico (a i) (a i + P.step) := by
  induction k with
  | zero =>
    constructor
    · intros; omega
    · intro; simp [base]
  | succ k ih =>
    rw [base, Zone.mem_inf, ih, mem_slab, ax_apply]
    constructor
    · rintro ⟨h, h'⟩ i hi ik
      rcases lt_or_eq_of_le ik with lt|eq
      · exact h i hi (by omega)
      · rwa [show i = leaf k hk from Fin.ext eq]
    · exact fun h => ⟨fun i hi ik => h i hi (by omega), h _ (Nat.succ_pos _) le_rfl⟩

lemma mem_core {x a} :
    x ∈ P.core a ↔ ∀ i ∈ inside p, x i ∈ Set.Ico (a i) (a i + P.step) := by
  simp [core, mem_base, mem_inside_val]

lemma mem_constraints {x a} :
    x ∈ P.constraints a ↔ (∀ i ∈ inside p, x i ∈ Set.Ico (a i) (a i + P.step)) ∧
      x (first p) ∈ Set.Ico (a (first p)) (a (first p) + P.reach) := by
  simp [constraints, mem_core]

lemma input_bdd (a t u) : (P.input a t u).Bdd := by
  refine Zone.Bdd.mono (bdd_window (0 : V p)
    (fun i => if i = 0 then t else a i)
    (fun i => if i = 0 then u else a i + (if i = first p then P.reach else P.step))) ?_
  intro x hx
  change x ∈ P.input a t u at hx
  rw [input, Zone.mem_inf, mem_slab, mem_constraints] at hx
  refine mem_window.mpr ⟨by simpa using hx.1, ?_⟩
  intro i hi
  rw [_root_.ite_eq_right hi, _root_.ite_eq_right hi]
  split
  · subst i; exact hx.2.2
  · exact hx.2.1 i (by simp [inside, *])

def output (t u : ℝ) : Zone (V p) :=
  window 0 (fun i => if i = 0 then t else 0)
    (fun i => if i = 0 then u else P.width (i.val - 1))

lemma output_bdd (t u) : (P.output t u).Bdd := bdd_window _ _ _

lemma mem_output {x t u} :
    x ∈ P.output t u ↔ total x ∈ Set.Ico t u ∧
      ∀ i ≠ 0, x i ∈ Set.Ico 0 (P.width (i.val - 1)) := by
  simp +contextual [output]

end Plan
end Girth
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
