module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axis lengths for toric families

Families as in `toric:jets` are indexed by shapes. A slice from shape `a`
to shape `b` specifies a monomial window along each axis and will give a
projection map of tapes. Slices compose and can be split at rational points.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open Filter

/-- Rational axis lengths indexed by ℕ and equal to one off a finite set. -/
structure Shape where
  len : ℕ → ℚ
  pos (i) : 0 < len i
  eventually_one : ∀ᶠ i in atTop, len i = 1

variable {a b c : Shape} {i : ℕ}

namespace Shape

instance : CoeFun Shape (fun _ => ℕ → ℚ) := ⟨len⟩

@[ext] lemma ext (h : ∀ i, a i = b i) : a = b := by
  cases a; cases b; congr; exact funext h

instance : One Shape := ⟨⟨fun _ => 1, fun _ => zero_lt_one, by simp⟩⟩

instance : Inhabited Shape := ⟨1⟩

@[simp] lemma one_apply (i) : (1 : Shape) i = 1 := rfl

lemma cast_pos (a : Shape) (i) : (0 : ℝ) < a i := by exact_mod_cast a.pos i

/-- Rank multiplier. -/
def mult (a : Shape) : ℝ := ∏ᶠ i, (a i : ℝ)

@[simp] lemma mult_one : (1 : Shape).mult = 1 := by simp [mult]

lemma eventually_mult (a : Shape) :
    ∀ᶠ n in atTop, a.mult = ∏ i ∈ Finset.range n, (a i : ℝ) := by
  obtain ⟨N, h⟩ := eventually_atTop.mp a.eventually_one
  refine eventually_atTop.mpr ⟨N, fun n hn => finprod_eq_prod_of_mulSupport_subset _ ?_⟩
  intro i hi
  apply Finset.mem_range.mpr
  exact lt_of_not_ge fun he => hi (by dsimp only; rw [h i (le_trans hn he), Rat.cast_one])

lemma mult_pos (a : Shape) : 0 < a.mult := by
  obtain ⟨n, h⟩ := a.eventually_mult.exists
  rw [h]
  exact Finset.prod_pos fun i _ => a.cast_pos i

lemma mult_ratio (h : ∀ j, j ≠ i → a j = b j) :
    a.mult / a i = b.mult / b i := by
  obtain ⟨n, ⟨ha, hb⟩, hn⟩ :=
    ((a.eventually_mult.and b.eventually_mult).and (eventually_gt_atTop i)).exists
  rw [ha, hb]
  have := Finset.mem_range.mpr hn
  rw [← Finset.prod_erase_mul _ _ this, mul_div_cancel_right₀ _ (a.cast_pos i).ne',
    ← Finset.prod_erase_mul _ _ this, mul_div_cancel_right₀ _ (b.cast_pos i).ne']
  exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)]

def update (a : Shape) (i : ℕ) (r : ℚ) (hr : 0 < r) : Shape where
  len j := if j = i then r else a j
  pos j := by split; exact hr; exact a.pos j
  eventually_one := (a.eventually_one.and (eventually_gt_atTop i)).mono
    fun _ ih => by rw [ite_eq_right ih.2.ne']; exact ih.1

lemma update_apply (a : Shape) (i r hr j) :
    a.update i r hr j = if j = i then r else a j := rfl

@[simp] lemma update_same (a : Shape) (i r hr) : a.update i r hr i = r := ite_eq_left rfl

@[simp] lemma update_noteq (a : Shape) {j i} (h : j ≠ i) (r hr) :
    a.update i r hr j = a j := ite_eq_right h

end Shape

/-- Offsets from either end for a monomial slice. -/
structure Slice (a b : Shape) where
  lo : ℕ → ℚ
  nonneg (i : ℕ) : 0 ≤ lo i
  le (i : ℕ) : lo i + b i ≤ a i

namespace Slice

@[ext] lemma ext {f g : Slice a b} (h : ∀ i, f.lo i = g.lo i) : f = g := by
  cases f; cases g; congr; exact funext h

def hi (f : Slice a b) (i : ℕ) : ℚ := a i - (f.lo i + b i)

lemma hi_nonneg (f : Slice a b) (i) : 0 ≤ f.hi i := sub_nonneg.mpr (f.le i)

lemma eq (f : Slice a b) (i) : f.lo i + b i + f.hi i = a i := add_sub_cancel _ _

lemma len_le (f : Slice a b) (i) : b i ≤ a i :=
  (le_add_of_nonneg_left (f.nonneg i)).trans (f.le i)

lemma lo_zero (f : Slice a b) (he : b i = a i) : f.lo i = 0 := by
  linarith [f.le i, f.nonneg i]

lemma hi_zero (f : Slice a b) (he : b i = a i) : f.hi i = 0 := by
  simp [hi, f.lo_zero he, he]

def id (a : Shape) : Slice a a := ⟨0, fun _ => le_rfl, by simp⟩

instance : Unique (Slice a a) where
  default := id a
  uniq _ := ext (fun _ => lo_zero _ rfl)

def trans (f : Slice a b) (g : Slice b c) : Slice a c where
  lo i := f.lo i + g.lo i
  nonneg i := add_nonneg (f.nonneg i) (g.nonneg i)
  le i := by linarith [f.le i, g.le i]

@[simp] lemma id_lo (i) : (id a).lo i = 0 := rfl
@[simp] lemma id_hi (i) : (id a).hi i = 0 := hi_zero _ rfl

@[simp] lemma trans_lo (f : Slice a b) (g : Slice b c) (i) :
    (f.trans g).lo i = f.lo i + g.lo i := rfl

@[simp] lemma trans_hi (f : Slice a b) (g : Slice b c) (i) :
    (f.trans g).hi i = f.hi i + g.hi i := by
  simp only [hi, trans_lo]; ring

@[simp] lemma id_trans (f : Slice a b) : (id a).trans f = f := by ext; simp
@[simp] lemma trans_id (f : Slice a b) : f.trans (id b) = f := by ext; simp

lemma assoc {d} (f : Slice a b) (g : Slice b c) (h : Slice c d) :
    (f.trans g).trans h = f.trans (g.trans h) := by ext; simp [add_assoc]

/-- A binary split of the full shape along one axis. -/
structure Split (i : ℕ) (f : Slice a b) (g : Slice a c) : Prop where
  left : f.lo i = 0
  right : g.hi i = 0
  sum : b i + c i = a i
  left_eq (j) : j ≠ i → b j = a j
  right_eq (j) : j ≠ i → c j = a j

variable {f : Slice a b} {g : Slice a c}

lemma Split.left_hi (h : Split i f g) : f.hi i = c i := by
  linarith [f.eq i, h.left, h.sum]

lemma Split.right_lo (h : Split i f g) : g.lo i = b i := by
  linarith [g.eq i, h.right, h.sum]

lemma Split.mult (h : Split i f g) : b.mult + c.mult = a.mult := by
  have he : (b i : ℝ) + c i = a i := by exact_mod_cast h.sum
  rw [(div_eq_iff (b.cast_pos i).ne').mp (Shape.mult_ratio h.left_eq),
    (div_eq_iff (c.cast_pos i).ne').mp (Shape.mult_ratio h.right_eq)]
  rw [← mul_add, he, div_mul_cancel₀ _ (a.cast_pos i).ne']

def start (h : ∀ i, b i ≤ a i) : Slice a b :=
  ⟨0, fun _ => le_rfl, by simpa using h⟩

def finish (h : ∀ i, b i ≤ a i) : Slice a b :=
  ⟨fun i => a i - b i, fun i => sub_nonneg.mpr (h i), by simp⟩

@[simp] lemma start_lo (h : ∀ i, b i ≤ a i) : (start h).lo i = 0 := rfl

@[simp] lemma finish_hi (h : ∀ i, b i ≤ a i) : (finish h).hi i = 0 := by
  simp [hi, finish]

lemma exists_split (a : Shape) (i) {d} (hd : 0 < d) (hle : d < a i) :
    ∃ b c, ∃ f : Slice a b, ∃ g : Slice a c, Split i f g ∧ b i = d := by
  let b := a.update i d hd
  let c := a.update i (a i - d) (by linarith)
  have hl (j) : b j ≤ a j := by
    by_cases h : j = i <;> simp [b, h, hle.le]
  have hr (j) : c j ≤ a j := by
    by_cases h : j = i <;> simp [c, h, hd.le]
  exact ⟨b, c, start hl, finish hr,
    ⟨rfl, by simp, by simp [b, c], fun _ h => by simp [b, h], fun _ h => by simp [c, h]⟩,
    by simp [b]⟩

end Slice
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
