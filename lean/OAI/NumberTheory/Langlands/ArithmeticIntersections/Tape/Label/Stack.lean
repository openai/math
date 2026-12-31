module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Tile

/-!
# Stacks

A stack has N+1 ages (columns), one every s steps. The number s is
irrelevant for computing long-window contacts; allowing skips gives a
better depth threshold in the case of two columns.
-/

@[expose] public section
noncomputable section
-- Keep ambient compact group.
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open TimeGroup _root_.MeasureTheory Profile Set

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {p : Nat.Primes} {L : ℝ}

@[ext] structure Ages where
  col : ℕ → ℝ
  nn (i) : 0 ≤ col i

namespace Ages

variable (a : Ages)

def tail : Ages := ⟨fun i => a.col (i+1),fun _ => a.nn _⟩

def total (a : Ages) : ℕ → ℝ
  | 0 => a.col 0
  | N+1 => a.col 0 + a.tail.total N

lemma total_nn (N) : 0 ≤ a.total N := by
  induction N generalizing a with
  | zero => exact a.nn 0
  | succ N ih => exact add_nonneg (a.nn 0) (ih a.tail)

lemma le_total {i N} (le : i ≤ N) : a.col i ≤ a.total N := by
  induction N generalizing i a with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ N ih =>
    cases i with
    | zero => exact le_add_of_nonneg_right (a.tail.total_nn N)
    | succ i => exact (ih a.tail (i := i) (by omega)).trans (le_add_of_nonneg_left (a.nn 0))

def scale (z : ℝ) : Ages :=
  ⟨fun i => max 0 z * a.col i,fun i => mul_nonneg (le_max_left ..) (a.nn i)⟩

lemma total_scale (z : ℝ) (N) : (a.scale z).total N = max 0 z * a.total N := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih =>
    change _ + (a.tail.scale z).total N = _
    rw [ih,total,mul_add]
    rfl

def addFirst (x : ℝ) : Ages :=
  ⟨fun i => a.col i + if i=0 then max 0 x else 0,
    fun i => add_nonneg (a.nn _) (by split; exact le_max_left ..; exact le_rfl)⟩

lemma total_addFirst (x : ℝ) (N) :
    (a.addFirst x).total N = a.total N + max 0 x := by
  have e : (a.addFirst x).tail = a.tail := by ext; simp [addFirst,tail]
  cases N with
  | zero => simp [total,addFirst]
  | succ N =>
    rw [total,e,total]
    simp [addFirst]
    ring

def resize (N : ℕ) (x : ℝ) : Ages :=
  if 0 < a.total N then a.scale (x / a.total N)
  else a.addFirst x

lemma total_resize (N : ℕ) {x : ℝ} (x0 : 0 ≤ x) :
    (a.resize N x).total N = x := by
  rw [resize]
  split
  · rename_i h
    rw [total_scale,max_eq_right (div_nonneg x0 h.le),div_mul_cancel₀ _ h.ne']
  · rename_i h
    rw [total_addFirst,max_eq_right x0,(not_lt.mp h).antisymm (a.total_nn N),zero_add]

lemma resize_self (N : ℕ) : a.resize N (a.total N) = a := by
  rw [resize]
  split
  · rename_i h
    ext; simp [scale,h.ne']
  · rename_i h
    ext; simp [addFirst,(not_lt.mp h).antisymm (a.total_nn N)]

lemma resize_mono (N : ℕ) {x y : ℝ} (le : x ≤ y) (i) :
    (a.resize N x).col i ≤ (a.resize N y).col i := by
  unfold resize
  split
  · exact mul_le_mul_of_nonneg_right
      (max_le_max le_rfl (div_le_div_of_nonneg_right le (a.total_nn N))) (a.nn i)
  · simp only [addFirst]
    refine add_le_add le_rfl ?_
    split
    · exact max_le_max le_rfl le
    · exact le_rfl

end Ages

namespace Stride

/-- Stack profile on a cell. -/
def stack (s : Stride p) (u : G) (U : Cell G) (a : Ages) : ℕ → Profile G
  | 0 => U.layer (a.col 0)
  | N+1 => U.layer (a.col 0) ⊔ s.stack u (U.right (s.step u)) a.tail N

variable (s : Stride p) (u : G)

lemma stack_zero (U : Cell G) (a) : s.stack u U a 0 = U.layer (a.col 0) := rfl

lemma stack_succ (U : Cell G) (a) (N) :
    s.stack u U a (N+1) = U.layer (a.col 0) ⊔ s.stack u (U.right (s.step u)) a.tail N :=
  rfl

lemma stack_mono (U : Cell G) (N) {a b : Ages} (le : ∀ i, a.col i ≤ b.col i) :
    s.stack u U a N ≤ s.stack u U b N := by
  induction N generalizing U a b with
  | zero => exact Cell.layer_mono le_rfl (le 0)
  | succ N ih => exact sup_le_sup (Cell.layer_mono le_rfl (le 0)) (ih _ fun i => le (i+1))

lemma stack_halves {U V W : Cell G} (h : Halves U V W) (a) (N) :
    s.stack u U a N = s.stack u V a N ⊔ s.stack u W a N := by
  induction N generalizing a U V W with
  | zero => rw [h.1]; exact Cell.layer_sup ..
  | succ N ih =>
    rw [stack_succ,s.stack_succ u V,s.stack_succ u W,ih (h.shift _),h.1,Cell.layer_sup]
    ac_rfl

/-- Bill for head/tail overlaps, divided by the root's load. -/
def cost (s : Stride p) (a : Ages) : ℕ → ℝ
  | 0 => 0
  | N+1 => a.col 0 * a.tail.total N + s.ratio * s.cost a.tail N

/-- Span coefficient to prescribe a depth threshold:
    `H * span * total`. We choose exact minimal threshold only in
    the case N=0 (singleton) and tight threshold for N=1 (pair). -/
def span (s : Stride p) : ℕ → ℝ
  | 0 => 0
  | N+1 => 1 + s.ratio * s.span N

lemma span_nn (N) : 0 ≤ s.span N := by
  induction N with
  | zero => exact le_rfl
  | succ _ ih => exact add_nonneg zero_le_one (mul_nonneg s.ratio_pos.le ih)

end Stride

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
