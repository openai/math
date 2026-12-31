module

public import OAI.NumberTheory.Langlands.Fr.Ribbon

/-!
# Testing heated vectors

Useful for reasoning about prisms of weighted columns against
an arbitrary target module. Rational shifts are exact, even moving
an irrational weight.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Digit

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime]

section Module

variable {V : Type*} [AddCommGroup V] [Module (AinfC p) V]
variable {N N' : Submodule (AinfC p) V}

local notation "A" => AinfC p

/-- The vector lands after delay `d`. -/
def Hears (N : Submodule A V) (d : ℝ) (v : V) : Prop :=
  ∀ q : ℚ, d ≤ q * logP p → boxBracket p q • v ∈ N

namespace Hears

variable {v w : V} {d e : ℝ}

lemma zero : Hears N d 0 := fun _ _ => by rw [smul_zero]; exact zero_mem _

lemma add (hv : Hears N d v) (hw : Hears N d w) : Hears N d (v+w) := by
  intro q h; rw [smul_add]; exact add_mem (hv q h) (hw q h)

lemma sub (hv : Hears N d v) (hw : Hears N d w) : Hears N d (v-w) := by
  intro q h; rw [smul_sub]; exact sub_mem (hv q h) (hw q h)

lemma smul (a : A) (hv : Hears N d v) : Hears N d (a • v) := by
  intro q h; rw [smul_comm]; exact N.smul_mem _ (hv q h)

lemma mono (hv : Hears N d v) (h : N ≤ N') : Hears N' d v := fun q hq => h (hv q hq)

lemma delay (hv : Hears N d v) (h : d ≤ e) : Hears N e v := fun q hq => hv q (h.trans hq)

lemma min (hd : Hears N d v) (he : Hears N e v) : Hears N (min d e) v := by
  rcases min_choice d e with h|h <;> rw [h] <;> assumption

lemma of_mem (hv : v ∈ N) : Hears N d v := fun _ _ => N.smul_mem _ hv

lemma mem (hv : Hears N 0 v) : v ∈ N := by simpa using hv 0 (by simp)

lemma move (he : Hears N d (v-w)) : Hears N d v ↔ Hears N d w := by
  exact ⟨fun h => by simpa using h.sub he, fun h => by simpa using he.add h⟩

lemma unit (u : Aˣ) : Hears N d (u.val • v) ↔ Hears N d v := by
  refine ⟨fun h => ?_, smul _⟩
  have := h.smul (u⁻¹).val
  rwa [← mul_smul, Units.inv_mul, one_smul] at this

private lemma br_nn {q : ℚ} (h : 0 ≤ q * logP p) : 0 ≤ q := by
  exact_mod_cast nonneg_of_mul_nonneg_left h (logP_pos p)

lemma bracket {q : ℚ} (hq : 0 ≤ q) (hd : 0 ≤ d) :
    Hears N d (boxBracket p q • v) ↔ Hears N (d + q*logP p) v := by
  constructor
  · intro h r hr
    have ht : d ≤ ((r-q : ℚ) : ℝ) * logP p := by
      rw [Rat.cast_sub, sub_mul]; exact le_sub_iff_add_le.mpr hr
    have := h _ ht
    rwa [← mul_smul, ← boxBracket_add p (br_nn (hd.trans ht)) hq, sub_add_cancel] at this
  · intro h r hr
    rw [← mul_smul, ← boxBracket_add p (br_nn (hd.trans hr)) hq]
    exact h _ (by rw [Rat.cast_add, add_mul]; gcongr)

def submodule (N : Submodule A V) (d : ℝ) : Submodule A V where
  carrier := {v | Hears N d v}
  zero_mem' := zero
  add_mem' := add
  smul_mem' a _ := smul a

lemma sum {I : Type*} {s : Finset I} {f : I → V}
    (h : ∀ i ∈ s, Hears N d (f i)) : Hears N d (∑ i ∈ s, f i) :=
  (submodule N d).sum_mem h

end Hears

end Module

open scoped Pointwise

variable {ι : Type}
  {N : Submodule (AinfC p) (ι → FrameC p)}
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "Mod" => Submodule A (ι → R)

lemma lag_le_hears {M : Mod} {d : ℝ} :
    lag d M ≤ N ↔ M ≤ Hears.submodule N d := by
  simp only [lag, iSup_le_iff]
  constructor
  · intro h v hv q hq
    exact h q hq (Submodule.smul_mem_pointwise_smul v _ _ hv)
  · intro h q hq _ hu
    obtain ⟨v,hv,rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hu
    have : Hears N d v := h hv
    exact this q hq

lemma lag_span_le_hears {v : ι → R} {d : ℝ} :
    lag d (Submodule.span A {v}) ≤ N ↔ Hears N d v := by
  rw [lag_le_hears, Submodule.span_singleton_le_iff_mem]
  rfl

variable [Fintype ι] [DecidableEq ι]

lemma Cell.paint_le_hears {c : Cell p ι} {w : ι → ℝ} :
    c.paint w ≤ N ↔ ∀ i ∈ c.pick, Hears N (w i) (c.frame.val.col i) := by
  simp only [paint, iSup_le_iff, lag_span_le_hears]

lemma Ribbon.melt_le_hears {α : Type} {r : Ribbon p ι α} {c : α → Cell p ι}
    {w : α → ι → ℝ} :
    r.melt c w ≤ N ↔ deck r.last ≤ N ∧
      ∀ a ∈ r.steps, ∀ i ∈ (c a).pick, Hears N (w a i) ((c a).frame.val.col i) := by
  simp only [melt, sup_le_iff, iSup_le_iff, Cell.paint_le_hears]


/-! Eliminate the pivot of a two-temperature cell.
The spare axes at weight zero absorb any untested components. -/

section Pin

variable {L : Submodule (AinfC p) (ι → FrameC p)}
variable {x y : ι → (ι → FrameC p)} {pick : Finset ι}
variable {i j : ι} {a b : ℝ} {q : ℚ} {u : AinfC p}

/-- Criterion for the depth-minimum bill.

`i` pivot, `j` axis under test. Draw in frame `x`, then add the
exact pivot line from test frame `y`. The answer is (bounded by)
a cell in `y` with just the axis heated.
-/
structure Bent (L : Mod) (pick : Finset ι) (x y : ι → (ι → R)) (i j : ι)
    (q : ℚ) (u : A) : Prop where
  q_nonneg : 0 ≤ q
  pivot : i ∈ pick
  axis : j ∈ pick
  ne : i ≠ j
  rest : ∀ k ∈ pick, k ≠ i → x k - y k ∈ L
  bend : y i - x i - u • boxBracket p q • y j ∈
    L ⊔ Submodule.span A {v | ∃ k ∈ pick, k ≠ j ∧ k ≠ i ∧ v = y k}

namespace Bent

omit [Fintype ι] [DecidableEq ι] in
lemma hear_rest (h : Bent L pick x y i j q u) (hL : L ≤ N)
    (k) (hk : k ∈ pick) (hne : k ≠ i) (d : ℝ) :
    Hears N d (x k) ↔ Hears N d (y k) :=
  Hears.move (Hears.of_mem (hL (h.rest k hk hne)))

omit [Fintype ι] [DecidableEq ι] in
lemma bend_mem (h : Bent L pick x y i j q u) (hL : L ≤ N)
    (he : ∀ k ∈ pick, k ≠ j → k ≠ i → y k ∈ N) :
    y i - x i - u • boxBracket p q • y j ∈ N :=
  (sup_le hL (Submodule.span_le.mpr (by
    rintro _ ⟨k,hk,hj,hi,rfl⟩; exact he k hk hj hi))) h.bend

omit [Fintype ι] in
theorem bound (h : Bent L pick x y i j q u) (hL : L ≤ N)
    (ha : 0 ≤ a)
    (hy : ∀ k ∈ pick, Hears N (if k = j then min (a+q*logP p) b else 0) (y k)) :
    (∀ k ∈ pick, Hears N (if k = i then a else if k = j then b else 0) (x k)) ∧
      y i ∈ N := by
  have hy' (k) (hk : k ∈ pick) (hne : k ≠ j) : y k ∈ N :=
    Hears.mem (by simpa [hne] using hy k hk)
  have hp := hy' i h.pivot h.ne
  have hu : Hears N a (u • boxBracket p q • y j) := by
    have := hy j h.axis
    rw [ite_eq_left rfl] at this
    exact ((Hears.bracket h.q_nonneg ha).mpr (this.delay (min_le_left ..))).smul u
  refine ⟨?_, hp⟩
  intro k hk
  split_ifs with he hj
  · subst k
    have := (Hears.of_mem (h.bend_mem hL (fun k hk hj _ => hy' k hk hj))).add hu
    rw [sub_add_cancel] at this
    exact this.move.mp (.of_mem hp)
  · rw [h.hear_rest hL k hk he]
    have := hy k hk
    rw [ite_eq_left hj] at this
    exact this.delay (min_le_right ..)
  · rw [h.hear_rest hL k hk he]
    exact .of_mem (hy' _ hk hj)

omit [Fintype ι] in
theorem exactBill (h : Bent L pick x y i j q u) (hL : L ≤ N)
    (ha : 0 ≤ a) (hu : IsUnit u)
    (hx : ∀ k ∈ pick, Hears N (if k = i then a else if k = j then b else 0) (x k))
    (hp : y i ∈ N) :
    ∀ k ∈ pick, Hears N (if k = j then min (a+q*logP p) b else 0) (y k) := by
  have hr (k) (hk : k ∈ pick) (hj : k ≠ j) (hi : k ≠ i) : y k ∈ N := by
    have := (h.hear_rest hL k hk hi _).mp (hx k hk)
    rw [ite_eq_right hi, ite_eq_right hj] at this
    exact this.mem
  intro k hk
  split_ifs with hj
  · subst k
    refine Hears.min ?_ ?_
    · rw [← Hears.bracket h.q_nonneg ha, ← Hears.unit hu.unit]
      have := hx i h.pivot
      rw [ite_eq_left rfl] at this
      exact (Hears.move (.of_mem (h.bend_mem hL hr))).mp ((Hears.of_mem hp).sub this)
    · rw [← h.hear_rest hL j hk (Ne.symm h.ne)]
      simpa [Ne.symm h.ne] using hx j hk
  · by_cases hi : k = i
    · rw [hi]; exact .of_mem hp
    · exact .of_mem (hr k hk hj hi)

end Bent

end Pin

end OAI.NumberTheory.Langlands.Fr
