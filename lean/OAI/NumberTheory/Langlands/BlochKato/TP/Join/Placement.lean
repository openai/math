module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Finite
public import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Spatial averaging placements

The marker span at stage `N` is `N²+2N` in each of the marker dimensions.
Place copies of any desired box at offsets from a finite grid in its interior,
with safety margin tending to infinity. Convention on intervals: (high, −low)
signed bounds, including reversed intervals.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Join
noncomputable section

open Filter

def span (N : ℕ) : ℝ := (N : ℝ)^2 + 2 * N

abbrev Placement (μ : Type) (N : ℕ) := μ → Fin (N^3)

def offset (N k : ℕ) : ℝ := N + k / (N : ℝ)

def total (μ : Type) (N : ℕ) : μ → ℝ × ℝ := fun _ => (span N, 0)

def Fits (N : ℕ) (i : ℝ × ℝ) : Prop :=
  (0 ≤ i.1 ∧ i.1 ≤ span N) ∧ (0 ≤ -i.2 ∧ -i.2 ≤ span N)

variable {μ : Type}

def shift (N : ℕ) (k : Placement μ N) : μ → ℝ × ℝ :=
  fun i => (offset N (k i), -offset N (k i))

def locate (N : ℕ) (k : Placement μ N) (I : μ → ℝ × ℝ) : μ → ℝ × ℝ :=
  I + shift N k

def Inside (N : ℕ) (I : μ → ℝ × ℝ) : Prop := ∀ i, Fits N (I i)


theorem span_nonneg (N : ℕ) : 0 ≤ span N := by
  unfold span
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem span_pos {N : ℕ} (h : 0 < N) : 0 < span N := by
  unfold span
  have : (0 : ℝ) < N := Nat.cast_pos.2 h
  linarith [sq_nonneg (N:ℝ)]

theorem le_offset (N k : ℕ) : (N : ℝ) ≤ offset N k :=
  le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem offset_margin {N k : ℕ} (h : k < N^3) :
    offset N k + N ≤ span N := by
  have hN : (0 : ℝ) < N := by
    rw [Nat.cast_pos]
    by_contra! hn
    have := Nat.eq_zero_of_le_zero hn
    simp [this] at h
  have : (k : ℝ) / N < (N:ℝ)^2 := by
    rw [div_lt_iff₀ hN, ← pow_succ]
    exact_mod_cast h
  unfold offset span
  linarith

theorem fits_total (N : ℕ) : Fits N (span N,0) := by
  simpa [Fits] using span_nonneg N

theorem inside_total (μ : Type) (N : ℕ) : Inside N (total μ N) := fun _ => fits_total N

theorem Inside.le_total {I : μ → ℝ × ℝ} {N} (h : Inside N I) : I ≤ total μ N :=
  fun i => ⟨(h i).1.2, neg_nonneg.mp (h i).2.1⟩


theorem Fits.inf {N : ℕ} {i j} (hi : Fits N i) (hj : Fits N j) : Fits N (i ⊓ j) := by
  rcases hi with ⟨⟨a,b⟩,c,d⟩
  rcases hj with ⟨⟨e,_⟩,_,f⟩
  constructor
  · exact ⟨le_inf a e, inf_le_left.trans b⟩
  · change 0 ≤ -(i.2 ⊓ j.2) ∧ -(i.2 ⊓ j.2) ≤ span N
    rw [neg_inf]
    exact ⟨c.trans le_sup_left, sup_le d f⟩

theorem Inside.inf {N : ℕ} {I J : μ → ℝ × ℝ} (h : Inside N I) (h' : Inside N J) :
    Inside N (I ⊓ J) :=
  fun i => (h i).inf (h' i)

theorem eventually_inside [Finite μ] (I : μ → ℝ × ℝ) :
    ∀ᶠ N in atTop, ∀ k, Inside N (locate N k I) := by
  have ge (x : ℝ) : ∀ᶠ N : ℕ in atTop, x ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)
  have ev : ∀ᶠ N in atTop, ∀ i k, Fits N (locate N k I i) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [ge (I i).1, ge (-(I i).1), ge (I i).2, ge (-(I i).2)] with N a b c d k
    have := offset_margin (k i).isLt
    have := le_offset N (k i)
    simp only [Fits, locate, shift, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    constructor <;> constructor <;> linarith
  exact ev.mono fun N h k i => h i k

@[simp]
theorem locate_sum (N : ℕ) (k : Placement μ N) (I : μ → ℝ × ℝ) (i : μ) :
    (locate N k I i).1 + (locate N k I i).2 = (I i).1 + (I i).2 := by
  simp only [locate, shift, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem locate_inf (N : ℕ) (k : Placement μ N) (I J : μ → ℝ × ℝ) :
    locate N k (I ⊓ J) = locate N k I ⊓ locate N k J := by
  funext i; exact Prod.ext (inf_add ..) (inf_add ..)


end
end OAI.NumberTheory.Langlands.BlochKato.TP.Join
