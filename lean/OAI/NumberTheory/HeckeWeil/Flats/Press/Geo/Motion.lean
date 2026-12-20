module

public import OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Bill

/-! # Allocate motion classes in shrinking, then prove savings -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Geo

open scoped Classical
open Finset Filter
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

variable {I D : Type} [Fintype D]

def moved (d : Option D) : ℝ := d.elim 0 fun _ => 1

/--
At most a quarter marked for motion; at least an eighth times
each direction's share marked with that direction (if total forecast positive).
-/
structure FairMotion (s : Finset I) (μ : D → ℝ) (m : I → Option D) : Prop where
  few : (∑ i ∈ s, moved (m i)) ≤ s.card / 4
  enough (w : Option D → ℝ) (wn : ∀ a, 0 ≤ w a) (wnone : w none = 0) :
    (s.card : ℝ) / 8 * (∑ d, μ d * w (some d)) ≤
      (∑ d, μ d) * ∑ i ∈ s, w (m i)

lemma realization (s : Finset I) (n : D → ℕ) (h : (∑ d, n d) ≤ s.card) :
    ∃ m : I → Option D, ∀ w : Option D → ℝ, w none = 0 →
      (∑ i ∈ s, w (m i)) = ∑ d, n d * w (some d) := by
  let e : s ≃ (Σ d, Fin (n d)) ⊕ Fin (s.card - ∑ d, n d) :=
    Fintype.equivOfCardEq (by simp; omega)
  let read : (Σ d, Fin (n d)) ⊕ Fin (s.card - ∑ d, n d) → Option D :=
    Sum.elim (fun d => some (Sigma.fst d)) (fun _ => none)
  refine ⟨fun i => if h : i ∈ s then read (e ⟨i, h⟩) else none, ?_⟩
  intro w hw
  rw [← sum_attach]
  simpa [read, hw, Fintype.sum_sigma] using Equiv.sum_comp e (w ∘ read)

lemma exists_motion (s : Finset I) (μ : D → ℝ)
    (size : 8 * Fintype.card D ≤ s.card) (μn : ∀ d, 0 ≤ μ d) :
    ∃ m, FairMotion s μ m := by
  rcases (sum_nonneg (s := univ) (fun d _ => μn d)).eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg (fun d _ => μn d)).mp h.symm
    simp only [mem_univ, true_implies] at hz
    refine ⟨fun _ => none, ?_, ?_⟩
    · simp [moved]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · simp [hz]
  let n (d) := ⌈s.card / 8 * μ d / (∑ d, μ d)⌉₊
  have few : (∑ d, (n d : ℝ)) ≤ s.card / 4 := by
    calc
      _ ≤ ∑ d, (s.card / 8 * μ d / (∑ d, μ d) + 1) :=
        sum_le_sum fun d _ => (Nat.ceil_lt_add_one (by have := μn d; positivity)).le
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, mul_div_cancel_right₀ _ h.ne',
          sum_const, card_univ, nsmul_eq_mul]
        have : (8 : ℝ) * Fintype.card D ≤ s.card := by exact_mod_cast size
        linarith
  obtain ⟨m, eq⟩ := realization s n (by
    exact_mod_cast few.trans (div_le_self (by positivity) (by norm_num)))
  refine ⟨m, ?_, ?_⟩
  · rw [eq _ rfl]
    simpa [moved] using few
  · intro w wn w0
    rw [eq w w0, mul_sum, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (wn _)
    rw [← div_le_iff₀' h]
    exact Nat.le_ceil _

/-- Choose motion labels from local forecasts. -/
def paint (s : Finset I) (μ : D → ℝ) : I → Option D :=
  Classical.epsilon (FairMotion s μ)

lemma painted {s : Finset I} {μ : D → ℝ}
    (size : 8 * Fintype.card D ≤ s.card) (μn : ∀ d, 0 ≤ μ d) :
    FairMotion s μ (paint s μ) :=
  Classical.epsilon_spec (exists_motion s μ size μn)

/--
Cost per outgoing direction and motion labels of both ends. `w x`
is a universal discount when source has label `x`. And if labeling by
`d` doesn't get much discount, stationary-to-stationary along `d` does.
-/
structure Cost (D : Type) where
  c : D → Option D → Option D → ℝ
  w : Option D → ℝ
  interval d x y : c d x y ∈ Set.Icc 0 1
  wn x : 0 ≤ w x
  wnone : w none = 0
  bonus d x y : c d x y + w x ≤ 1
  stationary d : c d none none ≤ 1 - 8 * (1 - rate) + w (some d)

variable (C : Cost D)

omit [Fintype D] in
/-- Per direction, savings from `w` and from stationary-to-stationary. -/
lemma Cost.segment (s : Finset I) (d : D) (x y : I → Option D)
    (fx : (∑ i ∈ s, moved (x i)) ≤ s.card / 4)
    (fy : (∑ i ∈ s, moved (y i)) ≤ s.card / 4) :
    (∑ i ∈ s, (C.c d (x i) (y i) - rate)) ≤
      s.card / 8 * C.w (some d) - (∑ i ∈ s, C.w (x i)) := by
  let r := 1 - C.c d none none
  have rn : 0 ≤ r := sub_nonneg.mpr (C.interval d none none).2
  -- Stationary discount `r` usable on at least half the packets
  -- (by few movers on both sides).
  have point (a b : Option D) :
      C.c d a b - rate ≤ 1 - rate - (1 - moved a - moved b) * r - C.w a := by
    cases a <;> cases b
    · simp [moved, r, C.wnone]
    all_goals
      refine le_trans (sub_le_sub_right ((le_sub_iff_add_le).mpr (C.bonus ..)) _) ?_
      norm_num [moved]
      linarith
  refine (sum_le_sum (fun i _ => point (x i) (y i))).trans ?_
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, ← sum_mul,
    sum_sub_distrib, sum_sub_distrib, sum_const]
  simp only [nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (C.stationary d) (Nat.cast_nonneg s.card)
  linarith only [h, mul_le_mul_of_nonneg_right fx rn, mul_le_mul_of_nonneg_right fy rn,
    mul_nonneg (Nat.cast_nonneg s.card) rn]

/-- Total price at most `rate` times volume, plus forecast error term. -/
lemma match_price (s : Finset I) (μ : D → ℝ) (x : I → Option D)
    (y : D → I → Option D) (μn : ∀ d, 0 ≤ μ d) (fx : FairMotion s μ x)
    (fy : ∀ d, (∑ i ∈ s, moved (y d i)) ≤ s.card / 4)
    (W : D → I → ℝ) (δ : ℝ) (error : ∀ d, ∀ i ∈ s, |W d i - μ d| ≤ δ) :
    (∑ d, ∑ i ∈ s, W d i * (C.c d (x i) (y d i) - rate)) ≤
      Fintype.card D * (s.card : ℝ) * δ := by
  have per (d : D) :
      (∑ i ∈ s, W d i * (C.c d (x i) (y d i) - rate)) ≤
        (μ d * C.w (some d) * (s.card / 8) - μ d * (∑ i ∈ s, C.w (x i))) +
        s.card * δ := by
    calc
      _ ≤ ∑ i ∈ s, (μ d * (C.c d (x i) (y d i) - rate) + δ) := by
        refine sum_le_sum fun i hi => ?_
        rw [← sub_le_iff_le_add', ← sub_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (error d i hi)
        obtain ⟨h, j⟩ := C.interval d (x i) (y d i)
        unfold rate
        rw [abs_le]; constructor <;> linarith
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left (C.segment s d x (y d) fx.few (fy d)) (μn d)]
  -- Enough movers to cover the stationary-discount deficits.
  refine (sum_le_sum (fun d _ => per d)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_const, nsmul_eq_mul, card_univ]
  linarith only [fx.enough C.w C.wn C.wnone]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Geo.Shrink
