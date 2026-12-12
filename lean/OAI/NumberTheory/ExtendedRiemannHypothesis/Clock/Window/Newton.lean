module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Definitions
import Mathlib.Tactic.NoncommRing

/-!
# Quadratic convergence of the clock factorization algorithm

The key estimate on the factorization used for circuit construction: powers of two
degrees are correct after logarithmically many iterations. We also show that the
factorization equation holds in the limit. The only property of the projections used
here is that they sum to the identity and preserve degree. Slope control is proved
separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

variable {R α : Type*} [Ring R]

namespace Series

/-- Vanishing through degree `n-1`. -/
def Vanishes (n : ℕ) (f : Series α R) : Prop :=
  ∀ s : Multiset α, s.card < n → coeff s f = 0

variable {n m : ℕ} {f g : Series α R}

theorem Vanishes.mul (hf : Vanishes n f) (hg : Vanishes m g) :
    Vanishes (n + m) (f * g) := by
  intro s hs
  rw [coeff_mul]
  apply Multiset.sum_eq_zero
  intro _ hx
  obtain ⟨⟨p, q⟩, h, rfl⟩ := Multiset.mem_map.mp hx
  have hpq : p + q = s := Multiset.mem_antidiagonal.mp h
  change coeff p f * coeff q g = 0
  rw [← hpq, Multiset.card_add] at hs
  by_cases hp : p.card < n
  · rw [hf _ hp, zero_mul]
  · rw [hg _ (by omega), mul_zero]

theorem Vanishes.sub (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f - g) := by
  intro s hs
  rw [map_sub, hf _ hs, hg _ hs, sub_self]

theorem Vanishes.add (hf : Vanishes n f) (hg : Vanishes n g) :
    Vanishes n (f + g) := by
  intro s hs
  rw [map_add, hf _ hs, hg _ hs, add_zero]

theorem vanishes_zero (f : Series α R) : Vanishes 0 f := by
  intro _ h
  exact ((Nat.not_lt_zero _) h).elim

theorem Vanishes.mul_left (hf : Vanishes n f) (g : Series α R) : Vanishes n (g * f) := by
  simpa using (vanishes_zero g).mul hf

theorem Vanishes.mul_right (hf : Vanishes n f) (g : Series α R) : Vanishes n (f * g) :=
  hf.mul (vanishes_zero g)

theorem vanishes_one : Vanishes 1 f ↔ coeff 0 f = 0 := by
  simp [Vanishes]

theorem eq_zero_of_vanishes (hf : ∀ n, Vanishes n f) : f = 0 := by
  ext s
  rw [map_zero, hf (s.card + 1) s (Nat.lt_succ_self _)]

theorem leftRightInverse (h : f * g = 1) (hf : coeff 0 f = 1) :
    g * f = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  induction n with
  | zero => apply vanishes_zero
  | succ n ih =>
    have h₁ : Vanishes 1 (1 - f) := vanishes_one.mpr (by simp [hf])
    have e : (1 - f) * (g * f - 1) = g * f - 1 := by
      rw [sub_mul, one_mul, mul_sub f, ← mul_assoc f, h, one_mul,
        mul_one, sub_self, sub_zero]
    rw [Nat.add_comm, ← e]
    exact h₁.mul ih

end Series

open Series

variable {C : Type*} [Fintype C] [DecidableEq C]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

theorem Series.Vanishes.cut {f : Ser} {n : ℕ} (h : Vanishes n f)
    (side : Side) : Vanishes n (Window.cut side t u 0 f) := by
  intro s hs
  rw [coeff_cut, h s hs, map_zero]

theorem cut_fast_add_slow (n : ℕ) (f : Ser) :
    cut .fast t u n f + cut .slow t u n f = f := by
  ext s i j
  rw [map_add, coeff_cut, coeff_cut, Matrix.add_apply, mask_apply, mask_apply]
  simp only [Side.allows, ← not_le]
  split <;> simp_all

private theorem quadratic {x p q : Series α R} {n : ℕ}
    (h : Vanishes n (x - 1)) (hp : Vanishes n p) (hq : Vanishes n q)
    (he : p + q = x - 1) :
    Vanishes (n + n) ((1 - p) * x * (1 - q) - 1) := by
  have ex : x = p + q + 1 := by rw [he, sub_add_cancel]
  have e : (1 - p) * x * (1 - q) - 1 =
      p * x * q - p * (x - 1) - (x - 1) * q := by rw [ex]; noncomm_ring
  rw [e]
  exact (((hp.mul_right _).mul hq).sub (hp.mul h)).sub (h.mul hq)

private theorem vanish_error (n : ℕ) : Vanishes (2 ^ n)
    ((iterate t u T n).1 * expo T * (iterate t u T n).2 - 1) := by
  induction n with
  | zero => simp [iterate, vanishes_one]
  | succ n ih =>
    rw [iterate, pow_succ, mul_two]
    simpa only [mul_assoc] using
      quadratic ih (ih.cut t u .fast) (ih.cut t u .slow) (cut_fast_add_slow _ _ _ _)

private theorem stable (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T (n + 1)).1 = coeff s (iterate t u T n).1 ∧
    coeff s (iterate t u T (n + 1)).2 = coeff s (iterate t u T n).2 := by
  have h := vanish_error t u T n
  rw [iterate]
  constructor
  · dsimp only
    rw [sub_mul, one_mul, map_sub, (h.cut t u .fast).mul_right _ s hs, sub_zero]
  · dsimp only
    rw [mul_sub, mul_one, map_sub, (h.cut t u .slow).mul_left _ s hs, sub_zero]

/-- Quadratic convergence. -/
theorem coeff_iterate (n : ℕ) (s : Multiset α) (hs : s.card < 2 ^ n) :
    coeff s (iterate t u T n).1 = coeff s (fast t u T) ∧
    coeff s (iterate t u T n).2 = coeff s (slow t u T) := by
  have h (k l : ℕ) (hk : s.card < 2 ^ k) (hl : k ≤ l) :
      coeff s (iterate t u T l).1 = coeff s (iterate t u T k).1 ∧
      coeff s (iterate t u T l).2 = coeff s (iterate t u T k).2 := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ l hl ih =>
      have hh : s.card < 2 ^ l := hk.trans_le (Nat.pow_le_pow_right (by decide) hl)
      obtain ⟨h₁, h₂⟩ := stable t u T l s hh
      rw [h₁, h₂]
      exact ih
  obtain hl | hl := le_total s.card n
  · exact h _ _ (Nat.lt_two_pow_self) hl
  · exact ⟨(h _ _ hs hl).1.symm, (h _ _ hs hl).2.symm⟩

@[simp]
theorem coeff_fast_empty : coeff 0 (fast t u T) = 1 :=
  (coeff_iterate_empty t u T 0).1

@[simp]
theorem coeff_slow_empty : coeff 0 (slow t u T) = 1 :=
  (coeff_iterate_empty t u T 0).2

/-- Factorization equation, in terms of the inverse factors. -/
theorem sandwich :
    fast t u T * expo T * slow t u T = 1 := by
  apply sub_eq_zero.mp
  apply eq_zero_of_vanishes
  intro n
  let x := (iterate t u T n).1
  let y := (iterate t u T n).2
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have ha : Vanishes n (fast t u T - x) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).1]
    exact sub_self _
  have hb : Vanishes n (slow t u T - y) := by
    intro s hs
    rw [map_sub, ← (coeff_iterate t u T n s (hs.trans hlt)).2]
    exact sub_self _
  have hc : Vanishes n (x * expo T * y - 1) :=
    fun s hs => vanish_error _ _ _ _ s (hs.trans hlt)
  have e :
      fast t u T * expo T * slow t u T - 1 =
        (fast t u T - x) * expo T * slow t u T +
        x * expo T * (slow t u T - y) + (x * expo T * y - 1) := by noncomm_ring
  rw [e]
  exact (((ha.mul_right _).mul_right _).add (hb.mul_left _)).add hc

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
