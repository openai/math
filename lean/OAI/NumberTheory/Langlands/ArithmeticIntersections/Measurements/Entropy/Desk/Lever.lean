module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Foot
import Mathlib.Tactic.Ring

/-!
# Leverage by convexity, in through-real estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false


/-- Linear upper bound from affine upper bound far out (normalize
so that we're interested at t = 1). -/
lemma credit_at_one {ι : Type*} (l : Filter ι) (f : ι → ℝ → ℝ) (a C : ℝ)
    (h : ∀ D : ℝ, 0 < D → Reaches l (fun i => f i 0 - f i D) (D*a-C))
    (hc : ∀ t D, t ∈ Set.Icc (0:ℝ) 1 → 0 < D →
      ∀ᶠ i in l, f i (t*D) ≤ (1-t)*f i 0 + t*f i D) :
    Reaches l (fun i => f i 0 - f i 1) a := by
  apply Reaches.leverage C
  filter_upwards [eventually_ge_atTop (1:ℝ)] with D hD
  have hp := zero_lt_one.trans_le hD
  apply (h D hp).mono
  filter_upwards [hc (1/D) D ⟨by positivity, (div_le_one hp).mpr hD⟩ hp] with i k
  rw [div_mul_cancel₀ _ hp.ne'] at k
  field_simp at k
  linarith

/-- Convexity around given center and displacement. -/
lemma credit_shift {ι : Type*} (l : Filter ι) (f : ι → ℝ → ℝ) (a C x d : ℝ)
    (h : ∀ D : ℝ, 0 < D → Reaches l (fun i => f i x - f i (x+D*d)) (D*a-C))
    (hc : ∀ t y, t ∈ Set.Icc (0:ℝ) 1 →
      ∀ᶠ i in l, f i ((1-t)*x + t*y) ≤ (1-t)*f i x + t*f i y) :
    Reaches l (fun i => f i x - f i (x+d)) a := by
  have k := credit_at_one l (fun i t => f i (x+t*d)) a C (by simpa using h)
    (fun t D ht _ => by
      rw [show x + t*D*d = (1-t)*x + t*(x+D*d) by ring, zero_mul,add_zero]
      exact hc _ _ ht)
  simpa using k

lemma tends_signed {ι : Type*} (l : Filter ι) (f : ι → ℝ → ℝ) (e C : ℝ)
    (h : ∀ D, Reaches l (fun i => f i 0 - f i D) (-(D*e)-C))
    (hc : ∀ t x y, t ∈ Set.Icc (0:ℝ) 1 →
      ∀ᶠ i in l, f i ((1-t)*x + t*y) ≤ (1-t)*f i x + t*f i y)
    (d : ℝ) :
    Tendsto (fun i => f i d - f i 0) l (𝓝 (d*e)) := by
  have u (x) : Reaches l (fun i => f i 0 - f i x) (-(x*e)) := by
    simpa using credit_shift l f (-(x*e)) C 0 x
      (fun D _ => by simpa [mul_assoc] using h (D*x)) (fun _ _ => hc _ _ _)
  apply Reaches.tendsto
  · have k := u (-d)
    rw [neg_mul,neg_neg] at k
    apply k.mono
    filter_upwards [hc (1/2) d (-d) (by norm_num)] with i hi
    rw [show (1-1/2)*d+1/2*-d=0 by ring] at hi
    linarith
  · simpa using u d

/-- When the hot price is dominated by a cold price of linear
stripped increment, its gap can't decrease along the positive ray. -/
lemma deficit_advance {ι : Type*} (l : Filter ι) (P H : ι → ℝ → ℝ) (e C : ℝ)
    (h : ∀ d, 0 ≤ d → Tendsto (fun i => P i d - P i 0) l (𝓝 (d*e)))
    (hh : ∀ d, 0 ≤ d → ∀ᶠ i in l, H i d ≤ P i d)
    (hc : ∀ t x y, t ∈ Set.Icc (0:ℝ) 1 →
      ∀ᶠ i in l, H i ((1-t)*x + t*y) ≤ (1-t)*H i x + t*H i y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b)
    (hC : ∀ᶠ i in l, P i 0 - H i a ≤ C) :
    Reaches l (fun i => (P i b - H i b) - (P i a - H i a)) 0 := by
  have u := credit_shift l H (-((b-a)*e)) (C+a*e) a (b-a)
    (fun D hD => by
      have n := add_nonneg ha (mul_nonneg hD.le (sub_nonneg.mpr hb))
      intro ε he
      filter_upwards [Reaches.of_tendsto (h _ n).neg ε he, hh _ n, hC] with i hi hj hk
      linarith only [hi,hj,hk])
    (fun _ _ => hc _ _ _)
  rw [add_sub_cancel] at u
  have k := u.add (Reaches.of_tendsto ((h b (ha.trans hb)).sub (h a ha)))
  rw [sub_mul, neg_add_cancel] at k
  apply k.mono
  filter_upwards with i
  linarith

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
