module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Cap unit changes

Paper 5 `cap:units`. Writing `r` for references and `l` for fold lags,
charge in actual units is

```
  amp (r-l) * raw
```

where raw uses unit reference volume (in that fold) throughout.
Indeed volume `v = vol (r-l)` affects the Euler term by a factor
`1 / v`, and then normalization affects the charge term by a factor
`sqrt v`. The amplitude is the product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Config

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable (g : Config F) (r s : g.d.Leg → ℝ)

/-- Amplitude scaling. -/
def amp : ℝ :=
  (Real.sqrt (g.clock.vol r))⁻¹

lemma amp_pos : 0 < g.amp r :=
  inv_pos.mpr (Real.sqrt_pos_of_pos (g.clock.vol_pos r))

lemma continuous_amp : Continuous g.amp :=
  g.clock.continuous_vol.sqrt.inv₀ fun _ =>
    (Real.sqrt_pos_of_pos (g.clock.vol_pos _)).ne'

lemma amp_zero : g.amp 0 = 1 := by simp [amp]

lemma amp_add : g.amp (r + s) = g.amp r * g.amp s := by
  rw [amp, amp, amp, ClockData.vol_add, Real.sqrt_mul (g.clock.vol_pos _).le, mul_inv]

lemma amp_sub : g.amp (r - s) = g.amp r / g.amp s := by
  rw [eq_div_iff (g.amp_pos _).ne', ← amp_add, sub_add_cancel]

lemma amp_neg : g.amp (-r) = (g.amp r)⁻¹ := by
  simpa only [zero_sub, amp_zero, one_div] using g.amp_sub 0 r

lemma amp_formula : g.amp r = Real.exp (-((g.n : ℝ) - 1) / 2 * ∑ j, r j) := by
  rw [amp, ClockData.vol_exp_sum]
  have dim (i : g.d.Leg) : (g.clock.dim (.inl i) : ℝ) = (g.n : ℝ) - 1 :=
    Nat.cast_pred (by have := g.hn; omega)
  simp_rw [dim]
  have sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
    apply (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr
    rw [← Real.exp_add, add_halves]
  rw [← Finset.mul_sum, sqrt_exp, ← Real.exp_neg]
  congr 1
  ring

lemma amp_high (x : g.d.High → ℝ) :
    g.amp (g.d.highOnly x) = Real.exp (-((g.n : ℝ) - 1) / 2 * ∑ j, x j) := by
  simp [amp_formula, Fintype.sum_sum_type]

private lemma rotate_sum (p : ℕ) {a b : Fold g.d.Leg} (h : a.Rotate b) :
    (∑ j, (b.lag p j - a.lag p j)) = Real.log p := by
  obtain ⟨-, i, -, -, hi, he⟩ := h
  rw [Finset.sum_eq_single i]
  · simp [Fold.lag, hi, add_mul]
  · intro j _ hj
    simp [Fold.lag, he j hj]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- On rotating into the next cut (increasing that turn), the factor
multiplying the raw reading increases. -/
lemma amp_rotate {p : ℕ} (hp : 0 < p) {a b : Fold g.d.Leg} (h : a.Rotate b) :
    g.amp (r - b.lag p) =
      g.amp (r - a.lag p) * (p : ℝ) ^ (((g.n : ℝ) - 1) / 2) := by
  have e : r - b.lag p = r - a.lag p + -(b.lag p - a.lag p) := by abel
  rw [e, amp_add, amp_neg, amp_formula g (b.lag p - a.lag p)]
  congr 1
  simp only [Pi.sub_apply, rotate_sum g p h]
  rw [← Real.exp_neg, Real.rpow_def_of_pos (Nat.cast_pos.mpr hp)]
  congr 1
  ring

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Config
