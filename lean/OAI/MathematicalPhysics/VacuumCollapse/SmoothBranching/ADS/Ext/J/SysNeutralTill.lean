module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralDock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid

/-!
# Prices of power and its perturbations

Estimates used in pricing returns and updating amplitudes in
the neutral equations (`janchor`).

Two comparators are especially useful:

* `payout` is the price of nominal power by weight, up to the very
  small variation in port amplitudes. This variation is covered
  by a volume fee.
* `sidePower` is a scale by side only. The swap mass times nominal
  power has price at least `sidePower` minus a side-independent
  bond fee (and smaller taxes). This comparison can be reversed
  **except** at high Reserve weight, where the power is simply
  much cheaper to carry (small magnitude).

This file also collects some generic price arithmetic; see `nearOne`
and its variants.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped StampCalc

section
namespace Cabin

open ZoomCalc
open scoped FastAdd

open Pod.Duty

variable [Zoom]

/-! ## Generic operations -/

section

variable {p : ℝ} {x y : K}

theorem unit_mul (hx : Price 0 x) (hy : Price p y) : Price p (x*y) :=
  zero_add p ▸ hx.mul hy

theorem mul_unit (hx : Price p x) (hy : Price 0 y) : Price p (x*y) :=
  add_zero p ▸ hx.mul hy

theorem div_unit (hx : Price p x) (hy : Low 0 y) : Price p (x/y) :=
  sub_zero p ▸ hx.div hy

theorem nearOne (hp : 0 < p) (hx : Price p (x-1)) : ExactPrice 0 x :=
  add_sub_cancel 1 x ▸ ExactPrice.one.add (hx.high hp)

theorem nearOne_sq (hp : 0 < p) (hx : Price p (x^2-1)) : ExactPrice 0 x := by
  have h := (nearOne hp hx).sqrt (sq_nonneg x)
  rw [zero_div] at h
  have e : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [e, K.sqrt_sq (abs_nonneg x)] at h
  exact ⟨price_abs_iff.mp h.price, low_abs_iff.mp h.low⟩

theorem mul_nearOne (hx : Price 0 x) (h : Price p (y-1)) :
    Price p (x*y-x) := by
  rw [← mul_sub_one]
  exact unit_mul hx h

theorem square_diff (hx : Price 0 x) (hy : Price 0 y) (h : Price p (x-y)) :
    Price p (x^2 - y^2) := by
  rw [sq_sub_sq]
  exact unit_mul (hx.add hy) h

theorem positive_bonus (hp : 0 < p) (hx : Price p x) : 0 < 1+x := by
  have h := (hx.high hp).abs_lt ExactPrice.one.low
  rw [abs_one] at h
  exact neg_lt_iff_pos_add'.mp (abs_lt.mp h).1

theorem price_from_sq (hx : 0 ≤ x) (h : Price p (x^2-1)) : Price p (x-1) := by
  apply h.of_abs_le
  rw [← one_pow (M := K) 2, sq_sub_sq, abs_mul, one_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) ((le_add_of_nonneg_left hx).trans (le_abs_self _))

theorem sqrt_bonus (hp : 0 < p) (hx : Price p x) :
    Price p ((1+x).sqrt - 1) := by
  apply price_from_sq (K.sqrt_nonneg _)
  rwa [K.sq_sqrt (positive_bonus hp hx).le, add_sub_cancel_left]

end

variable [Request] [Design] [Forecast]

/-! ## Allowances by weight -/

section

variable (s : Stage)

/-- Power at nominal, without the port variation. -/
abbrev payout (w : Weight) := 2 * s.amplitude w

/-- Mass times nominal power. The wage surprises here: low power
on Tanner nodes is offset by an extra fee built into the pole.
High Reserve waves are the exception: they pay more than this
target. -/
abbrev swapped (e : ℤˣ) := sidePower s e - bondFee s

/-- Solo teams. -/
def BaseTeam (t : Team) := t = .soloR ∨ t = .soloT

instance : DecidablePred BaseTeam := fun _ => inferInstanceAs (Decidable (_ ∨ _))

theorem volume_pos : 0 < s.volume := by stamp_calc s.weight_pos []
theorem boost_pos : 0 < s.boost := by stamp_calc s.weight_pos []
theorem bondFee_pos : 0 < bondFee s := by stamp_calc s.weight_pos []

theorem payout_base (w : Weight) (h : BaseTeam w.team) :
    payout s w = sidePower s w.side - 2 * s.boost := by
  cases w with
  | soloR | soloT => exact mul_sub _ _ _
  | _ => cases h with | inl h | inr h => contradiction

theorem swapped_exact (w : Weight) (h : ¬BaseTeam w.team) (hw : w ≠ .resHi) :
    payout s w - s.pole w = swapped s w.side := by
  cases w with
  | soloR => exact (h (.inl rfl)).elim
  | soloT => exact (h (.inr rfl)).elim
  | resHi => contradiction
  | resLo | tanPort =>
    congr 1
    exact add_zero _
  | tanNode =>
    change 2*(_ + s.fy s.e'/2) - (_ + s.fy s.e') = 2 * s.tCost - _
    rw [mul_add, mul_div_cancel₀ _ two_ne_zero, add_sub_add_right_eq_sub]

theorem swapped_nonbase (w : Weight) (h : ¬BaseTeam w.team) :
    swapped s w.side ≤ payout s w - s.pole w := by
  by_cases hw : w = .resHi
  · subst w
    change 2 * s.rCost - _ ≤ 2 * (s.L * s.rCost) - (s.fy s.e + 0)
    stamp_calc s.weight_pos []
  · exact (swapped_exact s w h hw).ge

theorem swapped_le (w : Weight) :
    swapped s w.side - 2 * s.boost ≤ payout s w - s.pole w := by
  by_cases h : BaseTeam w.team
  · have hw : w ≠ .tanNode := by rintro rfl; rcases h with h|h <;> contradiction
    rw [payout_base _ _ h, Params.pole, ite_eq_right hw, add_zero, swapped, bondFee, sub_right_comm]
  · exact (sub_le_self _ (mul_nonneg zero_le_two (boost_pos s).le)).trans
      (swapped_nonbase s w h)

theorem bondFee_le (w : Weight) : bondFee s ≤ s.pole w := by
  apply le_add_of_nonneg_right
  split
  · stamp_calc s.weight_pos []
  · exact le_rfl

theorem payout_nonbase (w : Weight) (h : ¬BaseTeam w.team) :
    sidePower s w.side ≤ payout s w := by
  simpa only [swapped, sub_add_cancel] using
    add_le_add (swapped_nonbase s w h) (bondFee_le s w)

theorem payout_ge (w : Weight) :
    sidePower s w.side - 2 * s.boost ≤ payout s w := by
  by_cases h : BaseTeam w.team
  · exact (payout_base s w h).ge
  · exact (sub_le_self _ (mul_nonneg zero_le_two (boost_pos s).le)).trans
      (payout_nonbase s w h)

theorem gross_near (w : Weight) :
    gross s w - s.boost ≤ s.amplitude w ∧
    s.amplitude w ≤ gross s w + tax s := by
  have ht := le_of_lt (tax_pos s)
  have hb := le_of_lt (boost_pos s)
  cases w with
  | soloR | soloT =>
    exact ⟨le_rfl, (sub_le_self _ hb).trans (le_add_of_nonneg_right ht)⟩
  | tanNode =>
    constructor
    · exact (sub_le_self _ hb).trans (le_add_of_nonneg_right (by stamp_calc s.weight_pos []))
    · refine add_le_add le_rfl ?_
      stamp_calc s.weight_pos []
  | resHi | resLo | tanPort =>
    exact ⟨sub_le_self _ hb, le_add_of_nonneg_right ht⟩

theorem margin_pos (t : Team) : 0 < margin s t := by
  cases t with
  | soloR | soloT | reserve => rw [margin]; stamp_calc s.weight_pos []
  | tanner => exact div_pos (bondFee_pos s) (by norm_num)

end

end Cabin
end

open ZoomCalc Cabin Pod.Duty
open scoped FastAdd

variable [Zoom] [Request] [Design] [Forecast]

namespace Album

variable {a : Album} {s : Stage}

namespace Priced

variable (h : a.Priced s)
include h

theorem amp_band (i) :
    Price (s.amplitude (a.weight i) - s.volume/2) (a.amp i) ∧
    Low (s.amplitude (a.weight i) + s.volume/2) (a.amp i) := by
  by_cases hi : a.weight i = .tanPort
  · rw [hi]
    have hv : s.ny 10 ≤ s.volume/2 := by stamp_calc s.weight_pos []
    exact ⟨(h.port_price i hi).mono (sub_le_sub le_rfl hv),
      (h.port_low i hi).mono (add_le_add le_rfl hv)⟩
  · have hv := half_pos (volume_pos s)
    exact ⟨(h.amp_price i hi).price.mono (sub_le_self _ hv.le),
      (h.amp_price i hi).low.mono (le_add_of_nonneg_right hv.le)⟩

theorem power_payout (i) : Price (payout s (a.weight i) - s.volume) (a.power i) := by
  have h₂ := (h.amp_band i).1.pow 2
  rwa [Nat.cast_ofNat, mul_sub, mul_div_cancel₀ _ two_ne_zero] at h₂

theorem low_payout (i) : Low (payout s (a.weight i) + s.volume) (a.power i) := by
  have h₂ := (h.amp_band i).2.pow 2
  rwa [Nat.cast_ofNat, mul_add, mul_div_cancel₀ _ two_ne_zero] at h₂

end Priced

theorem Priced.fraction_mul (h : a.Priced s) (g : a.Game) (i) :
    a.fraction g i * a.amp i = g.amp i :=
  div_mul_cancel₀ _ (h.amp_pos i).ne'

theorem Priced.fraction_mul_power (h : a.Priced s) (g : a.Game) (i) :
    a.fraction g i ^ 2 * a.power i = g.power i := by
  rw [power, ← mul_pow, h.fraction_mul]
  rfl

namespace Admissible

variable {p : Option Team} {g : a.Game} (h : a.Admissible s p g)
include h

theorem exact_fraction (i) (hi : p ≠ some (a.team i)) :
    ExactPrice 0 (a.fraction g i) :=
  nearOne_sq (margin_pos s _) (h.fraction_sq i hi)

theorem price_fraction (i) : Price 0 (a.fraction g i) := by
  by_cases hi : p = some (a.team i)
  · rw [Album.fraction, h.zero_amp i hi, zero_div]
    exact .zero
  · exact (h.exact_fraction i hi).price

theorem price_amp (ha : a.Priced s) (i) :
    Price (s.amplitude (a.weight i) - s.volume/2) (g.amp i) :=
  ha.fraction_mul g i ▸ unit_mul (h.price_fraction i) (ha.amp_band i).1

theorem low_amp (ha : a.Priced s) (i) (hi : p ≠ some (a.team i)) :
    Low (s.amplitude (a.weight i) + s.volume/2) (g.amp i) := by
  simpa only [zero_add, ha.fraction_mul] using
    (h.exact_fraction i hi).low.mul (ha.amp_band i).2

theorem power_payout (ha : a.Priced s) (i) :
    Price (payout s (a.weight i) - s.volume) (g.power i) := by
  have h₀ : Price 0 (a.fraction g i ^ 2) := by
    simpa only [mul_zero] using (h.price_fraction i).pow 2
  rw [← ha.fraction_mul_power]
  exact unit_mul h₀ (ha.power_payout i)

theorem low_payout (ha : a.Priced s) (i) (hi : p ≠ some (a.team i)) :
    Low (payout s (a.weight i) + s.volume) (g.power i) := by
  have h₀ := (h.exact_fraction i hi).low.pow 2
  rw [mul_zero] at h₀
  simpa only [zero_add, ha.fraction_mul_power] using h₀.mul (ha.low_payout i)

end Admissible

theorem Priced.sub_amp (ha : a.Priced s) {g g' : a.Game} {i} {t : ℝ}
    (h : Price t (a.fraction g' i - a.fraction g i)) :
    Price (s.amplitude (a.weight i) - s.volume/2 + t) (g'.amp i - g.amp i) := by
  have h' := h.mul (ha.amp_band i).1
  rwa [add_comm t, sub_mul, ha.fraction_mul, ha.fraction_mul] at h'

theorem Priced.sub_power (ha : a.Priced s)
    {p p' : Option Team} {g g' : a.Game}
    (hg : a.Admissible s p g) (hg' : a.Admissible s p' g')
    {i} {t : ℝ} (h : Price t (a.fraction g' i - a.fraction g i)) :
    Price (payout s (a.weight i) - s.volume + t) (g'.power i - g.power i) := by
  have h' := (square_diff (hg'.price_fraction i) (hg.price_fraction i) h).mul
    (ha.power_payout i)
  rwa [add_comm t, sub_mul, ha.fraction_mul_power, ha.fraction_mul_power] at h'

theorem Admissible.lifts_fraction
    {p : Option Team} {g : a.Game} (hg : a.Admissible s p g)
    (ha : a.Priced s) : Lifts (a.fraction g) := by
  unfold Album.fraction
  simp only [div_eq_mul_inv]
  exact hg.lifts_amp.mul (ha.lifts_amp.inv (fun i _ => (ha.amp_pos i).ne'))

theorem Admissible.lifts_power {p : Option Team} {g : a.Game} (hg : a.Admissible s p g) :
    Lifts g.power :=
  hg.lifts_amp.pow 2

end Album

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
