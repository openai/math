module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Slots
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Time windows and test shapes for the readout

`w` is used to average an observation near integer multiples of 2π in backwards
time, e.g. for evaluating the observation against a sequence of Jacobi fields.

`Palette` specifies belt-localized weights on the sphere: the i-th weight is
the i-th function evaluated at the last coordinate (divided by `belt`).
They are odd, with many further moment cancellations so the probe is
invisible in integrals against slowly varying backgrounds.
The shapes are part of the output data for ADS `hstable` (especially
the visibility test of the noncentral odd sector there); used in the
low-frequency seed and shooting in the reversal argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years
open scoped Real ContDiff

/-- Smooth even window whose translates by 2π tile with unit weight. -/
def w (t : ℝ) : ℝ :=
  Real.smoothTransition (t + π + 1 / 2) - Real.smoothTransition (t - π + 1 / 2)

theorem smooth_w : ContDiff ℝ ∞ w :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).add contDiff_const))

theorem w_nonneg (t : ℝ) : 0 ≤ w t :=
  sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith only [Real.pi_pos]))

theorem even_w : Function.Even w := by
  have symm (x : ℝ) : Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
    rw [eq_sub_iff_add_eq', Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
      add_comm (expNegInvGlue (1 - x)), ← add_div]
    exact div_self (Real.smoothTransition.pos_denom x).ne'
  intro t
  unfold w
  rw [show -t + π + 1 / 2 = 1 - (t - π + 1 / 2) by ring,
    show -t - π + 1 / 2 = 1 - (t + π + 1 / 2) by ring, symm, symm]
  abel

theorem support_w {t : ℝ} (ht : 2 * π ≤ |t|) : w t = 0 := by
  have pos (s : ℝ) (hs : 2 * π ≤ s) : w s = 0 := by
    rw [w,
      Real.smoothTransition.one_of_one_le (by linarith only [hs, Real.two_le_pi]),
      Real.smoothTransition.one_of_one_le (by linarith only [hs, Real.two_le_pi]),
      sub_self]
  rcases le_max_iff.mp ht with h | h
  · exact pos _ h
  · rw [← even_w]
    exact pos _ h

theorem fold_w {t : ℝ} (ht : t ∈ Set.Icc 0 (2 * π)) :
    w t + w (t - 2 * π) = 1 := by
  unfold w
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ht.1, Real.two_le_pi]),
    show t - 2 * π + π = t - π by ring, sub_add_sub_cancel,
    Real.smoothTransition.zero_of_nonpos (by linarith only [ht.2, Real.two_le_pi]), sub_zero]

section Rates
variable [Request] [Design] [Moment]

def belt : ℝ := d ^ (1 - a₀)
def mid : ℝ := M ^ (-Years.chi)
def cost : ℝ := d ^ (-(c 70 : ℝ))
def low : ℝ := d ^ (-(c 175 : ℝ))

theorem belt_pos : 0 < belt := Real.rpow_pos_of_pos d_pos _
theorem mid_pos : 0 < mid := Real.rpow_pos_of_pos M_pos _
theorem cost_pos : 0 < cost := Real.rpow_pos_of_pos d_pos _
theorem low_pos : 0 < low := Real.rpow_pos_of_pos d_pos _

end Rates

/-! ### Belt-localized probes -/

abbrev Palette [Dial] := Fin Dial.size → ℝ → ℝ

def Palette.mix [Dial] (p : Palette) (u : Dial.V) (y : ℝ) : ℝ := ∑ i, u i * p i y

class Paint [Dial] where
  palette [UIdx] : Palette

export Paint (palette)

class PaintOK [Request] [Design] [Scene] [Dial] [Paint] : Prop where
  smooth : Ev (∀ i, ContDiff ℝ ∞ (palette i) ∧ Function.Odd (palette i))
  supp (q : ℝ) (hq : 0 < q) : Ev (∀ i y, d ^ (-q) ≤ |y| → palette i y = 0)
  tame (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Ev (∀ i y, |iteratedDeriv n (palette i) y| ≤ d ^ (-q))
  vanish (n : ℕ) : Ev (∀ i, ∫ y, y ^ n * palette i y = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
