module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The reversal scales on the circle

The scales `P, mu, W, amp` describe respectively the frequency ceiling,
the size budget on the main slab, suppression at the terminal end, and
the amplitude budget counting the suppressed slab.

Here we package the elementary estimates used in the proof. Some features
(to compare with ADS Y setup):

* The top potential strength `amp * P` is allowed to be as large as
  a small power `N^b` up to constants. But unless we are near the high
  end in frequency, we get a gain.
* Where the weight changes from its main value, the amplitude uses
  a polynomial cap based on classical bounds. Here the frequency is
  at the low end.
* `W` has the proper sign through the active region, with a smooth
  square in the log-derivative. All weights drift very slowly, even
  across galaxy neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped ContDiff

variable [Request] [Design]

/-- Square root for the extra suppression. -/
def hinge [Moment] [Horizon] (t : ℝ) : ℝ :=
  Real.sqrt (d⁻¹ / L) * Ramp.root ((foldTime t - tT) / L)

variable [Scene] [Pace]

class Timing : Prop where
  /-- The upper duration passes the minimum. -/
  full_ok : Ev (10 * L ≤ fullT)
  full : Ev (M ^ (-0.999 : ℝ) ≤ fullT ∧ fullT ≤ M ^ (-1.001 : ℝ))
  room [Span] [GoodSpan] : Ev Room
  room_all : Ev (∀ [Horizon], TimeOK → Room)
  rates : Ev (M ^ (1.0001 : ℝ) ≤ sigma ∧ sigma ≤ M ^ (0.9999 : ℝ) ∧
    0.89 < g ∧ g < 0.954)

  /-- Envelopes throughout. -/
  envelope [Span] [GoodSpan] (t : Hy ℝ) :
    Ev (m ^ (-gam) ≤ P t ∧ P t ≤ 2 * N ^ b / m ∧
      m / 2 ≤ mu t ∧ mu t ≤ m ^ (0.046 : ℝ) ∧
      mu t ≤ amp t ∧ amp t ≤ m ^ (0.045 : ℝ) ∧
      W t * amp t ≤ 1)
  /-- Combined critical scale. -/
  daylight [Span] [GoodSpan] (t : Hy ℝ) :
    Ev (amp t * P t ≤ 2 * N ^ b)
  /-- Away from the high end, a gain. -/
  cool [Span] [GoodSpan] (t : Hy ℝ)
    (ht : Ev (P t ≤ N ^ (-0.001 : ℝ) / m)) :
    Ev (amp t * P t ≤ N ^ (-0.00001 : ℝ))
  /-- Where the main weight holds, the amplitude equals size. -/
  main [Span] [GoodSpan] (t : Hy ℝ)
    (ht : Ev (W t * mu t = 1)) :
    Ev (amp t = mu t)
  /-- Where it doesn't, `P` is at the low end. -/
  low [Span] [GoodSpan] (t : Hy ℝ)
    (ht : Ev (W t * mu t ≠ 1)) :
    Ev (P t ≤ 2 * N ^ b * m ^ (-gam))
  hot [Span] [GoodSpan] (t : Hy ℝ)
    (ht : Ev (N ^ (-10 * eps) ≤ P t * amp t)) :
    Ev (N ^ (-0.001 : ℝ) / m ≤ P t ∧ W t * mu t = 1)
  cool_full [Span] [GoodSpan] (t : Hy ℝ)
    (hf : Ev (tT = fullT))
    (ht : Ev (P t * amp t ≤ N ^ (-10 * eps))) :
    Ev (W t * m ≤ N ^ (-50 * eps))
  short [Span] :
    Ev (tT = 10 * L → ∀ t : ℝ,
      m / 2 ≤ mu t ∧ mu t ≤ 2 * m ∧ P t ≤ 2 * N ^ b * m ^ (-gam))
  full_P [Span] :
    Ev (tT = fullT → ∀ t, P t = N ^ b * m⁻¹ * Real.exp (-slow t))
  /-- Suppression beyond the transition. -/
  suppress [Span] [GoodSpan] (t : Hy ℝ)
    (ht : Ev (tT + L ≤ t ∧ t ≤ tT + 3 * L)) (C : ℝ) :
    Ev (W t ≤ m ^ C)
  slow_bound [Span] [GoodSpan] (t : Hy ℝ) :
    Ev (-d ≤ slow t ∧ slow t ≤ sigma * tT + d)

  /-- Comparing weights at nearby points. -/
  drift [Span] [GoodSpan] (s t : Hy ℝ)
    (h : Ev (|foldTime (s - t)| ≤ d ^ (-4 : ℝ))) :
    Ev (P s ≤ 2 * P t ∧ mu s ≤ 2 * mu t ∧ amp s ≤ 2 * amp t ∧
      W s ≤ 2 * W t ∧ |slow s - slow t| ≤ d)

  smooth [Span] [GoodSpan] :
    Ev (ContDiff ℝ ∞ slow ∧ ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ mu ∧
      ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ hinge ∧ Function.Periodic hinge Yperiod)
  /-- Log derivative formula in the active region. -/
  deriv_W [Span] [GoodSpan] :
    Ev (∀ t ∈ hearth, deriv W t = -(g * sigma + hinge t ^ 2) * W t)
  hinge_bound [Span] [GoodSpan] (k : ℕ) :
    Ev (∀ t : ℝ, |iteratedDeriv k hinge t| ≤ d ^ 4)
  derivatives [Span] [GoodSpan] (k : ℕ) (hk : k ≠ 0) :
    Ev (∀ t : ℝ,
      |iteratedDeriv k slow t| ≤ d ^ 6 ∧
      |iteratedDeriv k P t| ≤ d ^ 6 * P t ∧
      |iteratedDeriv k mu t| ≤ d ^ 6 * mu t ∧
      |iteratedDeriv k W t| ≤ d ^ 6 * W t ∧
      |iteratedDeriv k (fun s => (W s)⁻¹) t| ≤ d ^ 6 * (W t)⁻¹)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
