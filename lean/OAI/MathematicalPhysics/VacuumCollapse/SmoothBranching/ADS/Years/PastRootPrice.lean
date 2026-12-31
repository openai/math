module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Arithmetic with reversal scales

With

    open scoped ADS.Years.TimePrice

`price` unfolds the named rates of the long reversal (`D gam ... b N L`).
It knows positivity of `P mu amp W` but doesn't unfold them.
For estimates, give explicit hints, e.g.

    -- variable [Timing] [Span] [GoodSpan] (t : Hy ℝ)
    have : N ^ eta ≺ P t := by price [Timing.P_lower t]

We provide some extra such lemmas here.

It's best to hint few things if possible, not all of
`Timing.envelope` for instance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

public section

namespace TimePrice
open scoped Ultra.Auction

attribute [scoped price_def] D gam zed alpha iota chi eps kap eta b N L

attribute [scoped price_rule Yradius] one_le_Yradius
attribute [scoped price_rule Yperiod] Yperiod_pos

attribute [scoped price_rule P] P_pos
attribute [scoped price_rule mu] mu_pos
attribute [scoped price_rule amp] amp_pos
attribute [scoped price_rule W] W_pos

attribute [scoped price_rule Ramp.step] Ramp.step_nonneg Ramp.step_le_one
attribute [scoped price_rule dropOff] dropOff_nonneg

end TimePrice

open scoped TimePrice
open Ultra

variable [Request] [Design] [Scene]

theorem Yperiod_bounds :
    Ev (M ^ (-1.01 : ℝ) ≤ Yperiod ∧ Yperiod ≤ M ^ (-1.011 : ℝ)) := by
  unfold Yperiod Yradius
  price [Real.two_le_pi, Real.pi_le_four]

namespace Timing

variable [Pace] [timing : Timing]
include timing

variable [Span] [good : GoodSpan]
include good

theorem tT_bounds : Ev (10 * L ≤ tT ∧ tT ≤ M ^ (-1.001 : ℝ)) :=
  (GoodSpan.timeOK.and Timing.full).mono fun h => ⟨h.1.1, h.1.2.trans h.2.2⟩

variable (t : Hy ℝ)

theorem P_lower : Ev (m ^ (-gam) ≤ P t) :=
  (Timing.envelope t).mono fun h => h.1

theorem P_upper : Ev (P t ≤ 2 * N ^ b / m) :=
  (Timing.envelope t).mono fun h => h.2.1

theorem mu_lower : Ev (m / 2 ≤ mu t) :=
  (Timing.envelope t).mono fun h => h.2.2.1

theorem mu_upper : Ev (mu t ≤ m ^ (0.046 : ℝ)) :=
  (Timing.envelope t).mono fun h => h.2.2.2.1

theorem amp_lower : Ev (mu t ≤ amp t) :=
  (Timing.envelope t).mono fun h => h.2.2.2.2.1

theorem amp_upper : Ev (amp t ≤ m ^ (0.045 : ℝ)) :=
  (Timing.envelope t).mono fun h => h.2.2.2.2.2.1

theorem W_amp : Ev (W t * amp t ≤ 1) :=
  (Timing.envelope t).mono fun h => h.2.2.2.2.2.2

theorem mu_P : Ev (mu t * P t ≤ 2 * N ^ b) :=
  ((amp_lower t).and (daylight t)).mono fun h =>
    le_trans (mul_le_mul_of_nonneg_right h.1 (P_pos _).le) h.2

theorem pre (ht : Ev (t ∈ hearth ∧ t ≤ tT)) :
    Ev (W t * mu t = 1 ∧ amp t = mu t) := by
  have h : Ev (W t * mu t = 1) :=
    (room.and ht).mono fun g => by rw [g.1.W_eq g.2.1 g.2.2, inv_mul_cancel₀ (mu_pos _).ne']
  exact h.and (main t h)

end Timing

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
