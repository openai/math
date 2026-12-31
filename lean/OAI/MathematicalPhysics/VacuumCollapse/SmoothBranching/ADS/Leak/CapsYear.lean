module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPISize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPIFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core

/-!
# Attenuation of the high wave bands

A propagation estimate for medium and hard frequencies in long reversal
(ADS yearly). It uses the same positive commutator and recovery geometry
as in the leakage argument, here with an isotropic frequency gate. Thus it
only asks for a wave-equation residual tested at high frequency.

This is a standalone estimate: no bootstrap trajectory assumptions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Years Front Ultra RM Micro Action

/-- The two bands of attenuation. -/
inductive Season
  | medium
  | hard

namespace Season

variable [Request] [Design]

/-- Residual need only be tested above this threshold. -/
def low [Moment] : Season → ℝ
  | .medium => N ^ (zed / 4)
  | .hard => m⁻¹ * N ^ (-0.5 : ℝ)

/-- High-wave conclusion is drawn above this threshold. -/
def high [Moment] : Season → ℝ
  | .medium => N ^ (zed / 2)
  | .hard => m⁻¹ * N ^ (-0.3 : ℝ)

end Season

variable [Request] [Design] [Scene]

/-- Test amplitude and regularity. -/
structure YearTest [Kit] (s : Season) (i : HPane) (t : Hy WaveField) : Prop where
  motif : Motif 8 t
  near : Near t i
  cone : Ev (InCone 0.29 t)
  tt : Ev (IsTT t)
  size : X opPath t ≲[faint] 1
  support : Ev (∀ k : CIdx × WaveIx, lam k.1 < s.low → t k = 0)

/-- No waves needed outside this active region. -/
def Active [Span] (i : HPane) : Prop :=
  Ev (mark i ∈ Set.Icc (-(2 * L)) (tT + 2.6 * L))

/-- A window where the weight matters. -/
def Significant [Pace] [Span] (i : HPane) : Prop :=
  1 ≲[coarse] W (mark i)

variable [Pace] [WGeo.Yard]

/-- Hypotheses on the phase. -/
structure YearVeil [Span] (v : Hy Veil) : Prop where
  basic : Veil.Basic v
  placed : Veil.Placed v
  scalar : Veil.Scalar v
  light : Veil.LightOn v (WGeo.Ray.flow WGeo.Yard.dome) (N ^ (kap / 10000))

variable [Kit] [Press]

class YearAPI : Prop where
  /-- The high-band estimate follows with small losses from a budget on the
  wave-equation residual. -/
  attenuate [Span] [GoodSpan] (s : Season) (v : Hy Veil) (hv : YearVeil v)
    (r : Hy ℝ) (hr₀ : Ev (0 < r)) (hr : 1 ≲[coarse] r) (hr' : r ≲[coarse] 1)
    (ψ : Hy WaveField) (hm : Motif 8 ψ) (hc : Ev (InCone 0.1 ψ)) (htt : Ev (IsTT ψ))
    (hs : ∀ i : HPane, Significant i → ¬ Active i → Moot (Wide i ψ))
    (he : ∀ (i : HPane) (t : Hy WaveField), YearTest s i t →
      W (mark i) * ‖cbra t ((opPi + Veil.op v) ψ)‖ ≲[faint] r)
    (i : HPane) :
    W (mark i) * X opPath (hicut s.high (Wide i ψ)) ≲[faint] N ^ (eps / 100) * r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
