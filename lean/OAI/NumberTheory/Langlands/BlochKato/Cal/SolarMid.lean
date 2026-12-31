module

public import Mathlib.Basic.Real.Basic

/-!
# Metric midpoint certificates for the local solar calculus

Three closed linear inequalities that survive localization, replication and Stone-law
limits exactly as they are. Variables x,y,p,z (not typed here) signify probes.
`dxy` etc. are **squared** distances of corresponding points at solar time t
(unnormalized, including the `t^2` factor). `dxy₂` is at time 2t.
`k` is squared speed of one heated test and `jx` etc. are its J increments on probes,
concave sign, normalized by an arbitrary additive constant.

See SolarMidCAT for justification and consequences.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

/-- Small heated test inequality between x and y. -/
def SolarLip (t k jx jy dxy : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → 2*t*(jy-jx) ≤ s*dxy + (s⁻¹+1)*k

/-- Approximate midpoint concavity of J. -/
def SolarMid (t k jx jy jp dxy dxp dyp dxy₂ : ℝ) : Prop :=
  t*(jx+jy-2*jp) ≤ 2*k + ((dxp+dyp)/2-dxy/4) + (dxy₂/4-dxy)

/-- Metric comparison against spectator z for approximate midpoint p. -/
def SolarQuad (dxy dxp dyp dxz dyz dpz : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s →
    dpz ≤ (1+s)*((dxz+dyz)/2-dxy/4) + (1+s⁻¹)*((dxp+dyp)/2-dxy/4)

end OAI.NumberTheory.Langlands.BlochKato.Cal
