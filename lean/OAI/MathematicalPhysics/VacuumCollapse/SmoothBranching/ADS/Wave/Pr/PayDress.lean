module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WBaseSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# The family used in prepayment

Part of the reflecting proof (ADS chapters I-price, G-end).

We use screened fillings at a rounded station and its perturbations. This file
describes one interface to them for the prepayment step: we use the canonical
family `g` varying just the satellite amplitudes. This lets us pay the price
of the WKB waves *before* constructing the smooth exterior.

The geometric properties and the defining equations are separate; here just
the vocabulary for the family, its domain and angular widths, and the timing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Timing of the station.

`speed` is the actual speed. `D` counts **half** cycles, each of lab-time length
`π`. It's even. Both the rotation and phase translations close up exactly at `D`.
-/
structure Timing (speed : Speed) (D : K) : Prop where
  even : IntK (D / 2)
  pos : 0 < D
  price : ExactPrice (-((s 800 : ℝ) * (s 220 : ℝ))) D
  phase (i : Site) (c' : Clr) : IntK (D / 2 * speed.ν i c')
  axial (j : Fin 3) : j ≠ 2 → speed.Ω j = 0
  angle : IntK (D / 2 * speed.Ω 2)

/-- Satellite amplitudes (signed). Includes unused knobs even at sites
without satellites. -/
abbrev Dial := Site → K

/-- Relation between phases for two settings of the amplitude knobs.
The satellite color index is always 0. For admissible dials, `Twist φ z z'`
will imply that on the physical domain the metric
at `z'` and phase `θ` agrees with that at `z` and `θ + φ`. -/
structure Twist (φ : Phase) (z z' : Dial) : Prop where
  other (i : Site) (c' : Clr) : c' ≠ 0 → φ i c' = 0
  sat (i : Site) :
    (z i = 0 ∧ z' i = 0) ∨
    (φ i 0 = 0 ∧ z' i = z i) ∨
    (φ i 0 = K.pi ∧ z' i = -z i)

/-- Data singled out from the rounded station solution.
The names are `Dress.z₀`, etc. -/
class Dress where
  /-- Amplitudes at the stationary solution. -/
  z₀ : Dial
  /-- Nominal angular width exponent (bandwidth ∼ `d ^ (-width i)`). -/
  width : Site → ℝ
  /-- Lab compactified metric, at dial `z`, phase `θ`. -/
  g : Dial → Lab.TField (Matrix (Fin 4) (Fin 4) K)
  /-- Sampling speed (including the physical scaling factor M/π). -/
  speed : Speed
  /-- Number of half cycles. -/
  D : K

variable [Dress]

/-- Admissible dials (domain of the family). -/
structure Vol (z : Dial) : Prop where
  lifts : Lifts z
  near : Price (s 831 : ℝ) (z - Dress.z₀)

/-- Analytic motion of the dial in this domain. -/
structure FullLine (z : K → Dial) : Prop where
  arc : Arc z
  vol (t : K) (ht : t ∈ delta) : Vol (z t)

/-- Widths usable for this dial. -/
structure DialTier (r : ℝ) (z : Dial) : Prop where
  lo : 1 + 3 * a₁ / 5 ≤ r
  hi : r ≤ 1 + a₁
  zero (i : Site) : r < Dress.width i → z i = 0

/-- The basic properties of these data. -/
class DressBasic : Prop where
  timing : Timing Dress.speed Dress.D
  vol : Vol Dress.z₀
  tier : DialTier (1 + 3 * a₁ / 5) Dress.z₀
  width (i : Site) : Dress.width i ≤ 1 + a₁

/-- Every dial can use the top width. -/
theorem DialTier.top [DressBasic] (z : Dial) : DialTier (1 + a₁) z :=
  ⟨DressBasic.tier.hi, le_rfl,
    fun i hi => False.elim ((DressBasic.width i).not_gt hi)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
