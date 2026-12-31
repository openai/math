module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Defs

/-!
# Pulse-energy bookkeeping
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ComplexConjugate ContDiff
open Filter
open scoped Topology

/-- Energy per solid angle accumulated between cuts 0 and 1. -/
def energy (L : Tilt) (H : Beam) (u : Q) : ℝ :=
  ∫ v in 0..1, flux L H (v,u)

/-- Change of charges under the AP stretch by factor `r`. -/
def Bill.stretch (r : ℝ) (b : Bill) : Bill :=
  (r^2 * b.mass, r * b.third, b.fourth)

/-- Interpolated normalized change of the third charge.
The change being `e^3 * (a+e*b)` for coefficients independent of
`e`, we can define the normalized change also at `e=0` with no
division, by using stretch factors ±1. -/
def shortThird (e : ℝ) (L : Tilt) (H : Beam) (b : Q → Bill) : Beam := fun p =>
  let x := (pay 1 L H 0 b p).third
  let y := (pay (-1) L (-H) 0 (fun u => (b u).stretch (-1)) p).third
  (1+(e:ℂ))/2 * x + ((e:ℂ)-1)/2 * y - (b p.2).third

def Sky.stretch (r v₀ : ℝ) (p : Sky) : Sky :=
  (v₀ + r^2 * p.1, p.2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
