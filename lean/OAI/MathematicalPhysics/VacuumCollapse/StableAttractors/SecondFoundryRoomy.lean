module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitGeometry

/-!
# Flight tube margins for installation (Foundry.3 / Kit.2)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Passage

/-- Thresholds for taking a sufficiently long repeat after picking the tube. -/
structure Passage.Long (d : Design) (v : Rates) (L : ℝ) : Prop where
  time : 1000 * (d.B + d.τ + 1) < L
  fast : 1000 / v.κ < L
  slow : ∀ i, d.B ^ 100 < Real.exp (v.b i * L / 100)

namespace Station

variable {c : Source.Config}

/-- Flight tube with extra properties: echo clearances, print shot,
print-point curvature witness and FIR clearance. -/
structure Roomy (S : Station c) (d : Design) : Prop where
  long : Passage.Long d S.v S.L
  periodic : d.district.Periodic S.L
  tube : Tube c.count S.G S.H S.zoom d
  wide : Tube c.count S.wide S.H S.wideZoom d
  print : ∃ p w, Print (S.G .inner) S.zoom d p w ∧ Print (S.wide .inner) S.wideZoom d p w
  window : ∀ t, |t - d.time| ≤ d.τ → t ∈ Set.Ioo 0 (S.L - 1)
  witness : ∀ t, |t - d.time| ≤ d.τ →
    HasWitness (phys ell S.G .inner) (S.orbit.ray t)
  channels : ∃ r > 0,
    (S.par .inner).Channels ⊤ {x | 2 * d.near < dist x (S.orbit.ray (x 0))} r

/-- A simple test locus designed to contain the relevant parts of the regular
flights (including ruling rays), short print flights, and the source axis.
We keep the amplitude sensor away from it. It's described in source-aligned
coordinates: a wedge test using an auxiliary scale (no paths needed), or
a cone. -/
def Shallow (S : Station c) (d : Design) (x : X 4) : Prop :=
  let q := X.tail (S.orbit.psi x) - focus
  (∃ e : ℝ, 0 < e ∧
    let r := Wedge.dil S.v e⁻¹ q
    d.B⁻¹ ≤ ‖r‖ ∧ ‖r‖ ≤ d.B ∧ (e ≤ d.B⁻¹ → d.B⁻¹ ≤ ‖X.tail r‖)) ∨
  ‖X.tail q‖ ≤ d.B * |q 0|

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
