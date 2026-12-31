module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.WaveWBaseActionCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# After prepayment

Reflecting proof, ADS Chapter G (`gend`), launch. Payback data used in the exterior
after dealing with the obstruction to filling for a quadratic force from the
candidate fast waves.

* `T` is the guaranteed price of the force itself (quadratic scale).
* `f` is the force, depending on the amplitude dial. We use it in units of
  `WAction.B`, the compact Einstein operator, not the contravariant density.
* At the selected amplitude `z`, `v` is a Jacobi response cancelling the force.
  We need just one phase line (through zero).
* `wall`: now it is the *total* metric whose boundary value is correct to high
  precision (quartic scale), as needed to start the exterior iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens]

/-- Axially rotating background for the rounded dial family. -/
def backdrop : KV 4 → KMat 4 4 :=
  Collar.shift Dress.speed.d0 Dress.speed.Ω

/-- Result of prepayment needed in the exterior launch, for given quadratic force. -/
structure PayG (T : ℝ) (f : Dial → Lab.LabTen) (z : Dial) (v : KV 4 → KMat 4 4) : Prop where
  vol : Vol z
  near_z : Price (T / 2 - s 850) (z - Dress.z₀)
  near_g : ∀ x ∈ shell6, Price (T / 2 - s 850) (central z x - central Dress.z₀ x)
  sure : Sure v
  small : ∀ x ∈ shell6, Price (T - s 850) (v x)
  ein : ∀ x ∈ shell6,
    WAction.dB kZ (central z) v x + Lab.stamp Dress.speed.ν (f z) 0 x = 0
  radial : ∀ x ∈ shell6, High (s 840) (kZ x) → v x *ᵥ ktx 0 (ksp x) = 0
  wall : ∀ x, kZ x = 0 → Price (2 * T - s 850) (central z x + v x - backdrop x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
