module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Green.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Weather contour for the pinned spectral test

Always test (without border) on the outer circle. At full power also
test throughout the annulus, except that near the pole (when poles
are targeted) we switch to a bordered test.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

/-! ## Pinned exclusion outside the candidate pole disk -/

section
open SmoothBranching SmoothBranching.Stab
open SmoothBranching.Stab.Pole

/-- For `d=0` this gives full stability. -/
def Take.Shade [Tracks] {θ : Turf} (τ : Take θ) (d : ℕ) : Prop :=
  ∀ z : ℂ, Real.exp (-τ.γ * τ.P) ≤ ‖z‖ →
    (d ≠ 0 → sun τ.P / 8 ≤ ‖z - sun τ.P‖) →
    Green.Avoid (stGauge θ θ.floor) τ.A z

end

/-! ## Tests -/

open SmoothBranching SmoothBranching.Stab

open SmoothBranching.Ultra SmoothBranching.Stab.Pole

def Take.Pinning {θ : Turf} (τ : Take θ) (R : ℝ) {d : ℕ} (pot : Pot d)
    (z : ℂ) (border : Bool) : Prop :=
  pot.1 ∈ Set.Icc (0:ℝ) 1 ∧ ‖pot.2‖ ≤ 6 ∧
    ‖z‖ ∈ Set.Icc (Real.exp (-2*τ.γ*τ.P)) R ∧
    (pot.1 = 1 ∨ ‖z‖ = R) ∧
    match border with
    | true => d ≠ 0 ∧ pot.1 = 1 ∧ Window τ.P z
    | false => d ≠ 0 → sun τ.P/8 ≤ ‖z - sun τ.P‖

/-- Emitter choices for the duration of the laser construction. -/
class Pole.Lamp where
  source (e : Cal.Env) : Hy (Emitter e.n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
