module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransport

/-!
# Half-transport bounds

See Ha2. `Thermal` asks for a **sharp** uniform growth bound on segments
in the chamber. We will primarily need the consequent bounds on trapped
rays. Given one-way rims (Zephyr), the condition on segments in the
strict interior suffices: trapped rays are strictly interior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar Set WJ
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Normalized wave coefficient. -/
def symbol (g : Mat 4 4) : Mat 4 4 := (-(g⁻¹) 0 0)⁻¹ • g⁻¹

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Segment growth at rate `v`. -/
def Thermal (K : Set (V 3)) (l : Ground (LC I ℝ)) (v : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s t e, s ≤ t → Through (LC.met l.uncurry) (sp ⁻¹' interior K) s e t →
    ‖LC.transportHalf l.uncurry s e t‖ ≤ C * Real.exp (v * (t - s))

/-- Half-transport rate guarantee. -/
structure Rated (P : ℝ) (K : Set (V 3)) (g : Met)
    (l : Ground (LC I ℝ)) (v : ℝ) : Prop where
  principal (x : V 4) : sp x ∈ K → (l.uncurry x).a = symbol (g x)
  period : Function.Periodic l P
  thermal : Thermal K l v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
