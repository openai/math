module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EqJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.SphereCap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.Basic

/-!
## Messages

Coordinates for extra controls: Taylor coefficients of price and angular
velocity requests at the two poles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped Matrix.Norms.Elementwise

def Toll.readCap (g : Bichar.Met) (t R : ℝ) (p : Bool) (x : V 2) : ℝ × ℝ × V 2 :=
  let v := Toll.read g t R (Toll.capP p x)
  (v.1, v.2.1, Toll.row v.2.2)

abbrev jetSlots (n : ℕ) := Taylor.through (Fin 2) n

abbrev Message (n : ℕ) := Bool → (jetSlots n → ℝ) × (jetSlots n → V 2)

lemma Toll.unpack_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} (x : V 2) : Taylor.unpack (0 : jetSlots j → E) x = 0 := by
  simp [Taylor.unpack]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
