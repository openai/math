module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Morse maximum
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

/-- Unique, nondegenerate maximum of a function restricted to the unit sphere.
Used with functions `C²` in a neighborhood of that sphere. -/
structure Peak (f : V 3 → ℝ) (n : V 3) : Prop where
  unit : rad n = 1
  strict : ∀ m, rad m = 1 → m ≠ n → f m < f n
  nondeg : ∃ (i : Bool) (q : V 2), sph.param i q = n ∧
    Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ sph.param i)) q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
