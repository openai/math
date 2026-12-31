module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBArmor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Forcing to gauge estimate around an armored shrinking station

Near the station but without requiring stationarity of the perturbed
field. This is an all-time corollary of a long-window estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha

set_option autoImplicit false

@[expose] public section

open scoped VacuumCollapse.Extensions.Matrix
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

class KickAPI : Prop where
  stationary {θ : Turf} {west : Setup} {v k P}
      (ok : θ.Valid) (hall : HallI west v k P) (armor : ArmorI θ west v P)
      (high : 4000000 ≤ k) (smooth : west.Smooth ⊤) (period : 1 ≤ P) :
    ∃ δ > 0, ∃ B > 0, ∀ u, Profile 500000 u →
      (∀ z, jnorm 500000 (u.uncurry - v.uncurry) z ≤ δ) →
      ∀ ε, 0 ≤ ε →
      (∀ z, sp z ∈ ki → jnorm 201 (west.shrink.F u).uncurry z ≤ ε) →
      ∀ t x, x ∈ ki → ‖west.shrink.C u t x‖ ≤ B * ε
  env {west : Setup} {v k P} (hall : HallI west v k P)
      (high : 4000000 ≤ k) (smooth : west.Smooth ⊤) (period : 1 ≤ P) (j : ℕ) :
    ∃ δ > 0, ∃ B > 0, ∀ u, Profile 500000 u →
      (∀ z, jnorm 500000 (u.uncurry - v.uncurry) z ≤ δ) →
      ∀ z, jnorm j (west.shrink.env u).uncurry z ≤ B

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha
