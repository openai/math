module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndHeadline
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Headline

/-!
# Observables in the reflecting problem

Interpret the tidal focusing and first-light observation conclusions
in a visible reflecting collapse, using wall angles and cylinder clock.
See “Smooth branching and radiation at the anti-de Sitter boundary”
(discussion just after the visible collapse theorem).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Runaway

set_option autoImplicit false
@[expose] public section

noncomputable section

open Set
open scoped Matrix

variable {X : Universe} (r : Runaway X)

/-- Listen at angle θ; we consider all possible reception times in the
marked cylinder domain of the greatest reflecting development. Listener
velocity is per unit clock, which is simply cylinder time. We use a wall
parametrization which includes the deadline. -/
def listen (θ : sph 2) : Obs.Listener X.M :=
  letI : Nonempty X.M := ⟨X.σ 0⟩
  let f := X.W.param r.D
  { pt := fun t => f (t, θ)
    vel := fun t => jac cyl X.M f (t, θ) *ᵥ Pi.single 0 1
    clock := id
    window := {t | (t, θ) ∈ X.dom}
    stop := r.d θ }

/-- Jacobi and reception conclusions for the given parameters. -/
def WithWatch (f : Firmware) (s : Script) (w : Obs.Dials) : Prop :=
  Obs.Conclusion f s w X.g X.phys X.h X.U r.H r.listen (r.a false) r.γ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Runaway
