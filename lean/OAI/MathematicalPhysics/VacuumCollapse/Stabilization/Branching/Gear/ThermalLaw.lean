module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Thermal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear

/-!
# Sharp rates for reduced-equation transports

Contract for the Ha2.2–3 growth bound in a periodic chamber. This concerns
the *homogeneous* characteristic transport, at half order, and applies
whether or not our field is a solution.

Here `v` is minus one half the slope of the prescribed log conformal factor.
The metric linearization is allowed to grow at exactly this rate; auxiliary
waves can use rate −30.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Gear

open SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg EAlg.Reduced
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Periodic damping certificate. -/
def Dry (P : ℝ) (K : Set (V 3)) (u : Ground (Ten ℝ)) (p : Ground Param) : Prop :=
  ∃ e : Ground Energies, Function.Periodic e P ∧
    ∀ x, sp x ∈ K → ContDiffAt ℝ 1 e.uncurry x ∧
      Damped (p.uncurry x).1.1 (body (u.uncurry x))
        (C (p.uncurry x, j1 u.uncurry x)) (j1 e.uncurry x)

/-- Inputs for the thermal bound at principal rate `v`. -/
structure Primed (P : ℝ) (K : Set (V 3)) (u : Ground (Ten ℝ))
    (p : Ground Param) (v : ℝ) : Prop where
  period : Function.Periodic u P
  periodParam : Function.Periodic p P
  smooth (x : V 4) : sp x ∈ K → ContDiffAt ℝ 2 u.uncurry x
  cont (x : V 4) : sp x ∈ K → ContinuousAt p.uncurry x
  dell (x : V 4) : sp x ∈ K → (p.uncurry x).2.1.1 = tx (-2 * v) 0
  damped : Dry P K u p

class ThermalLaw : Prop where
  rated {P ν v : ℝ} {K : Set (V 3)} {u : Ground (Ten ℝ)} {p : Ground Param} :
    Primed P K u p v → Zephyr P ν (decode ∘ u.uncurry) K → ν ≤ 1 → -1 ≤ v → v ≤ 1 →
    Rated P K (decode ∘ u.uncurry)
      (Ground.curry fun x => form.lin (p.uncurry x, j2 u.uncurry x)) v ∧
    Rated P K (decode ∘ u.uncurry)
      (Ground.curry fun x => cw (p.uncurry x, j1 u.uncurry x)) (-30) ∧
    Rated P K (decode ∘ u.uncurry)
      (Ground.curry fun x => xw (p.uncurry x, j1 u.uncurry x)) (-30)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Gear
