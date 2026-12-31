module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Base
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Damping and expansion stability

`Guard` packages stability conditions on an expanding chamber in Ha:
a damping certificate, mild frequency growth and stability (absence
of nonzero homogeneous bounded past evolutions at a finite level).
It is always used with further hypotheses, like regularity of the
reference field and geometric admissibility.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Ha

open Set Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground
open scoped Matrix.Norms.Elementwise

local notation "G" => Ten ℝ

/-- Damping certificate with periodic energy witnesses. -/
def Scene.Damped (s : Scene) (P : ℝ) (u : Ground G) (K : Set (V 3)) : Prop :=
  ∃ e : V 4 → Reduced.Energies, Function.Periodic e (tx P 0) ∧
    ContDiff ℝ 1 e ∧
    ∀ z, sp z ∈ K →
      Reduced.Damped ((s.env u).uncurry z).1.1 (Reduced.body (u.uncurry z))
        ((s.C u).uncurry z) (WJ.j1 e z)

structure Guard (θ : Turf) (east : Setup) (ξ : Slots ℝ) (r : ℝ) (v : Ground G) (P : ℝ) :
    Prop where
  damped : (east.expand ξ).Damped P v (ke r)
  zephyr : ∃ ν < (1.001 : ℝ) / θ.S, Gear.Zephyr P ν (met v) (ke r)
  zero : ∀ w, (Wave 32 (Iic 0)).mem w →
    w.Class 2 (Iic 0) → (shopE r).FitsOn (Iic 0) w →
    (∀ t ≤ 0, ∀ x ∈ ke r, (east.expand ξ).dF v w t x = 0) →
    ∀ t ≤ 0, w t = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
