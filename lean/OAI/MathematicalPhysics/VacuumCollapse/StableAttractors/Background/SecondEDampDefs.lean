module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondEGood

/-!
# Damping norm selection

A single pair of norms on each cylinder is fixed using strict damping for
the background itself. On good backgrounds (configuration ready), this
choice works robustly, i.e. gives `Cool`; see `Good.cool` in `Second.E.Damp`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background

set_option autoImplicit false

public section
noncomputable section

open Cyl ER

/-- A choice of damping norms, depending only on background. -/
@[expose] def dampNorm (b : Background) (s : Side) : X 4 → Norms :=
  Classical.epsilon fun n => COn ⊤ n (tube 1) ∧ Periodic n b.L ∧
    ∀ x ∈ tube 1, (b.frozen s).Damped (b.g s) n x

/-- Properties, including robust reuse in perturbations. -/
structure Cool (b : Background) (L : ℝ) (n : Side → X 4 → Norms) : Prop where
  smooth (s : Side) : COn ⊤ (n s) (tube 1)
  periodic (s : Side) : Periodic (n s) L
  damp (s : Side) : ∀ x ∈ tube 1, (b.frozen s).Damped (b.g s) (n s) x
  robust : ∃ ε > (0 : ℝ), ∀ (s : Side), ∀ x ∈ tube 1, ∀ g a c,
    dist g (b.g s x) ≤ ε →
    dist a ((b.frozen s).a x) ≤ ε →
    dist c ((b.frozen s).C (b.g s) x) ≤ ε →
    Strict g a c (n s x) (grad4 (n s) x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background
