module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.StowSeed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Launch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Smooth

-- internal

/-!
# Nonlinear attraction from a seed
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Seed

set_option autoImplicit false

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ} {W D : Set (X 4)}

/-- Local attraction from a candidate seed. The seed itself need not
have an exterior attracting equation. We may change its exterior here.
We preserve the *interior* metric on the cylinder, but may change it in
the margin. -/
theorem stable_inner (seed : Seed p h q M J κ δ W D) (size : Size M J κ) :
    ∃ m : Model, m.L = p.L ∧ m.c = p.c ∧ m.scl = p.scl ∧
      Set.EqOn (m.g .inner) (p.metric .inner) (tube 1) ∧
      LocalModel m q M J κ δ ∧ Stable m M J := /-impl-/ by
  obtain ⟨_, c⟩ := seed.to_capped size
  obtain ⟨u, hu⟩ := seed.in_ready size
  obtain ⟨p', h', period, growth, scale, metric, r⟩ :=
    c.ready ⟨hu.agree, hu.ready⟩
  exact ⟨p'.model h', period, growth, scale, metric, r.local_result⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Seed
