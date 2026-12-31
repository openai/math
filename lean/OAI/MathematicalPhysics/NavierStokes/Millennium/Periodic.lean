module

public import OAI.MathematicalPhysics.NavierStokes.Millennium.PeriodicFormulation
public import OAI.MathematicalPhysics.NavierStokes.Millennium.Periodization
import OAI.MathematicalPhysics.NavierStokes.Millennium.PeriodicSolution
import OAI.MathematicalPhysics.NavierStokes.Periodization.LargeTori

/-!
# A counterexample to Formal Conjectures Navier–Stokes option (B)

Evolve the exact sum of translates on a sufficiently large torus.
Parabolic scaling then gives a unit-periodic counterexample at the
same viscosity.
-/

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

/-- For each positive viscosity, some smooth divergence-free unit-periodic datum
admits no global smooth unforced periodic solution. -/
public theorem counterexample_to_existence_and_smoothness_periodic (ν : ℝ) (hν : ν > 0) :
    ∃ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      InitialVelocityConditionPeriodic u₀ ∧
        ¬ ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic ν u₀ 0 v p := by
  obtain ⟨_, _, blow⟩ := Periodization.blowup_on_large_tori ν hν
  obtain ⟨_, _, _, hR, _, _, _, h⟩ := blow 0
  have result := (h _ le_rfl).toPeriodicBlowup
  exact ⟨_, unit_periodic_counterexample hν (by positivity) result⟩

end OAI.MathematicalPhysics.NavierStokes.Millennium
