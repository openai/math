module

public import OAI.MathematicalPhysics.NavierStokes.Millennium.Formulation
import OAI.MathematicalPhysics.NavierStokes.Millennium.ClassicalSolution
import OAI.MathematicalPhysics.NavierStokes.ClassicalBreakdown.UnforcedBreakdown
import OAI.Analysis.VectorCalculus.Intrinsic

/-!
# Counterexample to global smooth existence on ℝ³

The compactly supported datum furnished by `ClassicalBreakdown.unforced_breakdown`
satisfies the initial conditions in (A). A global velocity and pressure as in (A)
would give a classical solution, contradicting breakdown for this datum.
-/

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

public section

/-- For each positive viscosity, some smooth, rapidly decreasing, divergence-free
initial velocity admits no smooth global unforced solution with bounded energy. -/
theorem counterexample_to_existence_and_smoothness_R3 (ν : ℝ) (hν : 0 < ν) :
    ∃ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      InitialVelocityConditionDecay u₀ ∧
        ¬ ∃ v p, NavierStokesExistenceAndSmoothnessRn ν u₀ 0 v p := by
  obtain ⟨u₀, hs, hc, _, hdiv, hbreak⟩ := ClassicalBreakdown.unforced_breakdown ν hν
  have hdata : InitialVelocityCondition u₀ :=
    { smooth := hs
      div_free := by
        intro x
        rw [divergence, ← Analysis.VectorCalculus.coordDivergence_eq_trace]
        exact hdiv x }
  refine ⟨u₀, hdata.of_compactSupport hc, ?_⟩
  rintro ⟨v, p, h⟩
  exact hbreak ⟨flip v, flip p, h.toSolvesClassically⟩

end

end OAI.MathematicalPhysics.NavierStokes.Millennium
