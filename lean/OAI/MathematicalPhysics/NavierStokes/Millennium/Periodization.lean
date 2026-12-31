module

public import OAI.MathematicalPhysics.NavierStokes.Millennium.PeriodizationFormulation
import OAI.MathematicalPhysics.NavierStokes.Millennium.PeriodizationBridge
import OAI.MathematicalPhysics.NavierStokes.Millennium.ClassicalSolution
import OAI.MathematicalPhysics.NavierStokes.Periodization.LargeTori
import OAI.MathematicalPhysics.NavierStokes.ClassicalBreakdown.Application
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.PotentialTheory.Kernels

/-!
# Classical blowup of exact periodizations

This statement uses Euclidean differential operators and a sum over
integer triples. The compact datum is the jump-stable center furnished
by `Periodization.blowup_on_large_tori`.
-/

open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

public section

namespace OAI.MathematicalPhysics.NavierStokes.Millennium

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)

/-- One compact whole-space counterexample works for every sufficiently
large cubic period L. Its periodization agrees with it on the entire
central cell. The deadline M and the speed constant b are fixed before
choosing L. -/
theorem blowup_of_cubic_periodizations (ν : ℝ) (hν : 0 < ν) :
    ∃ a : ℝ^3 → ℝ^3, InitialVelocityCondition a ∧ HasCompactSupport a ∧
      (¬ ∃ v p, NavierStokesExistenceAndSmoothnessRn ν a 0 v p) ∧
      ∃ R > 0, (∀ x, R < ‖x‖ → a x = 0) ∧ ∃ M > 0, ∃ b > 0, ∀ L ≥ 4 * R,
        (∀ x, HasSum (fun n => a (x - periodVector L n)) (cubicPeriodization L a x)) ∧
        (∀ x, (∀ i, |x i| ≤ L / 2) → cubicPeriodization L a x = a x) ∧
        ClassicalPeriodicBlowup ν L M b (cubicPeriodization L a) := by
  obtain ⟨b, hb, data⟩ := Periodization.blowup_on_large_tori ν hν
  obtain ⟨a, center, R, hR, off, M, hM, blow⟩ := data 0
  refine ⟨a, initial_of_smooth center.smooth center.solenoidal, center.compact, ?_,
    R, hR, off, M, hM, b, hb, fun L large => ?_⟩
  · obtain ⟨_, _, ball, _⟩ := center.balls
    rintro ⟨v, p, sol⟩
    exact ClassicalBreakdown.excludes_of_stable hν center.solenoidal center.smooth
      center.compact ball ⟨_, _, sol.toSolvesClassically⟩
  · have hL := lt_of_lt_of_le (by positivity) large
    have h := blow L large
    refine ⟨fun x => cubicPeriodization_hasSum hL (h.hasSum x),
      fun _ => cubicPeriodization_cell hR off large, ?_⟩
    rw [cubicPeriodization_eq hL]
    exact classical_periodic_blowup hν hL h.toPeriodicBlowup

end OAI.MathematicalPhysics.NavierStokes.Millennium
