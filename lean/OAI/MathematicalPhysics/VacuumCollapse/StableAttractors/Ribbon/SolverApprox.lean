module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Fields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverIter

-- internal

/-!
# Approximate ribbon fields
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

public noncomputable section

/-- Finite-step approximants of the inner lemma.

Internal, depending only on the tube data and span (not on `R`, plot,
or terminal time). For admissible plots they exhibit a geometric convergence
rate through all the derivatives being measured. -/
def approx (n : ℕ) (s : Span) (g : Tube) (b : Incoming) : Fields := /-impl-/
  (Inner.iterate s g b n).toFields

@[expose] def Span.err (s : Span) (n : ℕ) : ℝ :=
  (s.R0 ^ (-0.01 : ℝ)) ^ n

namespace Test

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  (T : Test ι)

/-- A realization of the limit.

Through squarefree derivatives in parameters at the test point.
Stable under restriction to coordinate slices. The estimates themselves
give uniqueness up to negligible differences. Exact phase periodicity
and zero mean can also be kept. -/
structure Graph (p : ℋ P) (g : ℋ (P → Tube)) (b : ℋ (P → Incoming))
    (Q : ℋ (P → Fields)) : Prop where
  per : Ev (∀ v, Cyc.Per (Q v).h)
  mean : Ev (∀ v, Cyc.mean (Q v).h = 0)
  close (n : ℕ) : T.Bounds p (fun v => Q v - approx n T.s (g v) (b v)) (T.s.err n)

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
