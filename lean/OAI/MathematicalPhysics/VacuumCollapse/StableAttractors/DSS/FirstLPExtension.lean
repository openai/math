module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPTemper
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Basic

/-!
# Everywhere linear extensions of low and band passes

Handy e.g. for preserving polynomial dependence even on bad inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Agrees with `low` under the hypotheses of `loPass_eq`. -/
def loPass (p : ℝ) : (X d → E) →ₗ[ℝ] (X d → E) :=
  Classical.epsilon fun T : (X d → E) →ₗ[ℝ] (X d → E) =>
    ∀ {k s}, Ready d 0 s → ∀ f, Has k s f → T f = low p f

/-- Agrees with `dy` under the hypotheses of `dyPass_eq`. -/
def dyPass (j : ℕ) : (X d → E) →ₗ[ℝ] (X d → E) :=
  Classical.epsilon fun T : (X d → E) →ₗ[ℝ] (X d → E) =>
    ∀ {k s}, Ready d 0 s → ∀ f, Has k s f → T f = dy j f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
