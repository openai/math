module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress

/-!
# Escape lemma specialized to the principal part of wave equations
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

class WaveEscapeAPI : Prop where
  escapeFor {R : Region} {g : V 4 → Mat 4 4} {d : V 4 → ℝ}
    (cg : ContinuousOn g R.K) (pg : Function.Periodic g R.step)
    (hg : ∀ x ∈ R.K, GoodWave (g x))
    (cd : Continuous d) (pd : Function.Periodic d R.step)
    (att : AttractsTo R (fun x => (waveCone (g x)).causal) d) :
    EscapeFor R (fun x => (waveCone (g x)).causal) d

theorem WaveEscapeAPI.escape [WaveEscapeAPI]
    {R : Region} {g : V 4 → Mat 4 4} {γ : ℝ → V 4}
    (cg : ContinuousOn g R.K) (pg : Function.Periodic g R.step)
    (hg : ∀ x ∈ R.K, GoodWave (g x))
    (cγ : Continuous γ) (pγ : ∀ t, γ (t + R.period) = γ t + R.step)
    (att : Attracts R (fun x => (waveCone (g x)).causal) γ) :
    Escape R (fun x => (waveCone (g x)).causal) γ := by
  apply WaveEscapeAPI.escapeFor cg pg hg _ _ att
  · fun_prop
  · intro x
    simp [Region.step, pγ]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
