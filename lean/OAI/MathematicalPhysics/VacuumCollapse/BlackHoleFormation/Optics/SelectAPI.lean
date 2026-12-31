module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectScenario
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.SelectQuad

/-!
# The selection theorem
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter

/-- A rule responding to actual runs sufficiently near the prototype.
For such runs with the required smoothness we get the scenario. Additionally,
the thresholds are continuously differentiable in the steering parameter,
also continuously varying through order one for nets of runs with suitable
convergence. -/
structure Selector {N : ℕ} (solve : Run → Scenario) (good : Backdrop → Prop)
    (k : ℕ) (P : Prototype N) (u : Tilt N) (δ l : ℝ) (D : Set (V 3))
    (z z₂ : V 3) (r : ℝ) : Prop where
  tailored {R : Run} : R.Near k P u δ → R.Solo → (solve R).Tailored R l D good z z₂ r
  tends {ι : Type} {L : Filter ι} [L.IsCountablyGenerated] {R : ι → Run} {i₀ : ι} :
    pure i₀ ≤ L →
    (∀ᶠ i in L, (R i).Near k P u δ ∧ (R i).Solo) →
    RegularRun k L R (R i₀) →
    TendsCOn 1 L (fun i y => ((solve (R i)).B y, (solve (R i)).C y))
      (fun y => ((solve (R i₀)).B y, (solve (R i₀)).C y)) D

/-- Tune a prototype at a sufficiently fine scale for the template, then pick
a tilted disk in its parameter space. We select an amplitude interval `(l,1)`
and offer two addresses. We can realize the two-threshold picture, with all
birth and cloak addresses arbitrarily close to the offered ones respectively,
for *any* sufficiently close run with the smoothness requirement, simply by
using only a sufficiently small steering disk (we choose the run tolerance and
the disk radius based on requested accuracy).

The input regularity `k` for the exterior theorem is chosen from the exterior
regime request (before taking templates; also allowing a lower bound request
`k₀` from other parts of the proof).
-/
class SelectAPI : Prop where
  select (good : Backdrop → Prop) (k₀ : ℕ) :
    (∀ᶠ d in Backdrop.spinning, good d) →
    ∃ k ≥ k₀, ∀ (N : ℕ) (t : Template N), t.Valid →
    ∃ ε > 0, ∀ P : Prototype N, P.Approximates k t ε →
    ∃ (u : Tilt N) (l : ℝ) (z z₂ : V 3),
      u.Small ∧ l ∈ Ioo (-1) 1 ∧ rad z = 1 ∧ rad z₂ = 1 ∧
      ∀ r > 0, ∃ δ > 0, ∃ ρ ∈ Ioo 0 1, ∃ solve,
        Selector solve good k P u δ l (Metric.ball 0 ρ) z z₂ r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
