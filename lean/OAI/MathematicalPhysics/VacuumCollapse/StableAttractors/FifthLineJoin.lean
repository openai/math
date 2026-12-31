module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Defs

/-!
# Thin splicing of waves

Join the short-field and long-flight waves at their matching slice. Use a
transition entirely before the slice, much shorter than the smallest field
variation scale. This avoids using any quantitative unique continuation
or energy estimate: negligible Cauchy mismatch and negligible residual
mismatch imply negligible field mismatch in the transition by a simple
sup estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Wave

variable {ι : Type} [Fintype ι]

/-- Overlap hypotheses localized at one slice point. -/
structure Window (K : Scale) (o : ℋ (X 4)) (L : ℋ (LinearEq ι))
    (f g : ℋ (X 4 → ι → ℝ)) : Prop where
  coeff : ∀ x : ℋ (X 4), K.Bd (-1) (x - o) → Ev (x 0 ≤ o 0) → K.Bd 1 (L x)
  cap : ∃ a : ℝ, ∀ x : ℋ (X 4), K.Bd (-1) (x - o) → Ev (x 0 ≤ o 0) →
    K.Sym 1 a f x ∧ K.Sym 1 a g x
  residual : ∀ x : ℋ (X 4), K.Bd (-1) (x - o) → Ev (x 0 ≤ o 0) →
    K.Negl ((pds [0, 0] f x - (L x).acc f x) - (pds [0, 0] g x - (L x).acc g x))
  data : ∀ x : ℋ (X 4), K.Bd (-1) (x - o) → Ev (x 0 = o 0) →
    K.Negl (f x - g x) ∧ K.Negl (pd 0 f x - pd 0 g x)

end Wave

namespace Scale

variable (K : Scale)

def joinCut [Cur] (t s : ℝ) : ℝ := Real.smoothTransition (2 + (s - t) * K.val ^ 4)

/-- Splice at a slice, with transition to its past. -/
def join [Cur] {E : Type} [AddGroup E] [SMul ℝ E]
    (t : ℝ) (f g : X 4 → E) (x : X 4) : E :=
  f x + K.joinCut t (x 0) • (g x - f x)

end Scale

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
