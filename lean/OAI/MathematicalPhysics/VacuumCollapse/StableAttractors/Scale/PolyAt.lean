module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Polynomially smooth maps

Local smoothness and polynomial bounds on a monad at scale K, i.e. at
points differing by a K-negligible quantity. Operations.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

variable {E F : ℋ (Type*)}
  [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
  [∀ [Cur], NormedAddCommGroup F] [∀ [Cur], NormedSpace ℝ F]

/-- At each y on the monad of x: for each finite order ≤ n, eventually
smooth to that order, with moderate iterated derivative (includes order
zero). -/
def PolyAt (K : Scale) (n : ℕ∞) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  ∀ y : ℋ E, K.Negl (y - x) → ∀ m : ℕ, (m : ℕ∞) ≤ n →
    Ev (ContDiffAt ℝ m f y) ∧ K.Modt (iteratedFDeriv ℝ m f y)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
