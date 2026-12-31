module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# NI differential equations

Trajectories must be nearly internal; otherwise even `y'=0` has many solutions.
But even for NI one cannot assume uniqueness: `y'=n*y` can have nontrivial
solutions flat up to a time (on `[0,1]` take the class of `exp(n*(t-1))`).
We call the IVP *good* if solutions on all prefixes
exist and are unique.

The obstruction is super-polynomial growth. Our stability hypothesis on a
trajectory is that the *linearized* dynamics amplify at most polynomially.
Then smooth dependence works as usual; the proof uses qualitative bounds on
the fundamental solution rather than exponential Gronwall estimates.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section
namespace Flow

open Set Function

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- A trajectory: a nearly internal solution. -/
structure CTraj (v : 𝓡 → X → X) (y : 𝓡 → X) (I : Set 𝓡) : Prop where
  ni : NearlyInternalOn y I
  deriv : ∀ t ∈ I, HasDerivWithinAt y (v t (y t)) I t

/-- Flow from time `a` to `b`, meaningful on the domain of goodness. -/
def cflow (v : 𝓡 → X → X) (a b : 𝓡) (x : X) : X :=
  Classical.epsilon (fun z => ∃ y, CTraj v y (uIcc a b) ∧ y a = x ∧ y b = z)

/-- Existence and uniqueness on every oriented prefix. -/
structure GoodFlow (v : 𝓡 → X → X) (a b : 𝓡) (x : X) : Prop where
  exists_traj : ∃ y, CTraj v y (uIcc a b) ∧ y a = x
  unique : ∀ t ∈ uIcc a b, ∀ y, CTraj v y (uIcc a t) → y a = x → y t = cflow v a t x

/-- One-sided stability of a linear ODE on an oriented interval. -/
structure LinStable (A : 𝓡 → X → X) (a b : 𝓡) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  ni : NearlyInternalOn (uncurry A) (uIcc a b ×ˢ univ)
  linear : ∀ t ∈ uIcc a b, ∃ L : X →L[𝓡] X, A t = ⇑L
  bound : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc s b, ∀ y, CTraj A y (uIcc s t) → ‖y t‖ ≤ M * ‖y s‖

/-- The linearized field along `y`. -/
def clin (v : 𝓡 → X → X) (y : 𝓡 → X) (t : 𝓡) (d : X) : X :=
  fderiv 𝓡 (v t) (y t) d

omit [Model X X₀] in
theorem clin_eq_dirDerivWithin (v : 𝓡 → X → X) (x : 𝓡 → X) (t h) :
    clin v x t h = dirDerivWithin univ h (v t) (x t) := by
  rw [clin, dirDerivWithin, fderivWithin_univ]

/-- The stability condition for which the smooth flow theorem holds.
No smoothness included here (in use, assume `v` is `RegOn`). -/
def StableFlow (v : 𝓡 → X → X) (a b : 𝓡) (x : X) : Prop :=
  ∃ y, CTraj v y (uIcc a b) ∧ y a = x ∧ ∃ M, LinStable (clin v y) a b M

/-- Joint domain of stability. -/
def stableDom (v : 𝓡 → X → X) (I : Set 𝓡) : Set (𝓡 × 𝓡 × X) :=
  {q | q.1 ∈ I ∧ q.2.1 ∈ I ∧ StableFlow v q.1 q.2.1 q.2.2}

end Flow

end

end OAI.Analysis.AsymptoticField
