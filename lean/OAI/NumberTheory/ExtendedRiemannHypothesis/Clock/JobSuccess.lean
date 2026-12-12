module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobTag
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobPeel
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Defs

/-!
# Job theorem (interface)

The central interface internal to Clock. Over a given number field there is a fixed lower bound
on a slack parameter `B` sufficient for constructing a job. The job is the main unit of the
construction and processes one bit from one packet in one lane.

The construction incurs a small birth error: see `Params.tol`. The conclusion includes two
properties which must hold for one and the same construction: a computation in any algebraic
tag test (`Tag`) and a knowledge statement (`Peel`). And these properties must persist in the
sense of `Birth.Can`.
-/

@[expose] public section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Birth
variable {K : Type} [Field K] [NumberField K]

/-- Full job postcondition. -/
structure Job.Success {p : Params} {γ : 𝓞 K} {E : Type}
    (j : Job p γ E) (T : View Plane E) (η : ℝ) (r : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (r e) (Job.widthGoal p η)
  tag : j.Tag T r
  peel : j.Peel T r

variable (K)

/-- One-instance job theorem. -/
def JobConclusion (p : Params) : Prop :=
  ∀ (γ : 𝓞 K) (η : ℝ), 0 ≤ η → η ≤ (p.B : ℝ) ^ 402 →
    ∀ (S : State) (j : Job p γ S.E), j.Held S.view → j.Small η →
      Can S p.tol (fun T f => (j.comap f).Success T.view η)

/-- Job theorem. -/
def JobThm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ b : ℕ, ∀ p : Params,
    b ≤ p.B → JobConclusion K p

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
