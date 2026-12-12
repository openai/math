module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Certificates

/-!
# Postcondition of a job: peel
-/

@[expose] public section
open NumberField OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job

variable {K : Type} [Field K] {p : Params} {γ : 𝓞 K} {E : Type}

/-- Peel postcondition: in any context having the stated holdings of the pads (we will use the
context after adding low residue copies), the output of the job is known to the target profile.
This is for residue-class values at any depth. -/
def Peel (j : Job p γ E) (T : View Plane E) (r : E → 𝓞 K) : Prop :=
  ∀ (N : ℕ) [Fact (Nat.Prime p.q)] (red : 𝓞 K →+* ZMod (p.q ^ N)) (U : View Plane E),
    T.center ≤ U.center →
    (∀ i, U.center.Holds !₂[p.V, 0] (j.pad i)) →
    U.Knows p.q (red ∘ r) (fun P => max (P 0) 0)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Job
