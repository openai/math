module

public import OAI.NumberTheory.BSD.C07.Profile.Raw
public import OAI.NumberTheory.BSD.C07.Separator.Factor

/-!
# Separator after coset removal
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.Masks

/-- Raw mask retains the separator estimate after demotion. Used together with
`M.Candidate R`. -/
def HereditarySep {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    {x : RDiag A pr} {V : PlaceEnv A pr}
    (M : Masks x ⊤) (R : Rot V ⊤) : Prop :=
  ∀ H : PhaseGroup, (∀ p e, (R.h p e : UQuat) ∈ H) →
    ∀ (q : UQuat) (G : PhaseGroup) (f : (⊤ : PhaseGroup) → G) (hf : Measurable f),
      (∀ γ, (f γ : UQuat) = q * (H.demote γ : UQuat) * q⁻¹) →
        (M.map f hf).Sep

end OAI.NumberTheory.BSD.Masks
