module

public import OAI.NumberTheory.BSD.C07.Separator.Hereditary
public import OAI.NumberTheory.BSD.C07.Separator.Feeds
public import OAI.NumberTheory.BSD.C03.Slope.Conv

/-!
# Trial separator lemma
-/

public section

namespace OAI.NumberTheory.BSD.Masks

class SeparatorAPI : Prop where
  separator {A : AC} [A.Tensor] [A.Ambient] {pr : Set Nat.Primes}
    {x : RDiag A pr} {V : PlaceEnv A pr}
    {M : Masks x ⊤} {R : Rot V ⊤}
    (h : M.Raw R) (hx : x.Full V) (hr : 0 < x.rho)
    (hf : M.Feeds) :
    M.Candidate R ∧ M.HereditarySep R

namespace Raw
export SeparatorAPI (separator)
end Raw

end OAI.NumberTheory.BSD.Masks
