module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Restricted
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Service

/-!
# Restricted torsion of projected Bloch

Here S is guarded and the Bloch extension of A is an entry. `center`
specifies τ as the torsion at zero, restricted using the lifted
projector on the **ambient** pair for Bloch, in the sense of
`Restricted`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
open Abelian

def Pantry.center (X : Machine) (P : Pantry X.M) (S : Finset Nat.Primes)
    (A : Points ℚ) (ha : A.IsAV) (b : A.Coeff) (τ : ℝ) : Prop :=
  ∃ (hs : Guard S) (he : P.ready S _ (P.bloch_valid A ha)),
    let U := X.plant S hs
    let G := P.tag S _ (P.bloch_valid A ha) he
    Restricted (U.ambient G) (U.lane G G
      (P.action _ (P.bloch_valid A ha) (P.lift A ha b))) τ

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
