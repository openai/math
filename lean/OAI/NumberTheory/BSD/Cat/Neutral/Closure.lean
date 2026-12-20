module

public import OAI.NumberTheory.BSD.C03.Tensor

/-!
# Tensor closure condition for neutral bundles
-/

@[expose] public section

namespace OAI.NumberTheory.BSD.AC

class Ntensor (A : AC) [A.Tensor] : Prop where
  tens {B D : A.Bundle} : B.Neutral → D.Neutral → (B ⊗ᵦ D).Neutral

theorem Bundle.Neutral.tens {A : AC} [A.Tensor] [A.Ntensor] {B D : A.Bundle}
    (h : B.Neutral) (k : D.Neutral) : (B ⊗ᵦ D).Neutral :=
  Ntensor.tens h k

end OAI.NumberTheory.BSD.AC
