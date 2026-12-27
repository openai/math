module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Chevalley.Chevalley

/-!
# Chevalley for commutative groups over finite fields
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.GS

variable {k : Type} [Field k] [Finite k]

theorem exists_chevalley (G : GS k)
    [G.GeomConnected] [G.IsSmooth] [G.FiniteType] :
    ∃ (L : GS k) (A : AV k) (i : L ⟶ G) (p : G ⟶ A.toGS),
      L.GeomConnected ∧ L.FiniteType ∧ IsAffine L.scheme.left ∧
      SmoothExact i p ∧ ∀ f : L ⟶ A.toGS, f = 0 := by
  exact Chevalley.exists_data G

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
