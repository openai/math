module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ProofsCharacter

/-!
Existence of an additive or multiplicative character on a nontrivial
commutative affine group over an algebraically closed field.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

lemma exists_character {K : Type} [Field K] [IsAlgClosed K]
    (G : GS K) [G.Aff] (h : 𝟙 G ≠ 0) :
    (∃ u : G ⟶ Ga K, u ≠ 0) ∨ ∃ u : G ⟶ Gm K, u ≠ 0 := by
  exact exists_character_aux G h

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
