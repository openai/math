module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lang
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVCalculation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

lemma surjective_lang {k : Type} [Field k] [Finite k] (G : GS k) [G.IsSmooth] [G.Separated]
    [G.FiniteType] [G.GeomConnected] {L : Type} [Field L] [IsAlgClosed L] (u : k →+* L) :
    Function.Surjective ((G.frob - 𝟙 G).app u) := by
  exact surjective_lang_impl G u

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
