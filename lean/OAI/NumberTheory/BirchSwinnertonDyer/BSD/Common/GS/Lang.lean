module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Properties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVCalculation

/-!
Lang's theorem in the form needed in the crystalline argument.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

lemma isIsogeny_lang {k : Type} [Field k] [Finite k] (G : GS k) [G.IsSmooth] [G.Separated]
    [G.FiniteType] [G.GeomConnected] :
    IsIsogeny (G.frob - 𝟙 G) := by
  exact isIsogeny_lang_impl G

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
