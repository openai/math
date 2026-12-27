module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Hook.HookImpl

/-!
# Input at the double slot
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Bead
open Log Common.Hodge
variable {C : Context} (B : Bead C) (p : Nat.Primes)

public theorem restriction_short :
    B.restriction 2 ≫ B.shortS = B.restriction := by
  exact Hook.restriction_short B

public theorem exists_layer_over :
    ∃ e : B.S.finite p ≅ B.H.finite p,
      e.inv.over ((C.R.paletteFPlus p).live B.support) ∧
      (B.jet p 2 (GJet.t p 2)).coeHom =
        B.shortS.finite p ≫ e.hom ≫ B.incH.finite p := by
  exact Hook.exists_layer_over B p

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
