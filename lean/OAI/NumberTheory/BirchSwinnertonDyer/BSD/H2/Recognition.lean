module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Realm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Bouquet.Pilot

/-!
# Existence of the entropy realm
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open _root_.CategoryTheory CategoryTheory MonoidalCategory

variable {P : Places} {G : Rig} {σ : Scale} {B : Anchored P G σ}

/-- Existence of a coupled entropy/atlas system of the required form. -/
theorem exists_realm (Q : Bouquet B) {L : Type*} [Category* L] [Preadditive L]
    (F : L ⥤ Lab σ) [F.Additive] : Nonempty (Realm Q F) := by
  exact Q.exists_realm_aux F

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
