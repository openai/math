module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Canopy.Cofinal

/-!
# Cofinality lemma
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray

open Plate

open CategoryTheory Filter

namespace Canopy

variable {k : Type} [Field k] {B : Vista k} {X X' : QP k}
variable (P : Canopy B X) {f : X ⟶ X'}

lemma cofinal (hf : f.IsEtCover) :
    ∃ Q : Canopy B X', P ≤ Q.base f := by
  exact Impl.cofinal P hf

lemma tendsto_base (hf : f.IsEtCover) :
    Tendsto (fun Q : Canopy B X' => Q.base f) atTop atTop :=
  (base_mono f).tendsto_atTop_atTop fun P => P.cofinal hf

end Canopy
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray
