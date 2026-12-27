module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Navigation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.QPFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.ProofFleet

/-!
# Existence of comparisons
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et

lemma ft {R : Type} [CommRing R] (D : Dia (QP R)) (b : R →+* ℂ) :
    (D.pt b).FiniteType := by
  exact fun i => (D.X i).finiteType_pt b

lemma exists_fleet : Nonempty Fleet := by
  exact exists_fleet_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et
