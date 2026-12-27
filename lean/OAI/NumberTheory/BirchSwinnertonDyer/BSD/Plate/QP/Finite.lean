module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinitePoints

/-!
Finite point sets for QP.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace BSD.Plate.QP

theorem finite_pt {R S : Type} [CommRing R] [CommRing S] [IsLocalRing S] [Finite S]
    (X : QP R) (a : R →+* S) : Finite (X.space.pt a) := by
  have := finite_over_hom a X.space.scheme
  exact Finite.of_equiv _ (X.space.model.equiv a).symm

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
