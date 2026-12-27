module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Eligible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Absorption.Launch

/-!
# Suspension for closed smooth pairs

Relative cohomology embeds as a realization into shifted twisted
absolute cohomology. In particular it is eligible.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open CategoryTheory AlgebraicGeometry Function BSD.Plate
open scoped BSD.Common.Analytic

/-- Over Qbar, relative cohomology embeds into a twist of absolute cohomology. -/
theorem suspend {Y X : QP Qbar} (u : Y ⟶ X)
    [IsClosedImmersion u.hom.scheme.left] :
    ∃ Z : QP Qbar, ∀ i : ℤ, ∃ f,
      ((Dia.pair u).realizeN (.id _) i).Hom
        ((Z.realizeN (.id _) (i+1)).twist 1) f ∧ Injective f := by
  exact Absorption.suspend u

variable {R : Type} [CommRing R] {Y X : QP R}
  (u : Y ⟶ X) [IsClosedImmersion u.hom.scheme.left] (b : R →+* Qbar)

theorem pair_eligibleN (i : ℤ) : ((Dia.pair u).realizeN b i).Eligible := by
  exact Absorption.pair_eligibleN u b i

theorem pair_eligible : ((Dia.pair u).realize b).Eligible := by
  exact Absorption.pair_eligible u b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo
