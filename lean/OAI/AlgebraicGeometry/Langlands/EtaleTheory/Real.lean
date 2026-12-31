module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cohomology
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete

/-!
# Actual rational étale cohomology

Instance of the `Cohomology` interface by the classical definition,
i.e., inverse limit of cohomologies with finite coefficients,
then tensoring up from ℤℓ to ℚℓ.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Opposite

/-- Rational étale cohomology with constant coefficients. -/
@[instance_reducible]
def etaleCohomology : Cohomology where
  H l _ i := {
    obj X := .of _ ((Adic.unit l etale X.unop).H i).Q
    map f := ModuleCat.ofHom ((Adic.unit l etale _).pullH f.unop i).Q
    map_id X := by
      erw [unop_id, Adic.pullH_id, Tower.id_Q]
      rfl
    map_comp f g := by
      erw [unop_comp, ← Adic.pullH_pullH, Tower.Hom.comp_Q]
      rfl
  }

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
