module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.ArtinImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ArtinSpace
public import OAI.NumberTheory.BirchSwinnertonDyer.Top

/-!
# Artin neighborhoods
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

namespace BSD.Common.Sch

theorem exists_artin {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Sch k) [Smooth X.scheme.hom] (x : X.scheme.left) :
    ∃ (Y : Sch k) (j : Y ⟶ X), IsOpenImmersion j.scheme.left ∧
      x ∈ Set.range j.scheme.left ∧ IsAffine Y.scheme.left ∧
      ∀ σ : k →+* ℂ, ArtinSpace (Y.pt σ) := by
  exact Retro.exists_artin X x

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
