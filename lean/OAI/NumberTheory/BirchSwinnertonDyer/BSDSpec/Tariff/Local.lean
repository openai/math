module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.NF

/-!
# Well-definedness of good counts
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

open CategoryTheory AlgebraicGeometry IsLocalRing
open Moon Abelian

/-- At good reduction (as in `NF`), the point count doesn't depend on the model. -/
def GoodCounts : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K))
    [Smooth f] [IsProper f] (v : FinitePrime K),
    let R := v.adicCompletionIntegers K
    let L := v.adicCompletion K
    ∃ n : ℕ, ∀ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of R)) [Smooth g] [IsProper g],
      SamePull f (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        g (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
      ∀ (S : Scheme.{0}) (h : S ⟶ Spec (.of (ResidueField R))),
        Pulls h (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) g →
          Nat.card {p // p ≫ h = 𝟙 _} = n

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff
