module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Gear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialPro

/-!
# The collapse and its match to the outer formal complex

`MatchesFace` will pin down what our collapsed ambient complex computes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Pocket

open Raw SharedCat

attribute [local instance] Abelian.hasFiniteBiproducts

variable (C : P4.Context)

/-- Collapse the outer pro-level by taking limits in the inner pro. -/
abbrev collapse : Pro (Book C) ⥤ Book C :=
  Pro.extension (𝟭 _)

/-- Include the ind-level. -/
abbrev lodge : Pro (Book C) ⥤ Formal.PIP C :=
  Pro.map Ind.yoneda

variable {C} {S : Finset Nat.Primes}

/-- F in the slot computation comes from FF in PP by collapse;
FF computes the formal principal face terms in PIP. In low cochain
degrees homology on FF is already represented on the inner level. -/
def MatchesFace (X : Station (.glob S)) (D : Sheet C) (F : Finset ℝ ⥤ Book C) : Prop :=
  ∃ FF : Finset ℝ ⥤ Pro (Book C),
    Nonempty (FF ⋙ lodge C ≅ X.facesYC .f D) ∧
    F = FF ⋙ collapse C ∧
    ∀ J : Finset ℝ, ↑J ⊆ C.model.axes → ∀ i : ℤ, i + 3 ≤ J.card →
      Pro.const.essImage (((faceCochain (-1) J).obj FF).homology i)

end BSD.P3.Pocket

end OAI.NumberTheory.BirchSwinnertonDyer
