module

public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.AG.Tensor

/-!
# Bivariant charge map with supports
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space

variable (k : Type) [Field k] [ChowBM k] [Biv (Space k)]

/-- Charge (localized Chern character) of a weak perfect K-class.
Use with `Carries i s`: this includes `i` the canonical map from
`locus s` of a closed subset `s`, or a closed immersion realizing it. -/
class ChowCharge where
  charge : ∀ {X Z : Space k} (i : Z ⟶ X) (s : Set X.Pt), WK s →ₗ[ℚ] Op i

export ChowCharge (charge)

variable [ChowCharge k]

/-- Formal charge properties. -/
class ChargeAPI : Prop where
  charge_one (X : Space k) :
    charge (𝟙 X) Set.univ 1 = Op.unit X
  charge_base {X Z Y W : Space k} {i : Z ⟶ X} {j : W ⟶ Y}
      {f : Y ⟶ X} {g : W ⟶ Z} {s : Set X.Pt}
      (hi : Carries i s) (p : IsPullback g j i f) (x : WK s) :
    (charge i s x).base p = charge j _ (WK.pull f Set.Subset.rfl x)
  charge_post {X Z W : Space k} {i : Z ⟶ X} {j : W ⟶ X} {s t : Set X.Pt}
      (hi : Carries i s) (hj : Carries j t) (f : Z ⟶ W)
      (e : f ≫ j = i) (h : s ⊆ t) (x : WK s) :
    (charge i s x).post f e = charge j t (WK.enlarge h x)
  charge_mul {X Z W : Space k} {i : Z ⟶ X} {j : W ⟶ Z} {l : W ⟶ X}
      {s t : Set X.Pt}
      (hi : Carries i s) (ht : IsClosed t) (hj : Carries j (ptMap i ⁻¹' t))
      (e : j ≫ i = l) (x : WK s) (y : WK t) :
    charge l (s ∩ t) (WK.mul Set.Subset.rfl x y) =
      (charge i s x).thenAs (charge j _ (WK.pull i Set.Subset.rfl y)) e

export ChargeAPI (charge_one charge_base charge_post charge_mul)

end OAI.NumberTheory.Langlands.AG
