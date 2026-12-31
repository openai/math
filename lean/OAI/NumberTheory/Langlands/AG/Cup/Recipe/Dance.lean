module

public import OAI.NumberTheory.Langlands.AG.Cup.SplitAPI.Split
public import OAI.NumberTheory.Langlands.AG.Cup.Slim

/-!
# Certificates for vertical symmetry
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Recipe
open Space GD

variable {k : Type} [Field k] {T₀ : Space k}

/-- A finite tree of Euclidean graph maneuvers down to small image.
`U` is the open above which we do not change anything. -/
inductive Dance (n : ℤ) (U : Set T₀.Pt) :
    {T : Space k} → {J : GD T} → (T ⟶ T₀) → Stroke J → Stroke J → Prop
  | tiny {T : Space k} {J : GD T} {q : T ⟶ T₀} {D E : Stroke J}
      (sm : Slim (ptMap q '' (D.zeros ∩ E.zeros)) (n-1)) :
      Dance n U q D E
  | split {T T' : Space k} {J : GD T} {q : T ⟶ T₀} {D E : Stroke J}
      {p : T' ⟶ T} (P : J.Action p) {A B C : Stroke P.gd}
      (ht : Charted T') (hp : PQPProper p) (hi : IsoAbove p (ptMap q ⁻¹' U))
      (hd : Dense (ptMap (p ≫ q) ⁻¹' U))
      (a : (A.mul C).Same (D.pull P.map)) (b : (B.mul C).Same (E.pull P.map))
      (hne : Disjoint A.zeros B.zeros)
      (l : Dance n U (p ≫ q) A C) (r : Dance n U (p ≫ q) B C) :
      Dance n U q D E

/-- Termination property needed. -/
def Dances (k : Type) [Field k] : Prop :=
  ∀ {T : Space k} {n : ℤ} {J : GD T},
    Charted T → DimLE T (n+1) → J.Airy →
    ∀ {U : Set T.Pt}, IsOpen U → Dense U →
    ∀ {D E : Stroke J}, Disjoint U D.zeros → Disjoint U E.zeros →
    Dance n U (𝟙 T) D E

end Cup.Recipe
end OAI.NumberTheory.Langlands.AG
