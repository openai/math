module
public import OAI.NumberTheory.Langlands.Price.Product.ProductDef
public import OAI.NumberTheory.Langlands.DSeries.DSeriesDef

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory

/-- Joint approximation with a compatible product. -/
def DelayedPrice.Product {C D E : TriCat.{0}}
    (d : DelayedPrice C) (e : DelayedPrice D) (f : DelayedPrice E)
    (F : C ⥤ D ⥤ E) : Prop :=
  ∀ (X : C) (Y : D) (Z : E) ⦃ε : ℝ⦄, 0 < ε →
    ∃ P Q R, Price.Product P Q R F ∧
      (d.Fits P ∧ P.mass X ≤ d.mass X + ε) ∧
      (e.Fits Q ∧ Q.mass Y ≤ e.mass Y + ε) ∧
      (f.Fits R ∧ R.mass Z ≤ f.mass Z + ε)

def DSeries.Product {I : Type*} {U : UFrame I} {C D E : I → TriCat.{0}}
    (s : DSeries U C) (t : DSeries U D) (u : DSeries U E)
    (F : ∀ i, C i ⥤ D i ⥤ E i) : Prop :=
  ∀ᶠ i in U.f, (s.d i).Product (t.d i) (u.d i) (F i)

end OAI.NumberTheory.Langlands
