module
public import OAI.NumberTheory.BSD.AG.Nary.Product
public import OAI.NumberTheory.BSD.AG.Space.Open
import OAI.NumberTheory.BSD.AG.Nary.ProductInduction
import OAI.NumberTheory.BSD.AG.Space.QCS

/-! # Finite relative products preserve QCS -/

public section

namespace OAI.NumberTheory.BSD.AG

variable {A : Type} [CommRing A] {P : Space} [Over A P]

theorem IsProd.qcs {X Y : Space} [Over A X] [Over A Y]
    [QCS X] [QCS Y] {p : Hom P X} {q : Hom P Y}
    (e : IsProd A p q) : QCS P :=
  e.cart.qcs

theorem IsPi.qcs {I : Type} [Finite I]
    {X : I → Space} [∀ i, Over A (X i)] [∀ i, QCS (X i)]
    {p : ∀ i, Hom P (X i)} (e : IsPi A p) : QCS P :=
  e.property (fun T => QCS T)
    (fun h => h.qcs_iff.mpr inferInstance)
    (fun h _ _ => h.qcs)
    (fun _ => inferInstance)

end OAI.NumberTheory.BSD.AG
