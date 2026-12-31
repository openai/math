module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Spotlit
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick

/-!
# Descending cuts past a restriction
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory LatticeModifications Cache DG

variable {M : Type} [GeneralizedBooleanAlgebra M] {P : M → Prop}
 {X Y R : DGCat.{0}}

lemma clip (r : M → Nick M R Y)
    (cuts : Tinted P r)
    (j : Enh R X) (a : M → Nick M X Y)
    (lift : ∀ m, P m → Nonempty ((a m).pre j ≅ r m))
    (ff : ∀ m n, P m → P n → Function.Bijective
      ((j.pre Y).h.map (X := (a m).tgt) (Y := (a n).tgt)))
    (faith : ∀ m, P m → Function.Injective
      ((j.pre Y).h.map (X := (a m).src) (Y := (a m).tgt))) :
    Tinted P a :=
  Tinted.reflect (j.pre Y).h ff faith
    (cuts.change fun m p => ⟨(lift m p).some.symm⟩)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
