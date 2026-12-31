module

public import OAI.NumberTheory.Langlands.Ac
public import Mathlib.Algebra.BigOperators.Finprod

/-! Finite-indexed `finsum` of arrows. -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} {X Y Z : C} {ι : Type*} [Finite ι]

theorem Mor.finsum_seq (f : ι → Mor X Y) (g : Mor Y Z) :
    (∑ᶠ i, f i) ≫ₐ g = ∑ᶠ i, f i ≫ₐ g :=
  (AddMonoidHom.mk' (· ≫ₐ g) (fun _ _ => Mor.add_seq _ _ g)).map_finsum
    (f := f) (Set.toFinite _)

theorem Mor.seq_finsum (f : Mor X Y) (g : ι → Mor Y Z) :
    f ≫ₐ (∑ᶠ i, g i) = ∑ᶠ i, f ≫ₐ g i :=
  (AddMonoidHom.mk' _ (Mor.seq_add f)).map_finsum (f := g) (Set.toFinite _)

theorem AF.map_finsum (F : AF C D) (f : ι → Mor X Y) :
    F.map (∑ᶠ i, f i) = ∑ᶠ i, F.map (f i) :=
  (AddMonoidHom.mk' _ F.map_add).map_finsum (f := f) (Set.toFinite _)

end OAI.NumberTheory.Langlands
