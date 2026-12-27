module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Passing exact pairs through exact (co)limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace CategoryTheory

variable {J C : Type*} [Category* J] [Category* C] {X Y Z : J ⥤ C}


set_option backward.isDefEq.respectTransparency false

section Limit

variable [HasLimitsOfShape J C]
    {x : Cone X} {y : Cone Y} {z : Cone Z}
    (hx : IsLimit x) (hy : IsLimit y) (hz : IsLimit z)
    {f : x.pt ⟶ y.pt} {g : y.pt ⟶ z.pt}

private theorem square_lim (i : X ⟶ Y)
    (h : ∀ j, f ≫ y.π.app j = x.π.app j ≫ i.app j) :
    ((limit.isLimit X).conePointUniqueUpToIso hx).hom ≫ f =
      limMap i ≫ ((limit.isLimit Y).conePointUniqueUpToIso hy).hom := by
  refine hy.hom_ext (fun j => ?_)
  rw [Category.assoc, h, IsLimit.conePointUniqueUpToIso_hom_comp_assoc,
      Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
  exact (limMap_π _ _).symm

variable [Abelian C] [HasExactLimitsOfShape J C]

include hx hy hz

lemma IsSES.of_isLimit (i : X ⟶ Y) (p : Y ⟶ Z)
    (h : ∀ j, IsSES (i.app j) (p.app j))
    (hf : ∀ j, f ≫ y.π.app j = x.π.app j ≫ i.app j)
    (hg : ∀ j, g ≫ z.π.app j = y.π.app j ≫ p.app j) : IsSES f g :=
  ((IsSES.of_app h).map lim).of_iso _ _ _ (square_lim hx hy i hf) (square_lim hy hz p hg)

lemma ExactPair.of_isLimit (i : X ⟶ Y) (p : Y ⟶ Z)
    (h : ∀ j, ExactPair (i.app j) (p.app j))
    (hf : ∀ j, f ≫ y.π.app j = x.π.app j ≫ i.app j)
    (hg : ∀ j, g ≫ z.π.app j = y.π.app j ≫ p.app j) : ExactPair f g :=
  ((ExactPair.of_app h).map lim).of_iso _ _ _ (square_lim hx hy i hf) (square_lim hy hz p hg)

end Limit

section Colimit

variable [HasColimitsOfShape J C]
    {x : Cocone X} {y : Cocone Y} {z : Cocone Z}
    (hx : IsColimit x) (hy : IsColimit y) (hz : IsColimit z)
    {f : x.pt ⟶ y.pt} {g : y.pt ⟶ z.pt}

private theorem square_colim (i : X ⟶ Y)
    (h : ∀ j, x.ι.app j ≫ f = i.app j ≫ y.ι.app j) :
    ((colimit.isColimit X).coconePointUniqueUpToIso hx).hom ≫ f =
      colimMap i ≫ ((colimit.isColimit Y).coconePointUniqueUpToIso hy).hom := by
  refine (colimit.isColimit X).hom_ext (fun j => ?_)
  rw [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc, h]
  change _ = colimit.ι _ j ≫ colimMap i ≫ _
  rw [ι_colimMap_assoc]
  exact (i.app j ≫= (colimit.isColimit Y).comp_coconePointUniqueUpToIso_hom hy j).symm

variable [Abelian C] [HasExactColimitsOfShape J C]

include hx hy hz

lemma IsSES.of_isColimit (i : X ⟶ Y) (p : Y ⟶ Z)
    (h : ∀ j, IsSES (i.app j) (p.app j))
    (hf : ∀ j, x.ι.app j ≫ f = i.app j ≫ y.ι.app j)
    (hg : ∀ j, y.ι.app j ≫ g = p.app j ≫ z.ι.app j) : IsSES f g :=
  ((IsSES.of_app h).map colim).of_iso _ _ _
    (square_colim hx hy i hf) (square_colim hy hz p hg)

lemma ExactPair.of_isColimit (i : X ⟶ Y) (p : Y ⟶ Z)
    (h : ∀ j, ExactPair (i.app j) (p.app j))
    (hf : ∀ j, x.ι.app j ≫ f = i.app j ≫ y.ι.app j)
    (hg : ∀ j, y.ι.app j ≫ g = p.app j ≫ z.ι.app j) : ExactPair f g :=
  ((ExactPair.of_app h).map colim).of_iso _ _ _
    (square_colim hx hy i hf) (square_colim hy hz p hg)

end Colimit

end CategoryTheory

end OAI.NumberTheory.BirchSwinnertonDyer
