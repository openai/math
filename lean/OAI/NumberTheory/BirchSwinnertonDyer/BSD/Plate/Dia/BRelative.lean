module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramRelative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ConeLes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Rel

/-!
# Betti realization of pairs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {X Y X' Y' Z Z' : C} {u : X ⟶ Y} {u' : X' ⟶ Y'}
variable {k l : ℤ}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']
  {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']

namespace Dia

open Sing

section

variable (F : C ⥤ TopCat.{0})
  (u : X ⟶ Y)

/-- Realization of a pair is relative Betti. -/
lemma B_map_pair (M : Type) [AddCommGroup M] :
    ((pair u).map F).B M = RelBetti (F.map u).hom.continuous M := rfl

lemma B_map_pairι (M : Type) [AddCommGroup M] :
    ((pairι u).map F).B M = bRelOut (F.map u).hom.continuous M :=
  ev_pairι u ((Sing M).pre F)

lemma B_map_pairπ (M : Type) [AddCommGroup M] :
    ((pairπ u).map F).B M = bRelIn (F.map u).hom.continuous M :=
  ev_pairπ u ((Sing M).pre F)

lemma B_map_pairMap (x : X ⟶ X') (y : Y ⟶ Y') (sq : u ≫ y = x ≫ u')
    (M : Type) [AddCommGroup M] :
    ((pairMap x y sq).map F).B M = bRelPull (F.map u).hom.continuous (F.map u').hom.continuous
      (F.map x).hom.continuous (F.map y).hom.continuous (fun t => by
        change (F.map u ≫ F.map y).hom t = (F.map x ≫ F.map u').hom t
        rw [← F.map_comp, ← F.map_comp, sq]) M :=
  ev_pairMap x y sq ((Sing M).pre F)

lemma coeff_map_pair (f : M →+ N) :
    ((pair u).map F).coeff f = bRelCoeff (F.map u).hom.continuous f :=
  ((tCoeff f).pre F).ev_pair u

lemma B_mapPairIso (M : Type) [AddCommGroup M] :
    (mapPairIso u F).hom.B M = (RelBetti (F.map u).hom.continuous M).id :=
  ev_mapPairIso u F (Sing M)

end

section

variable [ProdCat C] (F : C ⥤ TopCat.{0}) (u : X ⟶ Y)

lemma rel_tCupWith_pre (p : M →+ N →+ L) :
    ((tCupWith p).pre F).rel u = relCupWith (F.map u).hom.continuous p := by
  apply DG.Pair.ext
  intro x y
  rw [Theory.Pair.rel_apply]
  rfl

lemma pairDiag_cupWithAlong (p : M →+ N →+ L) (a b) :
    ((pairDiag u).map F).B L ((pair u).cupWithAlong (of Y) F p a b) =
      bRelCupWith (F.map u).hom.continuous p a b := by
  have h := ((tCupWith p).pre F).ev_pairDiag u a b
  rw [rel_tCupWith_pre] at h
  exact h

lemma pairDiag_cupAlong (R : Type) [CommRing R] (a b) :
    ((pairDiag u).map F).B R ((pair u).cupAlong (of Y) F R a b) =
      bRelCup (F.map u).hom.continuous R a b :=
  pairDiag_cupWithAlong F u (.mul : R →+ R →+ R) a b

end

section

variable {A B : TopCat.{0}} (u : A ⟶ B)

lemma relOuter_tCupWith (Z : TopCat.{0}) (p : M →+ N →+ L) :
    (tCupWith p).relOuter u Z = relOuterWith u.hom.continuous Z p := by
  apply DG.Pair.ext
  intro x y
  rw [Theory.Pair.relOuter_apply]
  exact (relOuterWith_apply u.hom.continuous p x y).symm

lemma pairTensor_cupWith (Z : TopCat.{0}) (p : M →+ N →+ L) (a b) :
    (pairTensor u Z).inv.B L ((pair u).cupWith (of Z) p a b) =
      bRelOuterWith u.hom.continuous Z p a b := by
  have h := (tCupWith p).ev_pairTensor u Z a b
  rw [relOuter_tCupWith] at h
  exact h

lemma pairTensor_cup (Z : TopCat.{0}) (R : Type) [CommRing R] (a b) :
    (pairTensor u Z).inv.B R ((pair u).cup (of Z) R a b) =
      bRelOuter u.hom.continuous Z R a b :=
  pairTensor_cupWith u Z (.mul : R →+ R →+ R) a b

end

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
