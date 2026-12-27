module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro.Loop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange

/-!
# Factoring a compatible map through the equalizer
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro

open CategoryTheory Category Limits Preadditive HomologicalComplex
open SharedCat Mix

variable {I : Type} [LinearOrder I] {J : Finset I}
variable {C : Type*} [Category* C] [Preadditive C]
variable {M : Mix J J ⥤ C} {d : ℤ}

namespace Quilt

variable [HasFiniteBiproducts C] (Q : Quilt M d)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
local notation "U" => F.mapHomologicalComplex (ComplexShape.up ℤ)

private def second : Mixed (M ⋙ F) d ⟶ Pure (M ⋙ F) d :=
  ((targetMap J J).offset d).resWith (X := M ⋙ F) (Functor.whiskerRight Q.e F)

private lemma compare :
    (U).map Q.diff ≫ ((sc J d).cochainIso F (sourceDiag M)).hom =
      ((mc J d).cochainIso F M).hom ≫ (src (M ⋙ F) d - Q.second F) := by
  rw [diff, Functor.map_sub, sub_comp, comp_sub]
  congr 1
  · exact ((sourceMap J J).offset d).compare_res F M
  · exact ((targetMap J J).offset d).compare_resWith (X := M) F Q.e

variable {i : ℤ} (h : ((F.mapHomologicalComplex _).obj Q.loop).ExactAt i)
include h

private lemma zero_of_equal
    {K : CochainComplex D ℤ} (f : K ⟶ Mixed (M ⋙ F) d)
    (eq : f ≫ src (M ⋙ F) d = f ≫ Q.second F) :
    homologyMap f i = 0 := by
  obtain ⟨g, hg⟩ := Q.via F (f ≫ ((mc J d).cochainIso F M).inv) (by
    erw [← cancel_mono ((sc J d).cochainIso F (sourceDiag M)).hom, assoc, compare,
      assoc, Iso.inv_hom_id_assoc, comp_sub, eq, sub_self, zero_comp])
  rw [(Iso.comp_inv_eq _).mp hg.symm, homologyMap_comp, homologyMap_comp,
    h.isZero_homology.eq_of_tgt (homologyMap g i) 0, zero_comp, zero_comp]

omit h in
abbrev fold (J : Finset I) :=
  foldMap (Finset.Subset.refl J) (Finset.Subset.refl J)

variable {B : Faces J ⥤ D} (a : (fold J).functor ⋙ B ⟶ M ⋙ F)
  (compat : ∀ x, a.app (target J J x) ≫ F.map (Q.e.app x) = a.app (source J J x))
include compat

-- Check equality at each projection π, as used in `P4.Tail.SelfJoin.vanish`.
private lemma zero_mixed :
    homologyMap (((fold J).offset d).resWith (X := B) a) i = 0 := by
  apply Q.zero_of_equal F h
  unfold second
  ext n
  apply Cell.π_ext
  intro x _
  erw [comp_f, assoc, src_π, Cell.FaceMap.resWith_π,
    comp_f, assoc, Cell.FaceMap.resWith_π, Cell.FaceMap.resWith_π_assoc]
  erw [compat]
  rfl

/-- Factoring through the self-join kills cohomology. -/
theorem zero_target {L : Faces J ⥤ D} (b : B ⟶ L)
    (t : targetDiag (M ⋙ F) ⟶ L)
    (w : ∀ x, a.app (target J J x) ≫ t.app x = b.app x) :
    homologyMap ((sc J d).cochainMap b) i = 0 := by
  have fact : (sc J d).cochainMap b =
      ((fold J).offset d).resWith (X := B) a ≫
        ((targetMap J J).offset d).resWith (X := M ⋙ F) t := by
    ext n
    apply Cell.π_ext
    intro x _
    erw [Cell.cochainMap_π, comp_f, assoc, Cell.FaceMap.resWith_π,
      Cell.FaceMap.resWith_π_assoc, w]
    rfl
  rw [fact, homologyMap_comp, Q.zero_mixed F h a compat, zero_comp]

end Quilt

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Ouro
