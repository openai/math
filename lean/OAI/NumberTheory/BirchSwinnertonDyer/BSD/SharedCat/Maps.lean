module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Index
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceMap

/-!
# Face maps for deleted joins

The cochain comparisons are simply `FaceMap.res` or `FaceMap.resWith`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.SharedCat

lemma bijOn_iic_lower {ι κ : Type*} [Preorder ι] [Preorder κ]
    (e : ι ↪o κ) (h : IsLowerSet (Set.range e)) (i) :
    Set.BijOn e (Set.Iic i) (Set.Iic (e i)) := by
  refine ⟨fun _ le => e.monotone le, e.injective.injOn, ?_⟩
  intro j le
  obtain ⟨i',rfl⟩ := h le ⟨i,rfl⟩
  exact ⟨i', e.le_iff_le.mp le, rfl⟩

namespace Mix

variable {I : Type*} [LinearOrder I]

def sourceMap (J K : Finset I) : Cell.FaceMap (simplex J) (cell J K) where
  toFun := source J K
  mono := (source J K).monotone
  bij := bijOn_iic_lower _ lower_source
  deg _ := rfl
  inc h := (cell_inc ((source J K).monotone h)).symm

def targetMap (J K : Finset I) : Cell.FaceMap (simplex K) (cell J K) where
  toFun := target J K
  mono := (target J K).monotone
  bij := bijOn_iic_lower _ lower_target
  deg _ := rfl
  inc h := (cell_inc ((target J K).monotone h)).symm

variable {J K J' K' L : Finset I}

def inclMap (hj : J ⊆ J') (hk : K ⊆ K') : Cell.FaceMap (cell J K) (cell J' K') where
  toFun := incl hj hk
  mono := (incl hj hk).monotone
  bij := bijOn_iic_lower _ (lower_incl ..)
  deg _ := rfl
  inc h := (cell_inc h).trans (cell_inc ((incl hj hk).monotone h)).symm

def foldMap (hj : J ⊆ L) (hk : K ⊆ L) : Cell.FaceMap (cell J K) (simplex L) where
  toFun := fold hj hk
  mono := monotone_fold hj hk
  bij := bijOn_fold hj hk
  deg _ := rfl
  inc h := cell_inc h

@[simp] lemma sourceMap_apply (x) : sourceMap J K x = source J K x := rfl
@[simp] lemma targetMap_apply (x) : targetMap J K x = target J K x := rfl
@[simp] lemma inclMap_apply (hj : J ⊆ J') (hk : K ⊆ K') (x) :
    inclMap hj hk x = incl hj hk x := rfl
@[simp] lemma foldMap_apply (hj : J ⊆ L) (hk : K ⊆ L) (x) :
    foldMap hj hk x = fold hj hk x := rfl

lemma sourceMap_inclMap (hj : J ⊆ J') (hk : K ⊆ K') :
    (sourceMap J K).trans (inclMap hj hk) =
      (simplexFaceMap hj).trans (sourceMap J' K') := rfl

lemma targetMap_inclMap (hj : J ⊆ J') (hk : K ⊆ K') :
    (targetMap J K).trans (inclMap hj hk) =
      (simplexFaceMap hk).trans (targetMap J' K') := rfl

lemma sourceMap_foldMap (hj : J ⊆ L) (hk : K ⊆ L) :
    (sourceMap J K).trans (foldMap hj hk) = simplexFaceMap hj := rfl

lemma targetMap_foldMap (hj : J ⊆ L) (hk : K ⊆ L) :
    (targetMap J K).trans (foldMap hj hk) = simplexFaceMap hk := rfl

/-- Row inclusion for a nonempty target part. -/
def rowFunctor (J : Finset I) (A : Faces K) : Subsets (J \ A.1) ⥤ Mix J K :=
  (row J A).monotone.functor

lemma rowFunctor_obj (A : Faces K) (s) : (rowFunctor J A).obj s = row J A s := rfl

variable {C : Type*} [Category* C]

abbrev sourceDiag (X : Mix J K ⥤ C) := (sourceMap J K).functor ⋙ X
abbrev targetDiag (X : Mix J K ⥤ C) := (targetMap J K).functor ⋙ X
abbrev rowDiag (X : Mix J K ⥤ C) (A : Faces K) := rowFunctor J A ⋙ X

variable [Preadditive C] [HasFiniteBiproducts C]

abbrev sourceRes (X : Mix J K ⥤ C) := (sourceMap J K).res X
abbrev targetRes (X : Mix J K ⥤ C) := (targetMap J K).res X

lemma fold_source (hj : J ⊆ L) (hk : K ⊆ L) (X : Faces L ⥤ C) :
    (foldMap hj hk).res X ≫ sourceRes _ = (simplexFaceMap hj).res X :=
  ((sourceMap J K).res_trans (foldMap hj hk) X).symm

lemma fold_target (hj : J ⊆ L) (hk : K ⊆ L) (X : Faces L ⥤ C) :
    (foldMap hj hk).res X ≫ targetRes _ = (simplexFaceMap hk).res X :=
  ((targetMap J K).res_trans (foldMap hj hk) X).symm

end Mix

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
