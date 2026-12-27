module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange

/-!
# Realized intertwining exceeds formal cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open CategoryTheory Limits

universe v v' u u'
variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {b b' : Base ι G} {C : Type u} [Category.{v} C]


open SharedCat HomologicalComplex

variable [LinearOrder ι] [Preadditive C] [HasFiniteBiproducts C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
variable {J : Finset ι} {A B : Sample p}

namespace Sample

variable (d : ℤ) (X : Subtype p ⥤ C) (U : C ⥤ D) [U.Additive]

/-- The tower after realization is the realization of the tower. -/
def post : tower d X ⋙ U.mapHomologicalComplex _ ≅ tower d (X ⋙ U) :=
  NatIso.ofComponents
    (fun A => ((simplex A.block).offset d).cochainIso U (A.stars ⋙ X))
    (fun f => ((simplexFaceMap (arrow f.le).sub).offset d).compare_resWith U
      (X:=_ ⋙ X) ((arrow f.le).coeff X))

lemma post_hom_π (A) (n) (s) :
    ((post d X U).hom.app A).f n ≫ A.π d (X ⋙ U) n s = U.map (A.π d X n s) :=
  ((simplex A.block).offset d).cochainComparison_π U (A.stars ⋙ X) n s

lemma post_inv_π (A) (n) (s) :
    ((post d X U).inv.app A).f n ≫ U.map (A.π d X n s) = A.π d (X ⋙ U) n s :=
  ((simplex A.block).offset d).cochainIso_inv_π U (A.stars ⋙ X) n s

end Sample

namespace FaceLimit

variable {d k : ℤ} {X : Subtype p ⥤ C} {U : C ⥤ D} [U.Additive]
variable (F : FaceLimit (X ⋙ U))

/-- Evaluation, with target the realization of a stage. -/
def real (d : ℤ) (A : Sample p) :
    (faceCochain d A.block).obj F.diagram ⟶
      (U.mapHomologicalComplex _).obj ((A.cochain d).obj X) :=
  F.eval d A ≫ (Sample.post d X U).inv.app A

def realFrom (d : ℤ) (A : Sample p) (h : A.block ⊆ J) :
    (faceCochain d J).obj F.diagram ⟶
      (U.mapHomologicalComplex _).obj ((A.cochain d).obj X) :=
  F.evalFrom d A h ≫ (Sample.post d X U).inv.app A

@[simp]
lemma realFrom_refl (d : ℤ) (A : Sample p) :
    F.realFrom d A Finset.Subset.rfl = F.real d A := by
  simp [realFrom, real]

lemma realFrom_map (d : ℤ) (h : A.block ⊆ J) (f : A ⟶ B) :
    F.realFrom d A h ≫ (U.mapHomologicalComplex _).map ((Sample.tower d X).map f) =
      F.realFrom d B ((Sample.arrow f.le).sub.trans h) := by
  unfold realFrom
  erw [Category.assoc, ← (Sample.post d X U).inv.naturality f, evalFrom_map_assoc]

variable {i : ℤ} [CategoryWithHomology D]


set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma realFrom_intertwines
    (f : PMor k ((A.cochain d).obj X) ((B.cochain d).obj X))
    (h : LocalIntertwines (Sample.tower d X ⋙ HPartial.of k)
      (A:=A) (B:=B) f.classOf)
    (a : A.block ⊆ J) (b : B.block ⊆ J) (hi : i ≤ k) :
    homologyMap (F.realFrom d A a) i ≫ (f.map U).H hi =
      homologyMap (F.realFrom d B b) i := by
  obtain ⟨W,s,t,e,l⟩ := h
  have w : W.block ⊆ J := fun j hj => (l j hj).elim (fun r => a r) (fun r => b r)
  have e' : ((PMor.ofHom k ((Sample.tower d X).map s)).comp f).classOf =
      (PMor.ofHom k ((Sample.tower d X).map t)).classOf := e
  have k := PMor.H_eq (PMor.class_map_eq U e') hi
  rw [PMor.map_comp, PMor.H_comp, PMor.map_ofHom, PMor.map_ofHom,
    PMor.H_ofHom, PMor.H_ofHom] at k
  rw [← F.realFrom_map d w s, ← F.realFrom_map d w t, homologyMap_comp, homologyMap_comp,
    Category.assoc, k]

@[reassoc]
lemma real_fixed
    (f : PMor k ((A.cochain d).obj X) ((A.cochain d).obj X))
    (h : LocalIntertwines (Sample.tower d X ⋙ HPartial.of k)
      (A:=A) (B:=A) f.classOf)
    (hi : i ≤ k) :
    homologyMap (F.real d A) i ≫ (f.map U).H hi = homologyMap (F.real d A) i := by
  simpa using F.realFrom_intertwines f h Finset.Subset.rfl Finset.Subset.rfl hi

lemma mono_real_iff (d : ℤ) (A) (i) :
    Mono (homologyMap (F.real d A) i) ↔ Mono (homologyMap (F.eval d A) i) := by
  unfold real
  rw [homologyMap_comp]
  exact mono_comp_iff_of_mono _ ((homologyFunctor _ _ i).map ((Sample.post d X U).inv.app A))

end FaceLimit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
