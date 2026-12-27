module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Guards and exact functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard

open CategoryTheory Limits

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D)

def kerIso [PreservesFiniteLimits F] :
    ker C ⋙ F ≅ F.mapArrow ⋙ ker D :=
  NatIso.ofComponents (fun x => let e := asIso (kernelComparison x.hom F); e)
    (fun {x y} f => (kernelComparison_comp_kernel_map x.hom F y.hom _ _ f.w.symm).symm)

def cokerIso [PreservesFiniteColimits F] :
    coker C ⋙ F ≅ F.mapArrow ⋙ coker D :=
  Iso.symm <| NatIso.ofComponents (fun x => let e := asIso (cokernelComparison x.hom F); e)
    (fun {x y} f => cokernel_map_comp_cokernelComparison x.hom F y.hom _ _ f.w.symm)

def kIso [PreservesFiniteLimits F] :
    kFunctor ⋙ F.mapArrow ≅ F.mapSquare ⋙ kFunctor :=
  Functor.isoWhiskerLeft Square.toArrowArrowFunctor'
    ((Functor.mapArrowFunctor _ _).mapIso (kerIso F))

variable [PreservesFiniteLimits F]

def defectKIso : defectK ⋙ F ≅ F.mapSquare ⋙ defectK :=
  (Functor.isoWhiskerLeft kFunctor (kerIso F)).trans
    (Functor.isoWhiskerRight (kIso F) (ker D))

variable [PreservesFiniteColimits F]

def defectCIso : defectC ⋙ F ≅ F.mapSquare ⋙ defectC :=
  (Functor.isoWhiskerLeft kFunctor (cokerIso F)).trans
    (Functor.isoWhiskerRight (kIso F) (coker D))

section

variable {s t : Square C}

omit [Abelian C] in
private lemma isoMap_zero_iff {G H : Square C ⥤ D}
    (e : G ≅ H) (f : s ⟶ t) : H.map f = 0 ↔ G.map f = 0 := by
  rw [← cancel_epi (e.hom.app s), ← e.hom.naturality,
    ← cancel_mono (e.hom.app t), comp_zero, zero_comp]

lemma map_iff (f : s ⟶ t) :
    Guard (F.mapSquare.map f) ↔
    F.map (defectK.map f) = 0 ∧ F.map (defectC.map f) = 0 := by
  rw [iff_defects]
  exact and_congr (isoMap_zero_iff (defectKIso F) f) (isoMap_zero_iff (defectCIso F) f)

lemma map {f : s ⟶ t} (h : Guard f) : Guard (F.mapSquare.map f) := by
  rw [iff_defects] at h
  rw [map_iff]
  simp [h]

end

lemma map_iff_of_faithful [F.Faithful] {s t : Square C} (f : s ⟶ t) :
    Guard (F.mapSquare.map f) ↔ Guard f := by
  rw [map_iff, iff_defects, ← F.map_zero, ← F.map_zero, F.map_injective.eq_iff,
    F.map_injective.eq_iff]

lemma pointwise_iff {J : Type*} [Category* J] {s t : Square (J ⥤ C)} (f : s ⟶ t) :
    Guard f ↔ ∀ j, Guard (((evaluation J C).obj j).mapSquare.map f) := by
  refine ⟨fun h j => h.map _, fun h => ?_⟩
  rw [iff_defects]
  exact ⟨NatTrans.ext (funext fun j => ((map_iff _ f).mp (h j)).1),
    NatTrans.ext (funext fun j => ((map_iff _ f).mp (h j)).2)⟩

omit [Abelian C] in
lemma square_isIso {s t : Square C} (f : s ⟶ t)
    (h₁ : IsIso f.τ₁) (h₂ : IsIso f.τ₂) (h₃ : IsIso f.τ₃) (h₄ : IsIso f.τ₄) :
    IsIso f :=
  (Square.isoMk (asIso f.τ₁) (asIso f.τ₂) (asIso f.τ₃) (asIso f.τ₄)
    f.comm₁₂ f.comm₁₃ f.comm₂₄ f.comm₃₄ : s ≅ t).isIso_hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard
