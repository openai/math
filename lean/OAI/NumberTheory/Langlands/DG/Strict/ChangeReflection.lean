module

public import OAI.NumberTheory.Langlands.DG.Strict.Reflection

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Strict

open CategoryTheory

variable {C : DGCat} {D : DGCat} {F : Strict C D} {X : D.Obj} {Y : C.Obj}

theorem Reflects.source {u : X ⟶ F.h.obj Y} (r : F.Reflects u) {X'} (e : X' ≅ X) :
    F.Reflects (e.hom ≫ u) := by
  intro Z
  simp only [Category.assoc]
  exact e.symm.homFromEquiv.bijective.comp (r Z)

theorem Coreflects.target {u : F.h.obj Y ⟶ X} (r : F.Coreflects u) {X'} (e : X ≅ X') :
    F.Coreflects (u ≫ e.hom) := by
  intro Z
  simp only [← Category.assoc]
  exact e.homToEquiv.bijective.comp (r Z)

theorem HasReflection.iso (r : F.HasReflection X) {X'} (e : X ≅ X') : F.HasReflection X' := by
  obtain ⟨_,_,r⟩ := r
  exact ⟨_,_,r.source e.symm⟩

theorem HasCoreflection.iso (r : F.HasCoreflection X) {X'} (e : X ≅ X') : F.HasCoreflection X' := by
  obtain ⟨_,_,r⟩ := r
  exact ⟨_,_,r.target e⟩

private theorem ff {A : Type*} {B : Type*} [Category A] [Category B]
    (G : A ⥤ B) [G.Full] [G.Faithful] (x y) :
    Function.Bijective (fun f : x ⟶ y => G.map f) :=
  ⟨G.map_injective,G.map_surjective⟩

private theorem test {u : X ⟶ F.h.obj Y} (Z) {Z'} (e : Z ≅ Z')
    (h : Function.Bijective (fun f : Y ⟶ Z => u ≫ F.h.map f)) :
    Function.Bijective (fun f : Y ⟶ Z' => u ≫ F.h.map f) := by
  rw [← e.homToEquiv.bijective.of_comp_iff]
  simp only [Function.comp_def,Iso.homToEquiv_apply,Functor.map_comp,← Category.assoc]
  exact (F.h.mapIso e).homToEquiv.bijective.comp h

private theorem cotest {u : F.h.obj Y ⟶ X} (Z) {Z'} (e : Z ≅ Z')
    (h : Function.Bijective (fun f : Z ⟶ Y => F.h.map f ≫ u)) :
    Function.Bijective (fun f : Z' ⟶ Y => F.h.map f ≫ u) := by
  rw [← e.homFromEquiv.bijective.of_comp_iff]
  simp only [Function.comp_def,Iso.homFromEquiv_apply,Functor.map_comp,Category.assoc]
  exact (F.h.mapIso e).homFromEquiv.bijective.comp h

variable {C' : DGCat} {D' : DGCat} {F' : Strict C' D'}
    (G : C.Obj ⥤ C'.Obj) (H : D.Obj ⥤ D'.Obj)
    [G.IsEquivalence] [H.Full] [H.Faithful]
    (e : F.h ⋙ H ≅ G ⋙ F'.h)

theorem Reflects.change {u : X ⟶ F.h.obj Y} (r : F.Reflects u) :
    F'.Reflects (Y := G.obj Y) (H.map u ≫ e.hom.app Y) := by
  have t Z : Function.Bijective
      (fun f : G.obj Y ⟶ G.obj Z => (H.map u ≫ e.hom.app Y) ≫ F'.h.map f) := by
    rw [← (ff G Y Z).of_comp_iff]
    have k (f : Y ⟶ Z) :
        (H.map u ≫ e.hom.app Y) ≫ F'.h.map (G.map f) =
        H.map (u ≫ F.h.map f) ≫ e.hom.app Z := by
      rw [Category.assoc,H.map_comp,Category.assoc]
      exact congrArg (H.map u ≫ ·) (e.hom.naturality f).symm
    simp only [Function.comp_def,k]
    exact (e.app Z).homToEquiv.bijective.comp ((ff H _ _).comp (r Z))
  intro Z
  exact test _ (G.objObjPreimageIso Z) (t _)

theorem Coreflects.change {u : F.h.obj Y ⟶ X} (r : F.Coreflects u) :
    F'.Coreflects (Y := G.obj Y) (e.inv.app Y ≫ H.map u) := by
  have t Z : Function.Bijective
      (fun f : G.obj Z ⟶ G.obj Y => F'.h.map f ≫ e.inv.app Y ≫ H.map u) := by
    rw [← (ff G Z Y).of_comp_iff]

    have k (f : Z ⟶ Y) :
        F'.h.map (G.map f) ≫ e.inv.app Y ≫ H.map u =
        e.inv.app Z ≫ H.map (F.h.map f ≫ u) := by
      rw [H.map_comp]
      exact e.inv.naturality_assoc f _
    simp only [Function.comp_def,k]
    exact (e.app Z).homFromEquiv.bijective.comp ((ff H _ _).comp (r Z))
  intro Z
  exact cotest _ (G.objObjPreimageIso Z) (t _)

include e
theorem HasReflection.change (r : F.HasReflection X) : F'.HasReflection (H.obj X) := by
  obtain ⟨_,_,r⟩ := r; exact ⟨_,_,r.change G H e⟩

theorem HasCoreflection.change (r : F.HasCoreflection X) : F'.HasCoreflection (H.obj X) := by
  obtain ⟨_,_,r⟩ := r; exact ⟨_,_,r.change G H e⟩

end Strict
end OAI.NumberTheory.Langlands.DG
