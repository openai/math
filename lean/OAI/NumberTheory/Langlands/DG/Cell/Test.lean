module

public import OAI.NumberTheory.Langlands.DG.DGCat.CycleComp
public import OAI.NumberTheory.Langlands.DG.Weak

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell


open CategoryTheory

variable {C : DGCat} {D : DGCat} (F : Strict C D)
  {X Y : C.Obj} {W Z : D.Obj}

/-- Chain map for testing a universal arrow. -/
abbrev unitTest (v : D.Z W (F.obj X)) (Y) :
    Chain (C.hom X Y) (D.hom W (F.obj Y)) :=
  (D.preChain v _).comp F.map

abbrev counitTest (v : D.Z (F.obj X) W) (Y) :
    Chain (C.hom Y X) (D.hom (F.obj Y) W) :=
  (D.postChain v _).comp F.map

theorem unit_zero (v : D.Z W (F.obj X)) (Y) :
    Function.Bijective ((unitTest F v Y).homology 0) ↔
    Function.Bijective (fun f : X ⟶ Y => D.π v ≫ F.h.map f) := by
  change Function.Bijective (unitTest F v Y).arr ↔ _
  have e : ⇑(unitTest F v Y).arr = fun f => D.π v ≫ F.h.map f := by
    funext f
    obtain ⟨f,rfl⟩ := C.π_surjective f
    rfl
  rw [e]

theorem counit_zero (v : D.Z (F.obj X) W) (Y) :
    Function.Bijective ((counitTest F v Y).homology 0) ↔
    Function.Bijective (fun f : Y ⟶ X => F.h.map f ≫ D.π v) := by
  change Function.Bijective (counitTest F v Y).arr ↔ _
  have e : ⇑(counitTest F v Y).arr = fun f => F.h.map f ≫ D.π v := by
    funext f
    obtain ⟨f,rfl⟩ := C.π_surjective f
    rfl
  rw [e]


variable {F}

theorem iso_unit {u : W ⟶ F.obj X} {v : Z ⟶ F.obj Y}
    {a : W ⟶ Z} {b : X ⟶ Y} (e : a ≫ v = u ≫ F.h.map b) (ha : IsIso a)
    (i : Function.Bijective (fun f : X ⟶ X => u ≫ F.h.map f))
    (j : Function.Bijective (fun f : Y ⟶ X => v ≫ F.h.map f))
    (k : Function.Bijective (fun f : Y ⟶ Y => v ≫ F.h.map f)) :
    IsIso b := by
  obtain ⟨c,h⟩ := j.surjective (inv a ≫ u)
  change v ≫ F.h.map c = _ at h
  refine ⟨c,i.injective ?_,k.injective ?_⟩
  · erw [Functor.map_comp,F.h.map_id,Category.comp_id,← Category.assoc,← e,
        Category.assoc,h,IsIso.hom_inv_id_assoc]
  · erw [Functor.map_comp,F.h.map_id,Category.comp_id,← Category.assoc,h,
        Category.assoc,← e,IsIso.inv_hom_id_assoc]

theorem iso_counit {u : F.obj X ⟶ W} {v : F.obj Y ⟶ Z}
    {a : W ⟶ Z} {b : X ⟶ Y} (e : F.h.map b ≫ v = u ≫ a) (ha : IsIso a)
    (i : Function.Bijective (fun f : X ⟶ X => F.h.map f ≫ u))
    (j : Function.Bijective (fun f : Y ⟶ X => F.h.map f ≫ u))
    (k : Function.Bijective (fun f : Y ⟶ Y => F.h.map f ≫ v)) :
    IsIso b := by

  obtain ⟨c,h⟩ := j.surjective (v ≫ inv a)
  change F.h.map c ≫ u = _ at h
  refine ⟨c,i.injective ?_,k.injective ?_⟩
  · erw [Functor.map_comp,F.h.map_id,Category.id_comp, Category.assoc,h,
      ← Category.assoc,e,Category.assoc,IsIso.hom_inv_id, Category.comp_id]
  · erw [Functor.map_comp,F.h.map_id,Category.id_comp, Category.assoc,e,
      ← Category.assoc,h,Category.assoc,IsIso.inv_hom_id, Category.comp_id]

end Cell
end OAI.NumberTheory.Langlands.DG
