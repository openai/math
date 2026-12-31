module

public import OAI.NumberTheory.Langlands.DG.Cat
public import Mathlib.CategoryTheory.Linear.LinearFunctor

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open CategoryTheory

instance (C : DGCat) : Linear ℚ C.Obj where
  homModule _ _ := inferInstance
  smul_comp X _ _ r f g :=
    (Preadditive.rightComp X g).toRatLinearMap.map_smul r f
  comp_smul _ _ Z f r g :=
    (Preadditive.leftComp Z f).toRatLinearMap.map_smul r g

instance {C : DGCat.{u}} {D : DGCat.{v}} (F : Strict C D) : F.h.Additive where
  map_add {X Y} f g := by
    obtain ⟨f,rfl⟩ := C.π_surjective f
    obtain ⟨g,rfl⟩ := C.π_surjective g
    rw [← map_add, F.h_map_π, F.h_map_π, F.h_map_π]
    have h : F.zmap (f + g) = F.zmap f + F.zmap g :=
      Subtype.ext (map_add F.map.val _ _)
    rw [h]
    exact map_add D.π _ _

end OAI.NumberTheory.Langlands.DG
