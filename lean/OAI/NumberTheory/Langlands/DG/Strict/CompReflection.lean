module

public import OAI.NumberTheory.Langlands.DG.Strict.Reflection

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Strict

open CategoryTheory

variable {C : DGCat} {D : DGCat} {E : DGCat} {F : Strict D C} {G : Strict E D}
    {X : C.Obj} {Y : D.Obj} {Z : E.Obj} {u : X ⟶ F.h.obj Y}

theorem Reflects.comp_iff (r : F.Reflects u) (v : Y ⟶ G.h.obj Z) :
    (F.comp G).Reflects (Y := Z) (u ≫ F.h.map v) ↔ G.Reflects v := by
  refine forall_congr' (fun W => ?_)
  have e : (fun f : Z ⟶ W => (u ≫ F.h.map v) ≫ (F.comp G).h.map f) =
      (fun g => u ≫ F.h.map g) ∘ (fun f => v ≫ G.h.map f) :=
    funext (fun f => by rw [comp_h_map,Function.comp_apply,F.h.map_comp,Category.assoc])
  rw [e]
  exact (r _).of_comp_iff' _

theorem Reflects.more (r : F.Reflects u) (h : (F.comp G).HasReflection X) :
    G.HasReflection Y := by
  obtain ⟨Z,x,h⟩ := h
  obtain ⟨v,rfl⟩ := r.desc (Z := G.h.obj Z) x
  exact ⟨_,_,(r.comp_iff v).mp h⟩

theorem HasReflection.comp (r : F.HasReflection X) (h : ∀ Y, G.HasReflection Y) :
    (F.comp G).HasReflection X := by
  obtain ⟨Y,_,r⟩ := r
  obtain ⟨_,v,t⟩ := h Y
  exact ⟨_,_,(r.comp_iff v).mpr t⟩

theorem Coreflects.comp_iff {u : F.h.obj Y ⟶ X} (r : F.Coreflects u) (v : G.h.obj Z ⟶ Y) :
    (F.comp G).Coreflects (Y := Z) (F.h.map v ≫ u) ↔ G.Coreflects v := by
  refine forall_congr' (fun W => ?_)
  have e : (fun f : W ⟶ Z => (F.comp G).h.map f ≫ F.h.map v ≫ u) =
      (fun g => F.h.map g ≫ u) ∘ (fun f => G.h.map f ≫ v) :=
    funext (fun f => by rw [comp_h_map,Function.comp_apply,F.h.map_comp,Category.assoc])
  rw [e]
  exact (r _).of_comp_iff' _

theorem HasCoreflection.comp (r : F.HasCoreflection X) (h : ∀ Y, G.HasCoreflection Y) :
    (F.comp G).HasCoreflection X := by
  obtain ⟨Y,_,r⟩ := r
  obtain ⟨_,v,t⟩ := h Y
  exact ⟨_,_,(r.comp_iff v).mpr t⟩

end Strict
end OAI.NumberTheory.Langlands.DG
