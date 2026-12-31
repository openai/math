module

public import OAI.NumberTheory.Langlands.DG.Strict.CompReflection
public import OAI.NumberTheory.Langlands.DG.Strict.Adjoint

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Strict

open CategoryTheory

variable {C D E : DGCat}

theorem rightAdj_iff (F : Strict C D) : F.h.IsRightAdjoint ↔ ∀ X, F.HasReflection X := by
  constructor
  · intro _ X
    exact ⟨_, _, F.reflects_unit (Adjunction.ofIsRightAdjoint F.h) X⟩
  · intro h
    choose Y u r using h
    let e (X : D.Obj) (Z : C.Obj) : (Y X ⟶ Z) ≃ (X ⟶ F.h.obj Z) :=
      Equiv.ofBijective _ (r X Z)
    have nat X Z Z' g f : e X Z' (f ≫ g) = e X Z f ≫ F.h.map g := by
      change u X ≫ F.h.map _ = (u X ≫ F.h.map _) ≫ _
      rw [F.h.map_comp, Category.assoc]
    exact ⟨_, ⟨Adjunction.adjunctionOfEquivLeft e nat⟩⟩

theorem leftAdj_iff (F : Strict C D) : F.h.IsLeftAdjoint ↔ ∀ X, F.HasCoreflection X := by
  constructor
  · intro _ X
    exact ⟨_, _, F.coreflects_counit (Adjunction.ofIsLeftAdjoint F.h) X⟩
  · intro h
    choose Y u r using h
    let e (Z : C.Obj) (X : D.Obj) : (F.h.obj Z ⟶ X) ≃ (Z ⟶ Y X) :=
      (Equiv.ofBijective _ (r X Z)).symm

    have nat Z' Z X f g : e Z' X (F.h.map f ≫ g) = f ≫ e Z X g := by
      obtain ⟨g,rfl⟩ := (e Z X).symm.surjective g
      rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
      change F.h.map _ ≫ F.h.map _ ≫ u X = F.h.map _ ≫ u X
      rw [F.h.map_comp, Category.assoc]
    exact ⟨_, ⟨Adjunction.adjunctionOfEquivRight e nat⟩⟩

/-- Both adjoints exist. -/
structure Both (F : Strict C D) : Prop where
  reflect (X) : F.HasReflection X
  coreflect (X) : F.HasCoreflection X

variable {F : Strict C D} {G : Strict D E}

theorem Both.right (h : F.Both) : F.h.IsRightAdjoint := F.rightAdj_iff.mpr h.reflect
theorem Both.left (h : F.Both) : F.h.IsLeftAdjoint := F.leftAdj_iff.mpr h.coreflect

theorem Both.comp (g : G.Both) (f : F.Both) : (G.comp F).Both :=
  ⟨fun X => (g.reflect X).comp f.reflect, fun X => (g.coreflect X).comp f.coreflect⟩

theorem Both.post [Stable C] (f : F.Both) (K : Shape) : (F.post K).Both :=
  ⟨fun _ => hasReflection_diag (fun _ => f.reflect _),
    fun _ => hasCoreflection_diag (fun _ => f.coreflect _)⟩

theorem both_equiv (h : F.h.IsEquivalence) : F.Both :=
  ⟨F.rightAdj_iff.mp F.h.asEquivalence.isRightAdjoint_functor,
    F.leftAdj_iff.mp F.h.asEquivalence.isLeftAdjoint_functor⟩

end Strict
end OAI.NumberTheory.Langlands.DG
