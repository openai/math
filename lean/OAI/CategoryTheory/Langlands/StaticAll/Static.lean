module

public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Basic.Countable.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Fixing countable diagrams
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands

open _root_.CategoryTheory Functor

variable {C : Type*} [Category* C]

/-- Fixes each countable diagram, up to iso.

"We get naturality for countably many arrows at a time." -/
def StaticAll (F : C ⥤ C) : Prop :=
  ∀ ⦃I : Type⦄ [SmallCategory I] [Countable I] [∀ a b : I, Countable (a ⟶ b)]
    (x : I ⥤ C), Nonempty (x ≅ x ⋙ F)

namespace StaticAll

variable {F G : C ⥤ C}

theorem iso (h : StaticAll F) (e : F ≅ G) : StaticAll G :=
  fun {_} _ _ _ x => ⟨(h x).some ≪≫ isoWhiskerLeft x e⟩

theorem arrow (h : StaticAll F) {X Y : C} (f : X ⟶ Y) :
    ∃ (u : X ≅ F.obj X) (v : Y ≅ F.obj Y), f ≫ v.hom = u.hom ≫ F.map f := by
  obtain ⟨i⟩ := h (I := Fin (1 + 1)) (ComposableArrows.mk₁ f)
  exact ⟨i.app 0, i.app 1, i.hom.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))⟩

theorem obj (h : StaticAll F) (X : C) : Nonempty (X ≅ F.obj X) :=
  let ⟨u,_⟩ := h.arrow (𝟙 X)
  ⟨u⟩

end StaticAll
end OAI.CategoryTheory.Langlands
