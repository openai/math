module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Davit
public import Mathlib.CategoryTheory.EssentialImage
import OAI.NumberTheory.Langlands.TriCat.StableImage
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom.Tight

/-! A full functor can be lifted to an effective walk. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open _root_.CategoryTheory UpperHalfPlane

variable {X Y Z : Davit}

def Gait (X Y : Davit) (F : X.dial.C.Obj ⥤ Y.dial.C.Obj) : Prop :=
  ∃ L : X.Act ⥤ Y.Act, TriCat.Exact L ∧ X.loom.Passes Y.loom L ∧
    Nonempty (L ⋙ Y.enter ≅ X.enter ⋙ F)

namespace Gait

variable {F : X.dial.C.Obj ⥤ Y.dial.C.Obj}

lemma of_iso {F' : X.dial.C.Obj ⥤ Y.dial.C.Obj} (h : Gait X Y F) (e : F ≅ F') :
    Gait X Y F' := by
  obtain ⟨L, p, g, ⟨i⟩⟩ := h
  exact ⟨L, p, g, ⟨i ≪≫ Functor.isoWhiskerLeft _ e⟩⟩

lemma comp {G : Y.dial.C.Obj ⥤ Z.dial.C.Obj} (h : Gait X Y F) (k : Gait Y Z G) :
    Gait X Z (F ⋙ G) := by
  obtain ⟨L, p, g, ⟨i⟩⟩ := h
  obtain ⟨M, q, f, ⟨j⟩⟩ := k
  exact ⟨L ⋙ M, p.comp q, g.comp f, ⟨Functor.associator .. ≪≫
    Functor.isoWhiskerLeft _ j ≪≫ (Functor.associator ..).symm ≪≫
    Functor.isoWhiskerRight i _ ≪≫ Functor.associator ..⟩⟩

variable [Y.enter.Full] [Y.enter.Faithful]

lemma of_image {F : X.dial.C.triCat ⥤ Y.dial.C.triCat} (ex : TriCat.Exact F)
    (lift : ∀ v, Y.enter.essImage (F.obj (X.enter.obj v)))
    (pass : ∀ L : X.Act ⥤ Y.Act, TriCat.Exact L → (L ⋙ Y.enter ≅ X.enter ⋙ F) →
      X.loom.Passes Y.loom L) :
    Gait X Y F := by
  obtain ⟨L, ⟨i⟩⟩ : ∃ L : X.Act ⥤ Y.Act, Nonempty (L ⋙ Y.enter ≅ X.enter ⋙ F) :=
    ⟨_, ⟨Functor.essImage.liftFunctorCompIso _ _ lift⟩⟩
  have e : TriCat.Exact L := fun _ _ _ _ _ t =>
    (Y.view I).exact.reflect_tri ((((X.view I).exact.comp ex).of_iso i.symm) t)
  exact ⟨L, e, pass L e i, ⟨i⟩⟩

lemma pull {C : Type} [Category.{0} C] {L M : C ⥤ Y.Act}
    (α : (L ⋙ Y.enter) ⟶ (M ⋙ Y.enter)) :
    ∃ β : L ⟶ M, ∀ v, Y.enter.map (β.app v) = α.app v := by
  refine ⟨{ app := fun v => Y.enter.preimage (α.app v)
            naturality := ?_ }, fun v => Y.enter.map_preimage _⟩
  intro u v f
  apply Y.enter.map_injective
  rw [Y.enter.map_comp, Y.enter.map_comp, Y.enter.map_preimage, Y.enter.map_preimage]
  exact α.naturality f
