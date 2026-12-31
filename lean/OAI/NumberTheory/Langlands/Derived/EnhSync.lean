module

public import OAI.NumberTheory.Langlands.Derived.Sync.Devissage
public import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.DGCat.TR
import Mathlib.CategoryTheory.HomCongr

/-! Synchronization for enhanced functors. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

open DG

private lemma change_bij {C D : Type} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X Y : C) :
    BijHom F X Y ↔ BijHom G X Y := by
  let L := Iso.homCongr (e.app X) (e.app Y)
  have h : G.map (X := X) (Y := Y) = L ∘ F.map := by
    funext f
    change G.map f = (e.app X).inv ≫ F.map f ≫ (e.app Y).hom
    simp
  unfold BijHom
  rw [h, L.bijective.of_comp_iff']

private lemma map_bij {C : Type} [Category C] (S : C ⥤ C) [S.IsEquivalence] (X Y) :
    Function.Bijective (S.map (X := X) (Y := Y)) :=
  ⟨S.map_injective, S.map_surjective⟩

private lemma shift_bij {C D : Type} [Category C] [Category D] {F : C ⥤ D}
    {S : C ⥤ C} {T : D ⥤ D} [S.IsEquivalence] [T.IsEquivalence]
    (e : S ⋙ F ≅ F ⋙ T) (X Y : C) :
    BijHom F X Y ↔ BijHom F (S.obj X) (S.obj Y) := calc
  _ ↔ BijHom (F ⋙ T) X Y := ((map_bij T _ _).of_comp_iff' F.map).symm
  _ ↔ BijHom (S ⋙ F) X Y := (change_bij e X Y).symm
  _ ↔ _ := (map_bij S _ _).of_comp_iff F.map

lemma sync {C D : DGCat.{0}} [Stable C] [Stable D] (F : Enh C D) :
    Sync (C := C.triCat) (D := D.triCat) F.h where
  exact := F.exact
  bij {X Y _ _} sx sy :=
    (shift_bij (F.shiftIso 1) X Y).trans (bijHom_iso F.h
      ((C.shift X 1).susp.iso sx).some ((C.shift Y 1).susp.iso sy).some)

end OAI.NumberTheory.Langlands.Derived
