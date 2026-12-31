module

public import Mathlib.CategoryTheory.Iso

/-! Arrows identified by changing endpoints. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Fock

open CategoryTheory

variable {C : Type*} [Category* C] {X Y Z X' Y' Z' X'' Y'' : C}

def Through (p : X ≅ X') (q : Y ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  f ≫ q.hom = p.hom ≫ g

namespace Through

variable {p : X ≅ X'} {q : Y ≅ Y'} {r : Z ≅ Z'}
    {f : X ⟶ Y} {g : X' ⟶ Y'}

lemma eq (h : Through p q f g) : f ≫ q.hom = p.hom ≫ g := h

lemma id (p : X ≅ X') : Through p p (𝟙 X) (𝟙 X') :=
  (Category.id_comp _).trans (Category.comp_id _).symm

lemma refl (f : X ⟶ Y) : Through (Iso.refl _) (Iso.refl _) f f :=
  (Category.comp_id _).trans (Category.id_comp _).symm

lemma unique {f'} (h : Through p q f g) (k : Through p q f' g) : f = f' :=
  (cancel_mono q.hom).mp (h.eq.trans k.eq.symm)

lemma symm (h : Through p q f g) : Through p.symm q.symm g f := by
  apply (cancel_epi p.hom).mp
  rw [← Category.assoc, ← h.eq, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id,
    Iso.symm_hom, Iso.hom_inv_id_assoc]

lemma trans {p' : X' ≅ X''} {q' : Y' ≅ Y''} {g'}
    (h : Through p q f g) (k : Through p' q' g g') :
    Through (p ≪≫ p') (q ≪≫ q') f g' := by
  rw [Through, Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h.eq, Category.assoc,
    k.eq, Category.assoc]

lemma comp {a : Y ⟶ Z} {b : Y' ⟶ Z'}
    (h : Through p q f g) (k : Through q r a b) : Through p r (f ≫ a) (g ≫ b) := by
  rw [Through, Category.assoc, k.eq, ← Category.assoc, h.eq, Category.assoc]

lemma of_right {p' : X' ≅ X''} {q' : Y' ≅ Y''} {g'}
    (h : Through (p ≪≫ p') (q ≪≫ q') f g') (k : Through p' q' g g') :
    Through p q f g := by simpa using h.trans k.symm

lemma of_left {p' : X' ≅ X''} {q' : Y' ≅ Y''} {g'}
    (h : Through (p ≪≫ p') (q ≪≫ q') f g') (k : Through p q f g) :
    Through p' q' g g' := by simpa using k.symm.trans h

lemma via (p : X ≅ X') (q : Y ≅ Y') (g : X' ⟶ Y') :
    Through p q (p.hom ≫ g ≫ q.inv) g := by simp [Through]

lemma map {D : Type*} [Category* D] (F : C ⥤ D) (h : Through p q f g) :
    Through (F.mapIso p) (F.mapIso q) (F.map f) (F.map g) :=
  (F.map_comp _ _).symm.trans ((congrArg F.map h.eq).trans (F.map_comp _ _))

end Through
end OAI.NumberTheory.Langlands.Fock
