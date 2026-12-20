module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.PocketAdd

/-! Functoriality of the pocket of a group. -/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.FunctionFieldBSD La Sel

namespace OAI.NumberTheory.Transcendence.AGp

variable {p : ℕ} [Fact p.Prime] {A B C : AGp (Sp (G p))}

instance : Pocket.SameBase A.pocket B.pocket := ⟨fun _ => rfl⟩

@[simp] lemma id_pocket : Hom.pocket (𝟙 A) = .id _ := rfl

@[simp] lemma comp_pocket (f : A ⟶ B) (g : B ⟶ C) :
    Hom.pocket (f ≫ g) = g.pocket.comp f.pocket := rfl

@[simp] lemma zero_pocket : Hom.pocket (0 : A ⟶ B) = 0 := rfl

@[simp] lemma add_pocket (f g : A ⟶ B) :
    Hom.pocket (f + g) = f.pocket + g.pocket := rfl

@[simp] lemma neg_pocket (f : A ⟶ B) :
    Hom.pocket (-f) = -f.pocket := rfl

@[simp] lemma sub_pocket (f g : A ⟶ B) :
    Hom.pocket (f - g) = f.pocket - g.pocket := rfl

@[simp] lemma nsmul_pocket (n : ℕ) (f : A ⟶ B) :
    Hom.pocket (n • f) = n • f.pocket := rfl

@[simp] lemma zsmul_pocket (n : ℤ) (f : A ⟶ B) :
    Hom.pocket (n • f) = n • f.pocket := rfl


instance : Pocket.SameBase A.pocketG B.pocketG := ⟨fun _ => rfl⟩

@[simp] lemma id_pocketG : Hom.pocketG (𝟙 A) = .id _ := rfl

@[simp] lemma comp_pocketG (f : A ⟶ B) (g : B ⟶ C) :
    Hom.pocketG (f ≫ g) = g.pocketG.comp f.pocketG := rfl

@[simp] lemma zero_pocketG : Hom.pocketG (0 : A ⟶ B) = 0 := rfl

@[simp] lemma add_pocketG (f g : A ⟶ B) :
    Hom.pocketG (f + g) = f.pocketG + g.pocketG := rfl

@[simp] lemma neg_pocketG (f : A ⟶ B) :
    Hom.pocketG (-f) = -f.pocketG := rfl

@[simp] lemma sub_pocketG (f g : A ⟶ B) :
    Hom.pocketG (f - g) = f.pocketG - g.pocketG := rfl

@[simp] lemma nsmul_pocketG (n : ℕ) (f : A ⟶ B) :
    Hom.pocketG (n • f) = n • f.pocketG := rfl

@[simp] lemma zsmul_pocketG (n : ℤ) (f : A ⟶ B) :
    Hom.pocketG (n • f) = n • f.pocketG := rfl


lemma pocketBase_natural (f : A ⟶ B) :
    f.pocketG.arrow.comp A.pocketBase = B.pocketBase.comp f.pocket.arrow :=
  Pocket.Arrow.ext (et_etPull _ _ _ (Category.comp_id _))
    (fun v => et_etPull _ _ _ (congrArg Scheme.pt.hom (tip_map_cL p v)))

lemma pocketFrob_natural (f : A ⟶ B) :
    f.pocketG.arrow.comp A.pocketFrob = B.pocketFrob.comp f.pocketG.arrow :=
  Pocket.Arrow.ext (et_etPull _ _ _ (by rw [← Sp.map_comp, φG_comp_cG]))
    (fun v => et_etPull _ _ _ (congrArg Scheme.pt.hom (tipg_map_φL p v)))

end OAI.NumberTheory.Transcendence.AGp
