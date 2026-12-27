module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBox

/-!
# Products with singletons

The canonical comparison is identity termwise.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace BoxCat

/-- Box with fixed right factor (definitionally `Prod.sectL C Y`). -/
@[instance_reducible] def right (C : Type u) [Category.{v} C] (Y : C') : C ⥤ C × C' where
  obj X := (X,Y)
  map f := Prod.mkHom f (𝟙 Y)
  map_id _ := rfl
  map_comp _ _ := Prod.hom_ext rfl (Category.id_comp _).symm

/-- Box with fixed left factor. -/
@[instance_reducible] def left (X : C) (C' : Type u') [Category.{v'} C'] : C' ⥤ C × C' where
  obj Y := (X,Y)
  map f := Prod.mkHom (𝟙 X) f
  map_id _ := rfl
  map_comp _ _ := Prod.hom_ext (Category.id_comp _).symm rfl

@[instance_reducible] def rightMap (C : Type u) [Category.{v} C] {Y Y' : C'} (g : Y ⟶ Y') :
    right C Y ⟶ right C Y' where
  app X := Prod.mkHom (𝟙 X) g
  naturality _ _ _ := Prod.hom_ext (by simp [right]) (by simp [right])

@[instance_reducible] def leftMap {X X' : C} (f : X ⟶ X') (C' : Type u') [Category.{v'} C'] :
    left X C' ⟶ left X' C' where
  app Y := Prod.mkHom f (𝟙 Y)
  naturality _ _ _ := Prod.hom_ext (by simp [left]) (by simp [left])

end BoxCat

namespace Dia

open DMat

lemma δ_of (X : C) : (of X).δ = 0 := rfl
lemma deg_of (X : C) (i) : (of X).deg i = 0 := rfl

section Box

open BoxCat

variable {D D' : Dia C} {E E' : Dia C'} {k : ℤ}
  {X X' : C} {Y Y' : C'}

@[instance_reducible] def boxOf (D : Dia C) (Y : C') :
    (D.box (of Y)).Iso (D.map (right C Y)) :=
  Iso.ofMat (.quick₀ (single Prod.fst fun _ => 𝟙 _) (Deg.single fun _ => rfl) (by
    funext ⟨i,j⟩
    simp +instances [-prod_comp, -prod_id, seq_apply, δ_box_apply, δ_of, δ_map, DMat.map_apply]
    rfl))
    (single (fun i => (i,())) fun _ => 𝟙 _) (Deg.single fun i => by
      change D.deg i = D.deg i + 0 + 0
      simp)
    (by funext i; simp +instances [-prod_comp, -prod_id, seq_apply]; rfl)
    (by funext i; simp +instances [-prod_comp, -prod_id, seq_apply])

@[instance_reducible] def ofBox (X : C) (E : Dia C') :
    ((of X).box E).Iso (E.map (left X C')) :=
  Iso.ofMat (.quick₀ (single Prod.snd fun _ => 𝟙 _)
    (Deg.single fun i => by change 0 + E.deg i.2 = E.deg i.2 + 0; simp) (by
      funext ⟨i,j⟩
      simp +instances [-prod_comp, -prod_id, seq_apply, δ_box_apply,
        δ_of, deg_of, δ_map, DMat.map_apply]
      rfl))
    (single (fun j => ((),j)) fun _ => 𝟙 _) (Deg.single fun j => by
      change E.deg j = 0 + E.deg j + 0
      simp)
    (by funext i; simp +instances [-prod_comp, -prod_id, seq_apply]; rfl)
    (by funext i; simp +instances [-prod_comp, -prod_id, seq_apply])

lemma boxOf_hom (D : Dia C) (Y : C') (i) :
    (D.boxOf Y).hom.mat i = Word.single ⟨i.1, 𝟙 _⟩ := rfl

lemma boxOf_inv (D : Dia C) (Y : C') (i) :
    (D.boxOf Y).inv.mat i = Word.single ⟨(i,()), 𝟙 _⟩ := rfl

lemma ofBox_hom (X : C) (E : Dia C') (j) :
    (ofBox X E).hom.mat j = Word.single ⟨j.2, 𝟙 _⟩ := rfl

lemma ofBox_inv (X : C) (E : Dia C') (j) :
    (ofBox X E).inv.mat j = Word.single ⟨((),j), 𝟙 _⟩ := rfl

lemma boxOf_eq (X : C) (Y : C') : (of X).boxOf Y = ofBox X (of Y) := rfl

@[instance_reducible] def Hom.boxLeft (g : E.Hom E' k) (D : Dia C) :
    (D.box E).Hom (D.box E') k :=
  (D.id.boxDeg g).rez _ (zero_add k)

@[instance_reducible] def Hom.boxRight (f : D.Hom D' k) (E : Dia C') :
    (D.box E).Hom (D'.box E) k :=
  (f.boxDeg E.id).rez _ (add_zero k)

@[simp] lemma Hom.mat_boxLeft (g : E.Hom E' k) (D : Dia C) :
    (g.boxLeft D).mat = DMat.box D.deg k (DMat.id D.X) g.mat := rfl

@[simp] lemma Hom.mat_boxRight (f : D.Hom D' k) (E : Dia C') :
    (f.boxRight E).mat = DMat.box D'.deg 0 f.mat (DMat.id E.X) := rfl

lemma boxOf_natural (f : D.Hom D' k) (Y : C') :
    f.boxRight (of Y) ≫ᵈ (D'.boxOf Y).hom =
      (f.map (right C Y)).pre (D.boxOf Y).hom := by
  apply Hom.ext
  funext ⟨i,j⟩
  simp +instances [-prod_comp, -prod_id, seq_apply, box_id_right,
    DMat.map_apply, boxOf_hom]
  rfl

lemma ofBox_natural (X : C) (g : E.Hom E' k) :
    g.boxLeft (of X) ≫ᵈ (ofBox X E').hom =
      (g.map (left X C')).pre (ofBox X E).hom := by
  apply Hom.ext
  funext ⟨i,j⟩
  simp +instances [-prod_comp, -prod_id, seq_apply, box_id_left, deg_of,
    DMat.map_apply, ofBox_hom]
  rfl

lemma boxOf_natural_of (D : Dia C) (g : Y ⟶ Y') :
    D.id.box (ofHom g) ≫ᵈ (D.boxOf Y').hom =
      (D.boxOf Y).hom ≫ᵈ D.nat (rightMap C g) := by
  apply Hom.ext
  funext ⟨i,j⟩
  simp +instances [-prod_comp, -prod_id, seq_apply, box_apply₀,
    DMat.nat, boxOf_hom, mat_ofHom]
  rfl

lemma ofBox_natural_of (f : X ⟶ X') (E : Dia C') :
    (ofHom f).box E.id ≫ᵈ (ofBox X' E).hom =
      (ofBox X E).hom ≫ᵈ E.nat (leftMap f C') := by
  apply Hom.ext
  funext ⟨i,j⟩
  simp +instances [-prod_comp, -prod_id, seq_apply, box_apply₀,
    DMat.nat, ofBox_hom, mat_ofHom]
  rfl

end Box
end Dia

namespace ProdCat

variable [ProdCat C] {X X' Y Y' : C}

@[instance_reducible] def rightMap (g : Y ⟶ Y') :
    right Y ⟶ right Y' where
  app X := pm (𝟙 X) g
  naturality _ _ _ := by simp [right]

@[instance_reducible] def leftMap (f : X ⟶ X') :
    left X ⟶ left X' where
  app Y := pm f (𝟙 Y)
  naturality _ _ _ := by simp [left]

end ProdCat

namespace Dia

open ProdCat

variable [ProdCat C] {D D' E E' : Dia C} {k : ℤ}
  {X X' Y Y' : C}

@[instance_reducible] def tensorOf (D : Dia C) (Y : C) :
    (D.tensor (of Y)).Iso (D.map (right Y)) :=
  (D.boxOf Y).map (product C)

@[instance_reducible] def ofTensor (X : C) (E : Dia C) :
    ((of X).tensor E).Iso (E.map (left X)) :=
  (ofBox X E).map (product C)

/-- Product of singletons. -/
abbrev ofProd (X Y : C) : ((of X).tensor (of Y)).Iso (of (X ×ᶜ Y)) :=
  tensorOf (of X) Y

lemma tensorOf_eq (X Y : C) : tensorOf (of X) Y = ofTensor X (of Y) := rfl

private lemma ofRow {X Y : C} {J : Type} (Z : J → C) (j : J)
    (f : (X ×ᶜ Y ⟶ X ×ᶜ Y) → (X ×ᶜ Y ⟶ Z j)) :
    (Word.single ⟨j, f (pm (𝟙 X) (𝟙 Y))⟩ : Word (Σ i, X ×ᶜ Y ⟶ Z i)) =
      Word.single ⟨j, f (𝟙 _)⟩ := by rw [pm_id]

lemma tensorOf_hom (D : Dia C) (Y : C) (i) :
    (D.tensorOf Y).hom.mat i = Word.single ⟨i.1, 𝟙 _⟩ := by
  exact ofRow (X := D.X i.1) (Y := Y) (D.map (right Y)).X i.1 (fun s => s)

lemma tensorOf_inv (D : Dia C) (Y : C) (i) :
    (D.tensorOf Y).inv.mat i = Word.single ⟨(i,()), 𝟙 _⟩ :=
  ofRow (X := D.X i) (Y := Y) (D.tensor (of Y)).X (i,()) (fun s => s)

lemma ofTensor_hom (X : C) (E : Dia C) (j) :
    (ofTensor X E).hom.mat j = Word.single ⟨j.2, 𝟙 _⟩ :=
  ofRow (X := X) (Y := E.X j.2) (E.map (left X)).X j.2 (fun s => s)

lemma ofTensor_inv (X : C) (E : Dia C) (j) :
    (ofTensor X E).inv.mat j = Word.single ⟨((),j), 𝟙 _⟩ :=
  ofRow (X := X) (Y := E.X j) ((of X).tensor E).X ((),j) (fun s => s)

omit [ProdCat C] in
@[simp] lemma Hom.map_pre (g : E.Hom D' k) (f : D ⟶ᵈ E) (F : C ⥤ C') :
    (g.pre f).map F = (g.map F).pre (f.map F) :=
  Hom.ext (DMat.map_seq ..)

lemma tensorOf_natural (f : D.Hom D' k) (Y : C) :
    f.tensorRight (of Y) ≫ᵈ (D'.tensorOf Y).hom =
      (f.map (right Y)).pre (D.tensorOf Y).hom := by
  have h := congrArg (fun t => Hom.map t (product C)) (boxOf_natural f Y)
  simpa only [Hom.map_post, Hom.map_pre] using! h

lemma ofTensor_natural (X : C) (g : E.Hom E' k) :
    g.tensorLeft (of X) ≫ᵈ (ofTensor X E').hom =
      (g.map (left X)).pre (ofTensor X E).hom := by
  have h := congrArg (fun t => Hom.map t (product C)) (ofBox_natural X g)
  simpa only [Hom.map_post, Hom.map_pre] using! h

lemma tensorOf_natural_of (D : Dia C) (g : Y ⟶ Y') :
    D.id.tensor (ofHom g) ≫ᵈ (D.tensorOf Y').hom =
      (D.tensorOf Y).hom ≫ᵈ D.nat (rightMap g) := by
  have h := congrArg (fun t => Hom.map t (product C)) (boxOf_natural_of D g)
  simpa only [Hom.map_post] using! h

lemma ofTensor_natural_of (f : X ⟶ X') (E : Dia C) :
    (ofHom f).tensor E.id ≫ᵈ (ofTensor X' E).hom =
      (ofTensor X E).hom ≫ᵈ E.nat (leftMap f) := by
  have h := congrArg (fun t => Hom.map t (product C)) (ofBox_natural_of f E)
  simpa only [Hom.map_post] using! h

lemma ofProd_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (ofHom f).tensor (ofHom g) ≫ᵈ (ofProd X' Y').hom =
      (ofProd X Y).hom ≫ᵈ ofHom (pm f g) := by
  apply Hom.ext
  funext i
  simp +instances [ofProd, tensorOf_hom, DMat.seq_apply, DMat.tensor_apply₀, mat_ofHom]

end Dia

variable [ProdCat C] [ProdCat C'] (F : C ⥤ C')

namespace ProdCat

def cmpRight (Y : C) : right Y ⋙ F ⟶ F ⋙ right (F.obj Y) where
  app X := cmp F X Y
  naturality _ _ f := by simpa using! cmp_natural F f (𝟙 Y)

def cmpLeft (X : C) : left X ⋙ F ⟶ F ⋙ left (F.obj X) where
  app Y := cmp F X Y
  naturality _ _ f := by simpa using! cmp_natural F (𝟙 X) f

end ProdCat

namespace Dia

open ProdCat

omit [ProdCat C'] in
private lemma slot_id {I : Type} {j : I} {A : C'} {B : I → C'} (f : A ⟶ B j) :
    (Word.single ⟨j, f ≫ 𝟙 _⟩ : Word (Σ i, A ⟶ B i)) = Word.single ⟨j, 𝟙 _ ≫ f⟩ := by
  simp

lemma tensorCmp_of (D : Dia C) (Y : C) (F : C ⥤ C') :
    D.tensorCmp (of Y) F ≫ᵈ ((D.map F).tensorOf (F.obj Y)).hom =
      (D.tensorOf Y).hom.map F ≫ᵈ D.nat (cmpRight F Y) := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply, mat_tensorCmp, DMat.cmp,
    DMat.map_apply, tensorOf_hom, DMat.nat]
  exact slot_id (j := i.1) (B := fun j => F.obj (D.X j) ×ᶜ F.obj Y)
    (ProdCat.cmp F (D.X i.1) Y)

lemma of_tensorCmp (X : C) (E : Dia C) (F : C ⥤ C') :
    (of X).tensorCmp E F ≫ᵈ (ofTensor (F.obj X) (E.map F)).hom =
      (ofTensor X E).hom.map F ≫ᵈ E.nat (cmpLeft F X) := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply, mat_tensorCmp, DMat.cmp,
    DMat.map_apply, ofTensor_hom, DMat.nat]
  exact slot_id (j := i.2) (B := fun j => F.obj X ×ᶜ F.obj (E.X j))
    (ProdCat.cmp F X (E.X i.2))

lemma tensorCmp_ofProd (X Y : C) (F : C ⥤ C') :
    (of X).tensorCmp (of Y) F ≫ᵈ (ofProd (F.obj X) (F.obj Y)).hom =
      (ofProd X Y).hom.map F ≫ᵈ ofHom (ProdCat.cmp F X Y) :=
  tensorCmp_of (of X) Y F

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
