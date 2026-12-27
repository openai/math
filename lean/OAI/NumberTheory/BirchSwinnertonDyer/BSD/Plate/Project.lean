module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TensorOf
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Tensor with a singleton: projection, unitors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

open CategoryTheory.Limits

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Dia

variable {D E K L : Dia C} {k l m n : ℤ}

/-- Repackage a morphism with a propositionally equal matrix, to arrange defeqs. -/
@[instance_reducible] def Hom.copy (f : D.Hom E k) (a : DMat D.X E.X) (h : a = f.mat) :
    D.Hom E k :=
  .quick a (by rw [h]; exact f.deg) (by rw [h]; exact f.closed)

lemma Hom.copy_eq (f : D.Hom E k) (a : DMat D.X E.X) (h : a = f.mat) :
    f.copy a h = f :=
  Hom.ext h

@[instance_reducible] def Iso.copyHom (e : D.Iso E) (f : D ⟶ᵈ E) (h : f = e.hom) :
    D.Iso E :=
  .quick f e.inv (by rw [h, e.hom_inv]) (by rw [h, e.inv_hom])

end Dia

variable [ProdCat C] [ProdCat C'] [ProdCat C'']
variable {D D' D'' E E' E'' K K' L : Dia C} {k l n k' l' : ℤ}
variable {X X' Y Y' P : C}

namespace ProdCat

@[instance_reducible] def prLeft (Y : C) : right Y ⟶ 𝟭 C where
  app X := fst X Y
  naturality _ _ _ := pm_fst ..

@[instance_reducible] def prRight (X : C) : left X ⟶ 𝟭 C where
  app Y := snd X Y
  naturality _ _ _ := pm_snd ..

@[instance_reducible] def rightUnitor (t : IsTerminal P) : right P ≅ 𝟭 C where
  hom := prLeft P
  inv := {
    app X := fork (𝟙 X) (t.from X)
    naturality _ _ _ := by
      apply ext
      · simp [right]
      · exact t.hom_ext _ _
  }
  hom_inv_id := by
    ext X
    change fst X P ≫ fork (𝟙 X) (t.from X) = 𝟙 _
    exact ext (by simp) (t.hom_ext _ _)
  inv_hom_id := by ext; exact fork_fst ..

@[instance_reducible] def leftUnitor (t : IsTerminal P) : left P ≅ 𝟭 C where
  hom := prRight P
  inv := {
    app X := fork (t.from X) (𝟙 X)
    naturality _ _ _ := by
      apply ext
      · exact t.hom_ext _ _
      · simp [left]
  }
  hom_inv_id := by
    ext X
    change snd P X ≫ fork (t.from X) (𝟙 X) = 𝟙 _
    exact ext (t.hom_ext _ _) (by simp)
  inv_hom_id := by ext; exact fork_snd ..

end ProdCat

namespace Dia

open ProdCat

/-- Projection when the right factor is a singleton. -/
@[instance_reducible] def pr₁ (D : Dia C) (Y : C) : D.tensor (of Y) ⟶ᵈ D :=
  ((D.tensorOf Y).hom ≫ᵈ D.nat (prLeft Y)).copy
    (DMat.single Prod.fst fun i => fst (D.X i.1) Y) (by
      funext i
      simp +instances [DMat.seq_apply, tensorOf_hom, DMat.nat]
      rfl)

/-- Projection when the left factor is a singleton. -/
@[instance_reducible] def pr₂ (X : C) (E : Dia C) : (of X).tensor E ⟶ᵈ E :=
  ((ofTensor X E).hom ≫ᵈ E.nat (prRight X)).copy
    (DMat.single Prod.snd fun i => snd X (E.X i.2)) (by
      funext i
      simp +instances [DMat.seq_apply, ofTensor_hom, DMat.nat]
      rfl)

lemma pr₁_eq (D : Dia C) (Y : C) :
    D.pr₁ Y = (D.tensorOf Y).hom ≫ᵈ D.nat (prLeft Y) := by
  rw [pr₁, Hom.copy_eq]

lemma pr₂_eq (X : C) (E : Dia C) :
    pr₂ X E = (ofTensor X E).hom ≫ᵈ E.nat (prRight X) := by
  rw [pr₂, Hom.copy_eq]

lemma pr₁_of (X Y : C) :
    pr₁ (of X) Y = (ofProd X Y).hom ≫ᵈ ofHom (fst X Y) :=
  pr₁_eq _ Y

lemma pr₂_of (X Y : C) :
    pr₂ X (of Y) = (ofProd X Y).hom ≫ᵈ ofHom (snd X Y) :=
  pr₂_eq X _

lemma pr₁_row (D : Dia C) (Y : C) (i) :
    (D.pr₁ Y).mat i = Word.single ⟨i.1, fst (D.X i.1) Y⟩ := rfl

lemma pr₂_row (X : C) (E : Dia C) (i) :
    (pr₂ X E).mat i = Word.single ⟨i.2, snd X (E.X i.2)⟩ := rfl

lemma pr₁_natural (f : D.Hom D' k) (Y : C) :
    f.tensorRight (of Y) ≫ᵈ pr₁ D' Y = f.pre (pr₁ D Y) := by
  apply Hom.ext
  funext ⟨i,j⟩
  simp +instances [DMat.seq_apply, DMat.tensor_id_right, pr₁_row]
  refine congrArg _ (funext fun a => ?_)
  erw [pm_fst]
  rfl

lemma pr₂_natural (X : C) (g : E.Hom E' k) :
    g.tensorLeft (of X) ≫ᵈ pr₂ X E' = g.pre (pr₂ X E) := by
  apply Hom.ext
  funext ⟨i,j⟩
  simp +instances [DMat.seq_apply, DMat.tensor_id_left, deg_of, pr₂_row]
  refine congrArg _ (funext fun a => ?_)
  erw [pm_snd]
  rfl

lemma tensor_pr₁ (f : D ⟶ᵈ D') (g : Y ⟶ Y') :
    f.tensor (ofHom g) ≫ᵈ pr₁ D' Y' = pr₁ D Y ≫ᵈ f := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply, DMat.tensor_apply₀, mat_ofHom, pr₁_row]
  refine congrArg _ (funext fun a => ?_)
  erw [pm_fst]
  rfl

lemma tensor_pr₂ (f : X ⟶ X') (g : E ⟶ᵈ E') :
    (ofHom f).tensor g ≫ᵈ pr₂ X' E' = pr₂ X E ≫ᵈ g := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply, DMat.tensor_apply₀, mat_ofHom, pr₂_row]
  refine congrArg _ (funext fun a => ?_)
  erw [pm_snd]
  rfl

lemma tensorCmp_pr₁ (D : Dia C) (Y : C) (F : C ⥤ C') :
    D.tensorCmp (of Y) F ≫ᵈ (D.map F).pr₁ (F.obj Y) = (D.pr₁ Y).map F := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply, mat_tensorCmp, DMat.cmp, pr₁_row, DMat.map_apply]
  erw [cmp_fst]
  rfl

lemma tensorCmp_pr₂ (X : C) (E : Dia C) (F : C ⥤ C') :
    (of X).tensorCmp E F ≫ᵈ pr₂ (F.obj X) (E.map F) = (pr₂ X E).map F := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply, mat_tensorCmp, DMat.cmp, pr₂_row, DMat.map_apply]
  erw [cmp_snd]
  rfl

variable (t : IsTerminal P)

@[instance_reducible] def rightUnitor (t : IsTerminal P) (D : Dia C) :
    (D.tensor (of P)).Iso D :=
  ((D.tensorOf P).trans (D.natIso (ProdCat.rightUnitor t))).copyHom _ (pr₁_eq D P)

@[instance_reducible] def leftUnitor (t : IsTerminal P) (E : Dia C) :
    ((of P).tensor E).Iso E :=
  ((ofTensor P E).trans (E.natIso (ProdCat.leftUnitor t))).copyHom _ (pr₂_eq P E)

lemma rightUnitor_hom (D : Dia C) :
    (rightUnitor t D).hom = pr₁ D P := rfl

lemma leftUnitor_hom (E : Dia C) :
    (leftUnitor t E).hom = pr₂ P E := rfl

lemma rightUnitor_natural (f : D ⟶ᵈ D') :
    f.tensorRight (of P) ≫ᵈ (rightUnitor t D').hom = (rightUnitor t D).hom ≫ᵈ f :=
  pr₁_natural ..

lemma leftUnitor_natural (g : E ⟶ᵈ E') :
    g.tensorLeft (of P) ≫ᵈ (leftUnitor t E').hom = (leftUnitor t E).hom ≫ᵈ g :=
  pr₂_natural ..

lemma rightUnitor_inv (D : Dia C) (i) :
    (rightUnitor t D).inv.mat i = Word.single ⟨(i,()), fork (𝟙 (D.X i)) (t.from _)⟩ := by
  change (D.nat _ ≫ᵈ (D.tensorOf P).inv).mat i = _
  simp +instances [DMat.seq_apply, tensorOf_inv, DMat.nat]
  rfl

lemma leftUnitor_inv (E : Dia C) (j) :
    (leftUnitor t E).inv.mat j = Word.single ⟨((),j), fork (t.from _) (𝟙 (E.X j))⟩ := by
  change (E.nat _ ≫ᵈ (ofTensor P E).inv).mat j = _
  simp +instances [DMat.seq_apply, ofTensor_inv, DMat.nat]
  rfl

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
