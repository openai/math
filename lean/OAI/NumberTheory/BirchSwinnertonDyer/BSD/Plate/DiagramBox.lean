module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTensor
public import Mathlib.CategoryTheory.Products.Basic

/-!
# External product of diagrams

This construction parallels the [signed tensor product](DiagramTensor.lean).
Here `box` lives in product categories.
Mapping along `ProdCat.product` recovers tensor strictly.

We include the direct (very similar) verification of box products.
This keeps the tensor product API self-contained, allowing it to
stand independently of external products and product categories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace DMat

open Dia

variable {I I' I'' J J' J'' : Type}
  {X : I → C} {X' : I' → C} {X'' : I'' → C}
  {Y : J → C'} {Y' : J' → C'} {Y'' : J'' → C'}
  {p : I → ℤ} {p' : I' → ℤ} {p'' : I'' → ℤ}
  {q : J → ℤ} {q' : J' → ℤ} {q'' : J'' → ℤ}
  {k l k' l' : ℤ}

abbrev objBox (X : I → C) (Y : J → C') (i : I × J) := (X i.1, Y i.2)

/-- Signed box. -/
@[instance_reducible] def box (p' : I' → ℤ) (l : ℤ) (a : DMat X X') (b : DMat Y Y') :
    DMat (objBox X Y) (objBox X' Y') :=
  fun i => (a i.1).bind fun s =>
    Tensor.sign l (p' s.1) ((b i.2).map fun t => ⟨(s.1,t.1), Prod.mkHom s.2 t.2⟩)

lemma box_apply (p' : I' → ℤ) (l : ℤ) (a : DMat X X') (b : DMat Y Y') (i) :
    box p' l a b i =
      (a i.1).bind fun s =>
        sg (l * p' s.1) • (b i.2).map fun t => ⟨(s.1,t.1), Prod.mkHom s.2 t.2⟩ := by
  simp [box, Tensor.sign_eq]

lemma box_apply₀ (p' : I' → ℤ) (a : DMat X X') (b : DMat Y Y') (i) :
    box p' 0 a b i =
      (a i.1).bind fun s => (b i.2).map fun t => ⟨(s.1,t.1), Prod.mkHom s.2 t.2⟩ := rfl

section Add

variable (p' l)

@[simp] lemma zero_box (b : DMat Y Y') :
    box p' l (0 : DMat X X') b = 0 := rfl

@[simp] lemma zsmul_box (n : ℤ) (x : DMat X X') (b : DMat Y Y') :
    box p' l (n • x) b = n • box p' l x b := rfl

@[simp] lemma box_zero (a : DMat X X') :
    box p' l a (0 : DMat Y Y') = 0 := by
  funext i
  simp [box_apply]

@[simp] lemma box_zsmul (a : DMat X X') (n : ℤ) (x : DMat Y Y') :
    box p' l a (n • x) = n • box p' l a x := by
  funext i
  simp [box_apply, smul_comm _ n]

end Add

lemma Deg.box {a : DMat X X'} {b : DMat Y Y'} (ha : a.Deg p p' k) (hb : b.Deg q q' l) :
    (box p' l a b).Deg (degProd p q) (degProd p' q') (k+l) := by
  intro i
  rw [box_apply]
  refine (ha i.1).bind fun s hs => .zsmul ((hb i.2).map fun t ht => ?_) _
  change p i.1 + q i.2 = p' s.1 + q' t.1 + _
  omega

lemma box_seq (l l' : ℤ) (a : DMat X X') (b : DMat Y Y')
    {c : DMat X' X''} (hc : c.Deg p' p'' k') (d : DMat Y' Y'') :
    box p' l a b ≫ₘ box p'' l' c d =
      sg (l*k') • box p'' (l+l') (a ≫ₘ c) (b ≫ₘ d) := by
  funext i
  refine Word.ext fun M _ f => ?_
  simp [seq_apply, box_apply]
  rw [← Word.run_zsmul_fn]
  refine congrArg _ (funext fun s => ?_)
  rw [Word.run_comm, ← Word.run_zsmul_fn, ← Word.run_zsmul_fn (n := sg (l*k'))]
  refine (hc s.1).congr fun t ht => ?_
  rw [Word.run_zsmul_fn, ht, mul_add, add_mul, add_comm (l * p'' _) (l * k'),
    sg_add, sg_add, mul_smul, mul_smul]

lemma box_id (p : I → ℤ) (X : I → C) (Y : J → C') :
    box p 0 (id X) (id Y) = id _ := by
  funext i
  simp [box_apply₀]

lemma box_id_right (p' : I' → ℤ) (a : DMat X X') (Y : J → C') (i j) :
    box p' 0 a (id Y) (i,j) =
      (a i).map fun s => ⟨(s.1,j), Prod.mkHom s.2 (𝟙 _)⟩ := rfl

lemma box_id_left (p : I → ℤ) (l : ℤ) (X : I → C) (b : DMat Y Y') (i j) :
    box p l (id X) b (i,j) =
      sg (l * p i) • (b j).map fun s => ⟨(i,s.1), Prod.mkHom (𝟙 _) s.2⟩ := by
  simp [box_apply]

end DMat

namespace Dia

variable {D D' D'' : Dia C} {E E' E'' : Dia C'} {k l n k' l' : ℤ}

open DMat

@[instance_reducible] def boxδ (D : Dia C) (E : Dia C') :
    DMat (objBox D.X E.X) (objBox D.X E.X) :=
  box D.deg 0 D.δ (DMat.id E.X) + box D.deg 1 (DMat.id D.X) E.δ

lemma boxδ_seq (D D' : Dia C) (E : Dia C') (l : ℤ)
    {a : DMat D.X D'.X} (ha : a.Deg D.deg D'.deg k) (b : DMat E.X E'.X) :
    boxδ D E ≫ₘ box D'.deg l a b =
      box D'.deg l (D.δ ≫ₘ a) b + sg k • box D'.deg (l+1) a (E.δ ≫ₘ b) := by
  rw [boxδ, add_seq, box_seq _ _ _ _ ha, box_seq _ _ _ _ ha, add_comm 1]
  simp

lemma seq_boxδ (D' : Dia C) (E' : Dia C') (l : ℤ)
    (a : DMat D.X D'.X) (b : DMat E.X E'.X) :
    box D'.deg l a b ≫ₘ boxδ D' E' =
      sg l • box D'.deg l (a ≫ₘ D'.δ) b + box D'.deg (l+1) a (b ≫ₘ E'.δ) := by
  rw [boxδ, seq_add, box_seq _ _ _ _ D'.δ_deg, box_seq _ _ _ _ Deg.id]
  simp

lemma boxδ_square (D : Dia C) (E : Dia C') : boxδ D E ≫ₘ boxδ D E = 0 := by
  conv => lhs; lhs; rw [boxδ]
  rw [add_seq, seq_boxδ, seq_boxδ]
  simp [D.δδ, E.δδ]

lemma box_closed (f : D.Hom D' k) (g : E.Hom E' l) :
    boxδ D E ≫ₘ box D'.deg l f.mat g.mat =
      sg (k+l) • box D'.deg l f.mat g.mat ≫ₘ boxδ D' E' := by
  rw [seq_boxδ, boxδ_seq D D' E l f.deg, f.closed, g.closed,
    zsmul_box, box_zsmul, smul_add, sg_add, mul_smul, mul_smul, sg_smul_sg]

/-- Product diagram. -/
@[instance_reducible] def box (D : Dia C) (E : Dia C') : Dia (C × C') :=
  .quick (.many (D.I × E.I) (degProd D.deg E.deg)) (objBox D.X E.X) (boxδ D E)
    ((D.δ_deg.box Deg.id).add (Deg.id.box E.δ_deg)) (boxδ_square D E)

lemma X_box (D : Dia C) (E : Dia C') (i) :
    (D.box E).X i = (D.X i.1, E.X i.2) := rfl

lemma deg_box (D : Dia C) (E : Dia C') (i) :
    (D.box E).deg i = D.deg i.1 + E.deg i.2 := rfl

lemma δ_box (D : Dia C) (E : Dia C') :
    (D.box E).δ = boxδ D E := rfl

lemma δ_box_apply (D : Dia C) (E : Dia C') (i : D.I) (j : E.I) :
    (D.box E).δ (i,j) =
      ((D.δ i).map fun s => ⟨(s.1,j), Prod.mkHom s.2 (𝟙 _)⟩) +
      sg (D.deg i) • ((E.δ j).map fun s => ⟨(i,s.1), Prod.mkHom (𝟙 _) s.2⟩) := by
  rw [δ_box, boxδ, Pi.add_apply, box_id_right, box_id_left, one_mul]

namespace Hom

/-- Tensor of homogeneous morphisms, sign on contravariant realizations. -/
@[instance_reducible] def boxDeg (f : D.Hom D' k) (g : E.Hom E' l) :
    (D.box E).Hom (D'.box E') (k+l) :=
  .quick (DMat.box D'.deg l f.mat g.mat) (f.deg.box g.deg) (box_closed f g)

/-- Tensor in degree zero. -/
@[instance_reducible] def box (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    D.box E ⟶ᵈ D'.box E' :=
  f.boxDeg g

@[simp] lemma mat_boxDeg (f : D.Hom D' k) (g : E.Hom E' l) :
    (f.boxDeg g).mat = DMat.box D'.deg l f.mat g.mat := rfl

@[simp] lemma mat_box (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    (f.box g).mat = DMat.box D'.deg 0 f.mat g.mat := rfl

lemma boxDeg_seq (f : D.Hom D' k) (g : E.Hom E' l)
    (f' : D'.Hom D'' k') (g' : E'.Hom E'' l') :
    ((f.boxDeg g).seq (f'.boxDeg g')).rez _ (add_add_add_comm ..) =
      sg (l*k') • (f.seq f').boxDeg (g.seq g') :=
  ext (box_seq _ _ _ _ f'.deg _)

@[simp] lemma boxDeg_post (f : D.Hom D' k) (g : E.Hom E' l)
    (f' : D' ⟶ᵈ D'') (g' : E' ⟶ᵈ E'') :
    (f.boxDeg g) ≫ᵈ (f'.box g') = (f ≫ᵈ f').boxDeg (g ≫ᵈ g') := by
  apply ext
  simp [box_seq _ _ _ _ f'.deg]

@[simp] lemma boxDeg_pre (f : D'.Hom D'' k) (g : E'.Hom E'' l)
    (f' : D ⟶ᵈ D') (g' : E ⟶ᵈ E') :
    (f.boxDeg g).pre (f'.box g') = (f.pre f').boxDeg (g.pre g') := by
  apply ext
  simp [box_seq _ _ _ _ f.deg]

@[simp] lemma box_post (f : D ⟶ᵈ D') (g : E ⟶ᵈ E')
    (f' : D' ⟶ᵈ D'') (g' : E' ⟶ᵈ E'') :
    (f.box g) ≫ᵈ (f'.box g') = (f ≫ᵈ f').box (g ≫ᵈ g') :=
  boxDeg_post ..

@[simp] lemma box_id (D : Dia C) (E : Dia C') :
    D.id.box E.id = (D.box E).id :=
  ext (DMat.box_id ..)

end Hom

@[instance_reducible] def Iso.box (f : D.Iso D') (g : E.Iso E') :
    (D.box E).Iso (D'.box E') :=
  .quick (f.hom.box g.hom) (f.inv.box g.inv) (by simp) (by simp)

@[simp] lemma Iso.hom_box (f : D.Iso D') (g : E.Iso E') :
    (f.box g).hom = f.hom.box g.hom := rfl

@[simp] lemma Iso.inv_box (f : D.Iso D') (g : E.Iso E') :
    (f.box g).inv = f.inv.box g.inv := rfl

end Dia

namespace ProdCat

/-- Binary product as a functor. -/
@[instance_reducible] def product (C : Type u) [Category.{v} C] [ProdCat C] :
    C × C ⥤ C where
  obj X := X.1 ×ᶜ X.2
  map f := pm f.1 f.2
  map_id _ := pm_id ..
  map_comp _ _ := (pm_comp_pm ..).symm

end ProdCat

namespace Dia

section

variable [ProdCat C] {D D' E E' : Dia C} {k l : ℤ}

lemma map_box_product (D E : Dia C) :
    (D.box E).map (ProdCat.product C) = D.tensor E := by
  with_reducible_and_instances rfl

lemma Hom.map_boxDeg_product (f : D.Hom D' k) (g : E.Hom E' l) :
    (f.boxDeg g).map (ProdCat.product C) = f.tensorDeg g := rfl

lemma Hom.map_box_product (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    (f.box g).map (ProdCat.product C) = f.tensor g := rfl

end

section Map

universe u₁ u₂ v₁ v₂

variable {D D' D'' : Dia C} {E E' E'' : Dia C'} {k l n k' l' : ℤ}
variable {C₁ : Type u₁} {C₂ : Type u₂} [Category.{v₁} C₁] [Category.{v₂} C₂]

open DMat

variable (F : C ⥤ C₁) (G : C' ⥤ C₂)

lemma δ_map_box (D : Dia C) (E : Dia C') (F : C ⥤ C₁) (G : C' ⥤ C₂) :
    ((D.box E).map (F.prod G)).δ = ((D.map F).box (E.map G)).δ := by
  change DMat.box D.deg 0 (D.δ.map F) ((DMat.id E.X).map G) +
    DMat.box D.deg 1 ((DMat.id D.X).map F) (E.δ.map G) = _
  rw [DMat.map_id, DMat.map_id]
  rfl

lemma map_box (D : Dia C) (E : Dia C') (F : C ⥤ C₁) (G : C' ⥤ C₂) :
    (D.box E).map (F.prod G) = (D.map F).box (E.map G) := by
  have h := δ_map_box D E F G
  unfold box map quick
  congr

/-- Identity comparison (the diagrams are even propositionally equal). -/
def mapBoxIso (D : Dia C) (E : Dia C') (F : C ⥤ C₁) (G : C' ⥤ C₂) :
    ((D.box E).map (F.prod G)).Iso ((D.map F).box (E.map G)) :=
  Iso.ofMat
    (.mk₀ (DMat.id ((D.map F).box (E.map G)).X) Deg.id (by
      erw [δ_map_box, seq_id, id_seq]))
    (DMat.id _) Deg.id (id_seq _) (id_seq _)

lemma mat_mapBoxIso_hom (D : Dia C) (E : Dia C') (F : C ⥤ C₁) (G : C' ⥤ C₂) :
    (D.mapBoxIso E F G).hom.mat = DMat.id ((D.map F).box (E.map G)).X := rfl

lemma Hom.map_boxDeg_mat (f : D.Hom D' k) (g : E.Hom E' l) :
    ((f.boxDeg g).map (F.prod G)).mat = ((f.map F).boxDeg (g.map G)).mat := rfl

lemma Hom.map_boxDeg (f : D.Hom D' k) (g : E.Hom E' l) :
    (f.boxDeg g).map (F.prod G) ≫ᵈ (D'.mapBoxIso E' F G).hom =
      ((f.map F).boxDeg (g.map G)).pre (D.mapBoxIso E F G).hom := by
  apply Hom.ext
  let m := ((f.map F).boxDeg (g.map G)).mat
  exact (seq_id m).trans (id_seq m).symm

lemma Hom.map_box (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    (f.box g).map (F.prod G) ≫ᵈ (D'.mapBoxIso E' F G).hom =
      (D.mapBoxIso E F G).hom ≫ᵈ (f.map F).box (g.map G) :=
  map_boxDeg ..

end Map
end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
