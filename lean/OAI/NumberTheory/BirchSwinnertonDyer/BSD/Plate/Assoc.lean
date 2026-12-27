module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Project

/-!
# Symmetric monoidal laws for diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable [ProdCat C] [ProdCat C'] [ProdCat C'']

namespace DMat

variable {I I' I'' J J' J'' : Type}
  {X : I → C} {X' : I' → C} {X'' : I'' → C}
  {Y : J → C} {Y' : J' → C} {Y'' : J'' → C}
  {p : I → ℤ} {p' : I' → ℤ} {p'' : I'' → ℤ}
  {q : J → ℤ} {q' : J' → ℤ} {q'' : J'' → ℤ}
  {k l k' l' : ℤ}
variable {K K' : Type} {Z : K → C} {Z' : K' → C} {r : K → ℤ} {r' : K' → ℤ}

open ProdCat

@[instance_reducible] def assocMat (X : I → C) (Y : J → C) (Z : K → C) :
    DMat (objProd (objProd X Y) Z) (objProd X (objProd Y Z)) :=
  single (fun i => (i.1.1,i.1.2,i.2)) fun i =>
    (associator (X i.1.1) (Y i.1.2) (Z i.2)).hom

lemma tensor_assocMat (p' : I' → ℤ) (q' : J' → ℤ) (k l : ℤ)
    (a : DMat X X') (b : DMat Y Y') (c : DMat Z Z') :
    tensor (degProd p' q') l (tensor p' k a b) c ≫ₘ assocMat X' Y' Z' =
      assocMat X Y Z ≫ₘ tensor p' (k+l) a (tensor q' l b c) := by
  funext i
  simp [seq_apply, tensor_apply, assocMat, degProd, mul_add, add_mul,
    Dia.sg_add, mul_smul, pm_associator]

end DMat

namespace Dia

variable {D D' D'' E E' E'' K K' L : Dia C} {k l n k' l' : ℤ}

open DMat

@[instance_reducible] def associator (D E K : Dia C) :
    ((D.tensor E).tensor K).Iso (D.tensor (E.tensor K)) :=
  .ofMat
    (.quick₀ (assocMat D.X E.X K.X)
      (Deg.single fun i => by simp [deg_tensor, add_assoc])
      (by
        simp only [δ_tensor, tensorδ]
        rw [add_seq, seq_add, add_tensor, add_seq, tensor_add, seq_add]
        erw [← tensor_id D.deg D.X E.X, ← tensor_id E.deg E.X K.X,
          tensor_assocMat D.deg E.deg, tensor_assocMat D.deg E.deg,
          tensor_assocMat D.deg E.deg, add_assoc]
        rfl))
    (single (fun i => ((i.1,i.2.1),i.2.2)) fun i =>
      (ProdCat.associator (D.X i.1) (E.X i.2.1) (K.X i.2.2)).inv)
    (Deg.single fun i => by simp [deg_tensor, add_assoc])
    (by funext i; simp [seq_apply, assocMat]; rfl)
    (by funext i; simp [seq_apply, assocMat]; rfl)

lemma associator_hom (D E K : Dia C) (i) :
    (associator D E K).hom.mat i = Word.single
      ⟨(i.1.1,i.1.2,i.2), (ProdCat.associator (D.X i.1.1) (E.X i.1.2) (K.X i.2)).hom⟩ := rfl

lemma associator_inv (D E K : Dia C) (i) :
    (associator D E K).inv.mat i = Word.single
      ⟨((i.1,i.2.1),i.2.2), (ProdCat.associator (D.X i.1) (E.X i.2.1) (K.X i.2.2)).inv⟩ := rfl

lemma associator_naturalDeg (f : D.Hom D' k) (g : E.Hom E' l) (h : K.Hom K' n) :
    ((f.tensorDeg g).tensorDeg h ≫ᵈ (associator D' E' K').hom).rez _ (add_assoc ..) =
      (f.tensorDeg (g.tensorDeg h)).pre (associator D E K).hom :=
  Hom.ext (tensor_assocMat ..)

lemma associator_natural (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') (h : K ⟶ᵈ K') :
    (f.tensor g).tensor h ≫ᵈ (associator D' E' K').hom =
      (associator D E K).hom ≫ᵈ f.tensor (g.tensor h) :=
  associator_naturalDeg f g h

end Dia

namespace DMat

variable {I I' I'' J J' J'' : Type}
  {X : I → C} {X' : I' → C} {X'' : I'' → C}
  {Y : J → C} {Y' : J' → C} {Y'' : J'' → C}
  {p : I → ℤ} {p' : I' → ℤ} {p'' : I'' → ℤ}
  {q : J → ℤ} {q' : J' → ℤ} {q'' : J'' → ℤ}
  {k l k' l' : ℤ}

open ProdCat Dia

@[instance_reducible] def braidMat (X : I → C) (Y : J → C) (p : I → ℤ) (q : J → ℤ) :
    DMat (objProd X Y) (objProd Y X) :=
  fun i => sg (p i.1 * q i.2) • Word.single ⟨(i.2,i.1), swap (X i.1) (Y i.2)⟩

lemma braidMat_deg (X : I → C) (Y : J → C) (p : I → ℤ) (q : J → ℤ) :
    (braidMat X Y p q).Deg (degProd p q) (degProd q p) 0 := by
  intro i
  exact .zsmul (.single (by simp [degProd, add_comm])) _

lemma braidMat_swap (X : I → C) (Y : J → C) (p : I → ℤ) (q : J → ℤ) :
    braidMat X Y p q ≫ₘ braidMat Y X q p = id _ := by
  funext i
  simp [seq_apply, braidMat, mul_comm (q _)]

lemma tensor_braidMat {a : DMat X X'} {b : DMat Y Y'}
    (ha : a.Deg p p' k) (hb : b.Deg q q' l) :
    tensor p' l a b ≫ₘ braidMat X' Y' p' q' =
      sg (k*l) • braidMat X Y p q ≫ₘ tensor q' k b a := by
  funext i
  refine Word.ext fun M _ f => ?_
  simp [seq_apply, tensor_apply, braidMat, pm_swap]
  simp only [← Word.run_zsmul_fn]
  rw [Word.run_comm]
  refine (hb i.2).congr fun t ht => (ha i.1).congr fun s hs => ?_
  rw [hs, ht]
  have h (v w : ℤ) : (v+k)*(w+l) = k*l + (l*v + (v*w + k*w)) := by
    rw [mul_comm l, mul_add, add_mul, add_mul]
    omega
  simp [h, sg_add, mul_smul]

end DMat

namespace Dia

variable {D D' D'' E E' E'' K K' L : Dia C} {k l n k' l' : ℤ}

open DMat

@[instance_reducible] def braiding (D E : Dia C) :
    (D.tensor E).Iso (E.tensor D) :=
  .ofMat
    (.quick₀ (braidMat D.X E.X D.deg E.deg) (braidMat_deg _ _ _ _) (by
      rw [δ_tensor, δ_tensor, tensorδ, tensorδ]
      erw [add_seq, seq_add, tensor_braidMat D.δ_deg (Deg.id (p := E.deg)),
        tensor_braidMat (Deg.id (p := D.deg)) E.δ_deg, add_comm]
      simp))
    (braidMat E.X D.X E.deg D.deg) (braidMat_deg _ _ _ _) (braidMat_swap ..) (braidMat_swap ..)

lemma braiding_hom (D E : Dia C) (i) :
    (braiding D E).hom.mat i =
      sg (D.deg i.1 * E.deg i.2) • Word.single
        ⟨(i.2,i.1), ProdCat.swap (D.X i.1) (E.X i.2)⟩ := rfl

lemma braiding_inv (D E : Dia C) :
    (braiding D E).inv = (braiding E D).hom := rfl

lemma symmetry (D E : Dia C) :
    (braiding D E).hom ≫ᵈ (braiding E D).hom = (D.tensor E).id :=
  (braiding D E).hom_inv

lemma braiding_naturalDeg (f : D.Hom D' k) (g : E.Hom E' l) :
    (f.tensorDeg g ≫ᵈ (braiding D' E').hom).rez _ (add_comm ..) =
      sg (k*l) • (g.tensorDeg f).pre (braiding D E).hom :=
  Hom.ext (tensor_braidMat f.deg g.deg)

lemma braiding_natural (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    f.tensor g ≫ᵈ (braiding D' E').hom =
      (braiding D E).hom ≫ᵈ g.tensor f := by
  simpa only [zero_mul, sg_zero, one_smul] using! braiding_naturalDeg f g

lemma tensorLeft_braiding (D : Dia C) (g : E.Hom E' k) :
    g.tensorLeft D ≫ᵈ (braiding D E').hom =
      (g.tensorRight D).pre (braiding D E).hom := by
  apply Hom.ext
  simpa only [zero_mul, sg_zero, one_smul] using! tensor_braidMat D.id.deg g.deg

lemma tensorRight_braiding (f : D.Hom D' k) (E : Dia C) :
    f.tensorRight E ≫ᵈ (braiding D' E).hom =
      (f.tensorLeft E).pre (braiding D E).hom := by
  apply Hom.ext
  simpa only [mul_zero, sg_zero, one_smul] using! tensor_braidMat f.deg E.id.deg

lemma tensorLeft_braiding₀ (D : Dia C) (g : E ⟶ᵈ E') :
    g.tensorLeft D ≫ᵈ (braiding D E').hom =
      (braiding D E).hom ≫ᵈ g.tensorRight D :=
  braiding_natural D.id g

lemma tensorRight_braiding₀ (f : D ⟶ᵈ D') (E : Dia C) :
    f.tensorRight E ≫ᵈ (braiding D' E).hom =
      (braiding D E).hom ≫ᵈ f.tensorLeft E :=
  braiding_natural f E.id

lemma Hom.tensor_def (f : D ⟶ᵈ D') (g : E ⟶ᵈ E') :
    f.tensor g = f.tensorRight E ≫ᵈ g.tensorLeft D' :=
  (Hom.tensorRight_seq_tensorLeft f g).symm

end Dia

namespace ProdCat

lemma pentagon (X Y Z W : C) :
    pm (associator X Y Z).hom (𝟙 W) ≫ (associator X (Y ×ᶜ Z) W).hom ≫
      pm (𝟙 X) (associator Y Z W).hom =
    (associator (X ×ᶜ Y) Z W).hom ≫ (associator X Y (Z ×ᶜ W)).hom := by
  refine ext ?_ (ext ?_ (ext ?_ ?_)) <;> simp

lemma triangle (X Y Z : C) :
    (associator X Y Z).hom ≫ pm (𝟙 X) (snd Y Z) =
      pm (fst X Y) (𝟙 Z) := by
  apply ext <;> simp

lemma hexagon_forward (X Y Z : C) :
    (associator X Y Z).hom ≫ swap X (Y ×ᶜ Z) ≫ (associator Y Z X).hom =
      pm (swap X Y) (𝟙 Z) ≫ (associator Y X Z).hom ≫ pm (𝟙 Y) (swap X Z) := by
  refine ext ?_ (ext ?_ ?_) <;> simp

lemma hexagon_reverse (X Y Z : C) :
    (associator X Y Z).inv ≫ swap (X ×ᶜ Y) Z ≫ (associator Z X Y).inv =
      pm (𝟙 X) (swap Y Z) ≫ (associator X Z Y).inv ≫ pm (swap X Z) (𝟙 Y) := by
  refine ext (ext ?_ ?_) ?_ <;> simp

lemma cmp_associator (F : C ⥤ C') (X Y Z : C) :
    F.map (associator X Y Z).hom ≫ cmp F X (Y ×ᶜ Z) ≫ pm (𝟙 _) (cmp F Y Z) =
      cmp F (X ×ᶜ Y) Z ≫ pm (cmp F X Y) (𝟙 _) ≫
        (associator (F.obj X) (F.obj Y) (F.obj Z)).hom := by
  refine ext ?_ (ext ?_ ?_)
  all_goals simp [-Functor.map_comp, ← F.map_comp]

lemma cmp_swap (F : C ⥤ C') (X Y : C) :
    F.map (swap X Y) ≫ cmp F Y X =
      cmp F X Y ≫ swap (F.obj X) (F.obj Y) := by
  apply ext <;> simp [← F.map_comp]

end ProdCat

namespace Dia

open DMat

lemma pentagon (D E K L : Dia C) :
    (associator D E K).hom.tensorRight L ≫ᵈ (associator D (E.tensor K) L).hom ≫ᵈ
      (associator E K L).hom.tensorLeft D =
    (associator (D.tensor E) K L).hom ≫ᵈ (associator D E (K.tensor L)).hom := by
  apply Hom.ext
  funext i
  simp [seq_apply, tensor_apply₀, associator_hom]
  erw [ProdCat.pentagon]
  rfl

lemma triangle_pr (D : Dia C) (X : C) (E : Dia C) :
    (associator D (of X) E).hom ≫ᵈ (pr₂ X E).tensorLeft D =
      (pr₁ D X).tensorRight E := by
  apply Hom.ext
  funext i
  simp [seq_apply, tensor_apply₀, associator_hom, pr₁_row, pr₂_row]
  erw [ProdCat.triangle]
  rfl

lemma triangle {X : C} (t : Limits.IsTerminal X) (D E : Dia C) :
    (associator D (of X) E).hom ≫ᵈ (leftUnitor t E).hom.tensorLeft D =
      (rightUnitor t D).hom.tensorRight E :=
  triangle_pr ..

lemma hexagon_forward (D E K : Dia C) :
    (associator D E K).hom ≫ᵈ (braiding D (E.tensor K)).hom ≫ᵈ (associator E K D).hom =
      (braiding D E).hom.tensorRight K ≫ᵈ (associator E D K).hom ≫ᵈ
        (braiding D K).hom.tensorLeft E := by
  apply Hom.ext
  funext i
  simp [seq_apply, tensor_apply₀, associator_hom, braiding_hom, deg_tensor,
    mul_add, sg_add, mul_smul]
  erw [ProdCat.hexagon_forward]

lemma hexagon_reverse (D E K : Dia C) :
    (associator D E K).inv ≫ᵈ (braiding (D.tensor E) K).hom ≫ᵈ (associator K D E).inv =
      (braiding E K).hom.tensorLeft D ≫ᵈ (associator D K E).inv ≫ᵈ
        (braiding D K).hom.tensorRight E := by
  apply Hom.ext
  funext i
  simp [seq_apply, tensor_apply₀, associator_inv, braiding_hom, deg_tensor]
  erw [ProdCat.hexagon_reverse, add_mul, add_comm, sg_add, mul_smul]

lemma tensorCmp_associator (D E K : Dia C) (F : C ⥤ C') :
    (associator D E K).hom.map F ≫ᵈ D.tensorCmp (E.tensor K) F ≫ᵈ
      (E.tensorCmp K F).tensorLeft (D.map F) =
    (D.tensor E).tensorCmp K F ≫ᵈ (D.tensorCmp E F).tensorRight (K.map F) ≫ᵈ
      (associator (D.map F) (E.map F) (K.map F)).hom := by
  apply Hom.ext
  funext i
  simp [seq_apply, tensor_apply₀, associator_hom, mat_tensorCmp, DMat.cmp, DMat.map_apply]
  erw [ProdCat.cmp_associator]
  rfl

lemma tensorCmp_braiding (D E : Dia C) (F : C ⥤ C') :
    (braiding D E).hom.map F ≫ᵈ E.tensorCmp D F =
      D.tensorCmp E F ≫ᵈ (braiding (D.map F) (E.map F)).hom := by
  apply Hom.ext
  funext i
  simp [seq_apply, braiding_hom, mat_tensorCmp, DMat.cmp, DMat.map_apply]
  erw [ProdCat.cmp_swap]
  rfl

lemma ofProd_associator (X Y Z : C) :
    (associator (of X) (of Y) (of Z)).hom ≫ᵈ (ofProd Y Z).hom.tensorLeft (of X) ≫ᵈ
      (ofProd X (Y ×ᶜ Z)).hom =
    (ofProd X Y).hom.tensorRight (of Z) ≫ᵈ (ofProd (X ×ᶜ Y) Z).hom ≫ᵈ
      ofHom (ProdCat.associator X Y Z).hom := by
  apply Hom.ext
  funext i
  simp +instances [seq_apply, tensor_apply₀, associator_hom, mat_ofHom, ofProd, tensorOf_hom]
  erw [Category.comp_id, Category.id_comp]
  rfl

lemma ofProd_braiding (X Y : C) :
    (braiding (of X) (of Y)).hom ≫ᵈ (ofProd Y X).hom =
      (ofProd X Y).hom ≫ᵈ ofHom (ProdCat.swap X Y) := by
  apply Hom.ext
  funext i
  simp +instances [seq_apply, braiding_hom, mat_ofHom, ofProd, tensorOf_hom, deg_of]
  rfl

lemma braiding_pr₂ (D : Dia C) (X : C) :
    (braiding D (of X)).hom ≫ᵈ pr₂ X D = pr₁ D X := by
  apply Hom.ext
  funext i
  simp +instances [seq_apply, braiding_hom, pr₂_row, pr₁_row, deg_of]
  erw [ProdCat.swap_snd]
  rfl

lemma braiding_pr₁ (X : C) (D : Dia C) :
    (braiding (of X) D).hom ≫ᵈ pr₁ D X = pr₂ X D := by
  apply Hom.ext
  funext i
  simp +instances [seq_apply, braiding_hom, pr₂_row, pr₁_row, deg_of]
  erw [ProdCat.swap_fst]
  rfl

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
