module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Project
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Diagram over a base; graph arrow

`D.Land Y` puts D over Y (vertices land there and each incident arrow
in the support is compatible). Its `graph` maps D to (of Y) ⊗ D;
used for acting by classes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open CategoryTheory ProdCat

universe v v' u u'

variable {C : Type u} [Category.{v} C]
variable {D E K : Dia C} {X Y Z : C} {k : ℤ}

/-- A map to a base, respected by all arrows of the differential. -/
structure Land (D : Dia C) (X : C) where
  π : ∀ i, D.X i ⟶ X
  ok (i) : (D.δ i).All fun j => j.2 ≫ π j.1 = π i

namespace Land

lemma ext {a b : D.Land X} (h : ∀ i, a.π i = b.π i) : a = b := by
  cases a; cases b; congr; exact funext h

/-- An arrow over the base. -/
def Over (a : D.Land X) (b : E.Land X) (f : D.Hom E k) : Prop :=
  ∀ i, (f.mat i).All fun j => j.2 ≫ b.π j.1 = a.π i

variable {a : D.Land X} {b : E.Land X} {f : D.Hom E k}

lemma over_single (I : D.I → E.I) (g : ∀ i, D.X i ⟶ E.X (I i))
    (hf : f.mat = DMat.single I g) (h : ∀ i, g i ≫ b.π (I i) = a.π i) :
    Over a b f :=
  fun i => by rw [hf]; exact Word.All.single (h i)

/-- Change target. -/
def post (a : D.Land X) (u : X ⟶ Y) : D.Land Y where
  π i := a.π i ≫ u
  ok i := (a.ok i).mono fun _ h => by rw [← Category.assoc,h]

@[simp] lemma post_π (a : D.Land X) (u : X ⟶ Y) (i) :
    (a.post u).π i = a.π i ≫ u := rfl

lemma Over.post (hf : Over a b f) (u : X ⟶ Y) : Over (a.post u) (b.post u) f :=
  fun i => (hf i).mono fun _ h => by simp [← Category.assoc,h]

/-- The tautological map. -/
def self (X : C) : (of X).Land X :=
  ⟨fun _ => 𝟙 X, fun _ => Word.All.zero⟩

@[simp] lemma self_π (X : C) (i) : (self X).π i = 𝟙 X := rfl

lemma over_ofHom (u : X ⟶ Y) :
    Over ((self X).post u) (self Y) (ofHom u) :=
  over_single (fun _ => ()) (fun _ => u) rfl
    (fun _ => (Category.comp_id u).trans (Category.id_comp u).symm)

end Land

section Functor

variable {I : Type u'} [Category.{v'} I] {F G : I ⥤ C}

/-- Landed diagram arising from a natural transformation. -/
def land (D : Dia I) (f : F ⟶ (Functor.const I).obj X) : (D.map F).Land X where
  π i := f.app (D.X i)
  ok i := by
    rw [δ_map,DMat.map_apply]
    refine (D.δ i).all_support.map fun j _ => ?_
    exact (f.naturality j.2).trans (Category.comp_id _)

@[simp] lemma land_π (D : Dia I) (f : F ⟶ (Functor.const I).obj X) (i) :
    (D.land f).π i = f.app (D.X i) := rfl

lemma land_map {D E : Dia I} (f : F ⟶ (Functor.const I).obj X) (u : D.Hom E k) :
    (D.land f).Over (E.land f) (u.map F) := by
  intro i
  rw [Hom.mat_map,DMat.map_apply]
  exact (u.mat i).all_support.map fun j _ => (f.naturality j.2).trans (Category.comp_id _)

lemma land_nat (D : Dia I) {a : (D.map F).Land X} {b : (D.map G).Land X} (u : F ⟶ G)
    (h : ∀ i, u.app (D.X i) ≫ b.π i = a.π i) :
    a.Over b (D.nat u) :=
  Land.over_single (fun i => i) (fun i => u.app (D.X i)) rfl h

end Functor

namespace Land

variable [ProdCat C]

/-- Combine two maps. -/
def pair (a : D.Land X) (b : D.Land Y) : D.Land (X ×ᶜ Y) where
  π i := fork (a.π i) (b.π i)
  ok i := ((a.ok i).and (b.ok i)).mono fun _ h => by rw [comp_fork,h.1,h.2]

@[simp] lemma pair_π (a : D.Land X) (b : D.Land Y) (i) :
    (a.pair b).π i = fork (a.π i) (b.π i) := rfl

@[simp] lemma pair_fst (a : D.Land X) (b : D.Land Y) :
    (a.pair b).post (fst X Y) = a := ext fun i => fork_fst (a.π i) (b.π i)

@[simp] lemma pair_snd (a : D.Land X) (b : D.Land Y) :
    (a.pair b).post (snd X Y) = b := ext fun i => fork_snd (a.π i) (b.π i)

/-- Land via first factor. -/
def wr (a : D.Land X) (E : Dia C) : (D.tensor E).Land X where
  π i := fst _ _ ≫ a.π i.1
  ok := by
    rintro ⟨i,j⟩
    rw [δ_tensor_apply]
    refine .add ((a.ok i).map fun _ h => (pm_fst_assoc ..).trans (by rw [h]))
      ?_
    apply Word.All.zsmul
    exact (E.δ j).all_support.map fun _ _ =>
      (pm_fst_assoc ..).trans (by rw [Category.id_comp])

/-- Land via second factor. -/
def wl (D : Dia C) (a : E.Land X) : (D.tensor E).Land X where
  π i := snd _ _ ≫ a.π i.2
  ok := by
    rintro ⟨i,j⟩
    rw [δ_tensor_apply]
    refine .add ((D.δ i).all_support.map fun _ _ =>
        (pm_snd_assoc ..).trans (by rw [Category.id_comp]))
      ?_
    apply Word.All.zsmul
    exact (a.ok j).map fun _ h => (pm_snd_assoc ..).trans (by rw [h])

@[simp] lemma wr_π (a : D.Land X) (E : Dia C) (i) :
    (a.wr E).π i = fst _ _ ≫ a.π i.1 := rfl

@[simp] lemma wl_π (D : Dia C) (a : E.Land X) (i) :
    (wl D a).π i = snd _ _ ≫ a.π i.2 := rfl

/-- Left coaction by graphing. -/
def graph (a : D.Land X) : D ⟶ᵈ (of X).tensor D :=
  .quick₀ (DMat.single (fun i => ((),i)) (fun i => fork (a.π i) (𝟙 _)))
    (fun i => .single (by rw [deg_tensor,deg_of]; simp)) (by
      funext i
      simp +instances [DMat.seq_apply,δ_tensor_apply,δ_of,deg_of]
      exact (a.ok i).map_congr fun _ h => by erw [comp_fork,h,Category.comp_id])

lemma graph_row (a : D.Land X) (i) :
    a.graph.mat i = Word.single ⟨((),i), fork (a.π i) (𝟙 _)⟩ := rfl

lemma Over.graph {a : D.Land X} {b : E.Land X} {f : D.Hom E k} (hf : Over a b f) :
    f ≫ᵈ b.graph = (f.tensorLeft _).pre a.graph := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply,graph_row,DMat.tensor_id_left,deg_of]
  exact (hf i).map_congr fun _ h => by erw [comp_fork,h,Category.comp_id]

lemma graph_left (a : D.Land X) :
    Over a ((self X).wr D) a.graph := by
  intro i
  rw [graph_row]
  exact .single (fork_fst_assoc (a.π i) (𝟙 _) (𝟙 _) |>.trans (Category.comp_id _))

lemma graph_right (a : D.Land X) :
    Over a (a.wl (of X)) a.graph := by
  intro i
  rw [graph_row]
  exact .single (fork_snd_assoc (a.π i) (𝟙 _) _ |>.trans (Category.id_comp _))

lemma graph_post (a : D.Land X) (u : X ⟶ Y) :
    (a.post u).graph = a.graph ≫ᵈ (ofHom u).tensorRight D := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply,graph_row,DMat.tensor_id_right,mat_ofHom]

@[simp] lemma graph_pr₂ (a : D.Land X) :
    a.graph ≫ᵈ pr₂ X D = D.id := by
  apply Hom.ext
  funext i
  simp +instances [DMat.seq_apply,graph_row,pr₂_row]
  erw [fork_snd]


lemma self_graph_row (X : C) (i) :
    (self X).graph.mat i = Word.single ⟨((),()), diag X⟩ := rfl

lemma self_graph_eq (X : C) :
    (self X).graph = ofHom (diag X) ≫ᵈ (ofProd X X).inv := by
  apply Hom.ext
  funext i
  simp +instances [self_graph_row,DMat.seq_apply,mat_ofHom,ofProd,tensorOf_inv]
  erw [Category.comp_id]
  rfl

@[simp] lemma self_graph_pr₁ (X : C) :
    (self X).graph ≫ᵈ pr₁ _ X = (of X).id := by
  apply Hom.ext
  funext i
  simp +instances [self_graph_row,DMat.seq_apply,pr₁_row]
  erw [diag_fst]
  rfl

lemma self_graph_natural (u : X ⟶ Y) :
    ofHom u ≫ᵈ (self Y).graph = (self X).graph ≫ᵈ (ofHom u).tensor (ofHom u) := by
  apply Hom.ext
  funext i
  simp +instances [self_graph_row,DMat.seq_apply,DMat.tensor_apply₀,mat_ofHom,diag,comp_fork]
  erw [Category.comp_id, Category.id_comp]

end Land
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
