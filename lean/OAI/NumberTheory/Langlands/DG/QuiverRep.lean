module

public import OAI.NumberTheory.Langlands.DG.Graph.QuiverFull
public import Mathlib.CategoryTheory.Equivalence

/-! # Quiver representations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph

open CategoryTheory

structure Map (G H : Graph) where
  obj : G.Obj → H.Obj
  map {i j} : G.edge i j → H.edge (obj i) (obj j)

def Map.id (G : Graph) : Map G G := ⟨fun x => x, fun e => e⟩

variable {G H J : Graph}

/-- Composition left-to-right. -/
def Map.comp (f : Map G H) (g : Map H J) : Map G J :=
  ⟨fun x => g.obj (f.obj x), fun e => g.map (f.map e)⟩

/-- Representation of a free quiver in a category. -/
structure Rep (G : Graph) (C : Type*) [Category* C] where
  obj : G.Obj → C
  map {i j} : G.edge i j → (obj i ⟶ obj j)

namespace Rep

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {X Y Z : G.Rep C}

@[ext] structure Hom (X Y : G.Rep C) where
  app (i) : X.obj i ⟶ Y.obj i
  naturality {i j} (e : G.edge i j) : X.map e ≫ app j = app i ≫ Y.map e

attribute [reassoc] Hom.naturality

instance : Category (G.Rep C) where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, by simp⟩
  comp f g := ⟨fun i => f.app i ≫ g.app i, fun _ => by
    rw [f.naturality_assoc, Category.assoc, g.naturality]⟩
  id_comp f := Hom.ext (funext fun i => Category.id_comp (f.app i))
  comp_id f := Hom.ext (funext fun i => Category.comp_id (f.app i))
  assoc f g h := Hom.ext (funext fun i => Category.assoc (f.app i) _ _)


@[ext] theorem hom_ext {f g : X ⟶ Y} (h : ∀ i, f.app i = g.app i) : f = g :=
  Hom.ext (funext h)

@[simp] theorem id_app (X : G.Rep C) (i) : (𝟙 X : X ⟶ X).app i = 𝟙 _ := rfl
@[simp] theorem comp_app (f : X ⟶ Y) (g : Y ⟶ Z) (i) :
    (f ≫ g).app i = f.app i ≫ g.app i := rfl

def atObj (i : G.Obj) : G.Rep C ⥤ C where
  obj X := X.obj i
  map f := f.app i

instance (f : X ⟶ Y) [IsIso f] (i) : IsIso (f.app i) := (atObj i).map_isIso f

theorem isIso (f : X ⟶ Y) (h : ∀ i, IsIso (f.app i)) : IsIso f := by
  refine ⟨⟨⟨fun i => inv (f.app i), fun e => ?_⟩, hom_ext fun i => ?_, hom_ext fun i => ?_⟩⟩
  · rw [IsIso.eq_inv_comp, ← f.naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
  · exact IsIso.hom_inv_id _
  · exact IsIso.inv_hom_id _

def isoMk (a : ∀ i, X.obj i ≅ Y.obj i)
    (h : ∀ {i j} (e : G.edge i j), X.map e ≫ (a j).hom = (a i).hom ≫ Y.map e) :
    X ≅ Y :=
  @asIso _ _ X Y ⟨fun i => (a i).hom, h⟩ (isIso _ fun i => inferInstanceAs (IsIso (a i).hom))

def isoAt (f : X ≅ Y) (i) : X.obj i ≅ Y.obj i := (atObj i).mapIso f


@[simps] abbrev pre (X : G.Rep C) (f : Map H G) : H.Rep C where
  obj i := X.obj (f.obj i)
  map e := X.map (f.map e)

@[simps] abbrev post (X : G.Rep C) (F : C ⥤ D) : G.Rep D where
  obj i := F.obj (X.obj i)
  map e := F.map (X.map e)

def preF (f : Map H G) : G.Rep C ⥤ H.Rep C where
  obj X := X.pre f
  map a := ⟨fun i => a.app (f.obj i), fun e => a.naturality (f.map e)⟩

def postF (F : C ⥤ D) : G.Rep C ⥤ G.Rep D where
  obj X := X.post F
  map a := ⟨fun i => F.map (a.app i), fun e => by
    simpa only [F.map_comp] using congrArg F.map (a.naturality e)⟩
  map_id X := hom_ext fun _ => F.map_id _
  map_comp f g := hom_ext fun _ => F.map_comp _ _

def isoPre (a : X ≅ Y) (f : Map H G) : X.pre f ≅ Y.pre f := (preF f).mapIso a

def isoPost (a : X ≅ Y) (F : C ⥤ D) : X.post F ≅ Y.post F := (postF F).mapIso a

@[simp] theorem post_id (X : G.Rep C) : X.post (𝟭 C) = X := rfl

theorem post_comp (X : G.Rep C) (F : C ⥤ D) (K : D ⥤ E) :
    X.post (F ⋙ K) = (X.post F).post K := rfl


def postMap (X : G.Rep C) : (C ⥤ D) ⥤ G.Rep D where
  obj F := X.post F
  map a := ⟨fun i => a.app (X.obj i), fun e => a.naturality (X.map e)⟩

def postIso (X : G.Rep C) {F K : C ⥤ D} (i : F ≅ K) :
    X.post F ≅ X.post K := X.postMap.mapIso i

end Rep

end OAI.NumberTheory.Langlands.DG.Graph

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {G : Graph} {D : DGCat}

/-- Forget coherence. -/
abbrev DGCat.Obj.sketch (X : Diag G.shape D) : G.Rep D.Obj where
  obj := X.ob
  map e := X.arm (G.arrow_gen e)

def Graph.sketch (G : Graph) (D : DGCat) : Diag G.shape D ⥤ G.Rep D.Obj where
  obj X := X.sketch
  map f := ⟨atV f, fun _ => atV_naturality _ _⟩
  map_id _ := Graph.Rep.hom_ext fun _ => atV_id _ _
  map_comp _ _ := Graph.Rep.hom_ext fun _ => atV_comp _ _ _

instance : (G.sketch D).Full where
  map_surjective {X Y} f := by
    obtain ⟨g,h⟩ := G.full (X := X) (Y := Y) f.app f.naturality
    exact ⟨g, Graph.Rep.hom_ext h⟩

/-- Enhance a representation. -/
def Graph.Rep.diag (X : G.Rep D.Obj) : Diag G.shape D :=
  G.ofArms X.obj X.map

@[simp] theorem Graph.Rep.sketch_diag (X : G.Rep D.Obj) :
    X.diag.sketch = X := by
  delta diag DGCat.Obj.sketch
  simp only [ofArms_arm]


theorem sketch_liftIso {X Y : Diag G.shape D} (f : X.sketch ≅ Y.sketch) :
    ∃ g : X ≅ Y, (G.sketch D).map g.hom = f.hom := by
  obtain ⟨g,h⟩ := G.full_iso (X := X) (Y := Y) (Graph.Rep.isoAt f) f.hom.naturality
  exact ⟨g, Graph.Rep.hom_ext h⟩

theorem sketch_iso {X Y : Diag G.shape D} :
    Nonempty (X ≅ Y) ↔ Nonempty (X.sketch ≅ Y.sketch) :=
  ⟨Nonempty.map (G.sketch D).mapIso, fun ⟨f⟩ => (sketch_liftIso f).nonempty⟩

end OAI.NumberTheory.Langlands.DG
