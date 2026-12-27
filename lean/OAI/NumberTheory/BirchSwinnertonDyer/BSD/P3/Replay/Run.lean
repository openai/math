module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Engine
public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
public import Mathlib.Algebra.Homology.Linear

/-!
# Engines as functors out of bounded complexes

`Bd E` here is just the full subcategory of strictly bounded ℤ-indexed cochain complexes.
`Engine.run` packages the coefficient-complex totalization as a functor.
This lets us get strict diagrams from diagrams of inputs simply by composition.
If the engine was linear, so is the functor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

open BSD.SharedCat HomologicalComplex _root_.CochainComplex CochainComplex

variable {E D : Type*} [Category* E] [Preadditive E] [Category* D] [Preadditive D]

def strictlyBoundedProp (E : Type*) [Category* E] [Preadditive E] :
    ObjectProperty (CochainComplex E ℤ) := CochainComplex.StrictlyBounded

abbrev Bd (E : Type*) [Category* E] [Preadditive E] :=
  (strictlyBoundedProp E).FullSubcategory

namespace Bd

lemma bounded (x : Bd E) : x.obj.StrictlyBounded := x.property

instance (x : Bd E) : CochainLower x.obj := by
  obtain ⟨n, m, hn, _⟩ := bounded x
  exact ⟨⟨n, hn⟩⟩

/-- Apply the functor termwise. -/
def map (F : E ⥤ D) [F.Additive] : Bd E ⥤ Bd D :=
  (strictlyBoundedProp D).lift
    ((strictlyBoundedProp E).ι ⋙ F.mapHomologicalComplex _)
    (fun x => x.bounded.map F)

variable {F G H : E ⥤ D} [F.Additive] [G.Additive] [H.Additive]

lemma map_obj (F : E ⥤ D) [F.Additive] (x : Bd E) :
    ((map F).obj x).obj = (F.mapHomologicalComplex _).obj x.obj := rfl

lemma map_map (F : E ⥤ D) [F.Additive] {x y : Bd E} (f : x ⟶ y) :
    ((map F).map f).hom = (F.mapHomologicalComplex _).map f.hom := rfl

instance : (map F).Additive :=
  ⟨fun {_ _ f g} => InducedCategory.hom_ext
    ((F.mapHomologicalComplex _).map_add (f := f.hom) (g := g.hom))⟩

instance {R : Type*} [Semiring R] [Linear R E] [Linear R D] [F.Linear R] :
    (map F).Linear R :=
  ⟨fun f r => InducedCategory.hom_ext
    ((F.mapHomologicalComplex _).map_smul r f.hom)⟩

def mapNat (η : F ⟶ G) : map F ⟶ map G where
  app x := ObjectProperty.homMk ((η.mapHomologicalComplex _).app x.obj)
  naturality _ _ f := InducedCategory.hom_ext
    ((η.mapHomologicalComplex _).naturality f.hom)

lemma mapNat_app (η : F ⟶ G) (x : Bd E) :
    ((mapNat η).app x).hom = (η.mapHomologicalComplex _).app x.obj := rfl

lemma mapNat_id (F : E ⥤ D) [F.Additive] :
    mapNat (𝟙 F) = 𝟙 _ := rfl

lemma mapNat_comp (η : F ⟶ G) (θ : G ⟶ H) :
    mapNat (η ≫ θ) = mapNat η ≫ mapNat θ := rfl

end Bd

namespace Engine

/-- Run an engine on bounded complexes. -/
def run (C : Engine E D) [HasFiniteBiproducts D] : Bd E ⥤ CochainComplex D ℤ where
  obj x := C.play x.obj
  map f := C.playMap f.hom
  map_id _ := C.playMap_id
  map_comp f g := C.playMap_comp f.hom g.hom

variable (C : Engine E D) [HasFiniteBiproducts D]

lemma run_obj (x : Bd E) : C.run.obj x = C.play x.obj := rfl

lemma run_map {x y : Bd E} (f : x ⟶ y) :
    C.run.map f = C.playMap f.hom := rfl

instance : C.run.Additive :=
  ⟨fun {_ _ f g} => C.playMap_add f.hom g.hom⟩

variable {R : Type*} [Semiring R] [Linear R D]

lemma bi_map_smul {K L : Bichain D} [K.Lower] [L.Lower] (r : R) (f : K ⟶ L) :
    Bichain.map (r • f) = r • Bichain.map f := by
  ext n
  apply Bichain.ι_ext
  intro i j h
  rw [smul_f_apply, Linear.comp_smul, Bichain.ι_map, Bichain.ι_map, ← Linear.smul_comp]
  rfl

variable [Linear R E] [C.F.Linear R]

lemma playMap_smul {M N : CochainComplex E ℤ} [CochainLower M] [CochainLower N]
    (r : R) (f : M ⟶ N) :
    C.playMap (r • f) = r • C.playMap f := by
  unfold playMap play
  rw [C.bi.map_smul, bi_map_smul]

instance : C.run.Linear R :=
  ⟨fun f r => C.playMap_smul r f.hom⟩

end Engine

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay
