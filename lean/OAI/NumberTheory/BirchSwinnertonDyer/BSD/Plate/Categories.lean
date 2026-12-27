module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ProdTop

/-! Categories of manifolds. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter Set Function TopologicalSpace
open scoped Topology

namespace BSD.Plate

/-- Smooth manifolds as a category. -/
structure StageCat where
  carrier : Type
  [str : TopologicalSpace carrier]
  stage : Stage carrier

namespace StageCat

attribute [instance] str
instance : CoeSort StageCat Type := ⟨carrier⟩
attribute [coe] carrier

variable {X Y Z : StageCat}

instance (X : StageCat) : T2Space X := X.stage.t2
instance (X : StageCat) : SecondCountableTopology X := X.stage.secondCountable

/-- Bundle a stage. -/
@[instance_reducible] def of {A : Type} [TopologicalSpace A] (M : Stage A) : StageCat where
  carrier := A
  stage := M

/-- Morphisms in `StageCat`. -/
structure Hom (X Y : StageCat) where
  toFun' : X → Y
  property : X.stage.Smooth Y.stage toFun'

instance : Category StageCat where
  Hom := Hom
  id X := ⟨_, X.stage.smooth_id⟩
  comp f g := ⟨_, f.property.trans g.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Copy of morphism data to serve as bundled functions for the
`ConcreteCategory` instance. -/
@[ext]
structure Arrow (X Y : StageCat) where
  toFun : X → Y
  property : X.stage.Smooth Y.stage toFun

instance : FunLike (Arrow X Y) X Y where
  coe := Arrow.toFun
  coe_injective _ _ := Arrow.ext

instance : ConcreteCategory StageCat Arrow where
  hom f := ⟨_, f.property⟩
  ofHom f := ⟨_, f.property⟩
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

@[ext] theorem ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.ext_apply h

theorem Hom.smooth (f : X ⟶ Y) : X.stage.Smooth Y.stage f := f.property

theorem Hom.continuous (f : X ⟶ Y) : Continuous f := f.smooth.continuous

/-- Bundle a smooth map as a morphism. -/
def homMk (f : X → Y) (h : X.stage.Smooth Y.stage f) : X ⟶ Y := ⟨f,h⟩

@[simp] theorem coe_homMk (f : X → Y) (h : X.stage.Smooth Y.stage f) :
    (homMk f h : X → Y) = f := rfl

@[simp] theorem coe_mk (f : X → Y) (h : X.stage.Smooth Y.stage f) :
    (ConcreteCategory.hom (X := X) (Y := Y) ⟨f,h⟩ : X → Y) = f := rfl

theorem coe_id (X : StageCat) : (𝟙 X : X → X) = fun x => x := rfl

theorem coe_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = fun x => g (f x) := rfl

instance : HasForget₂ StageCat TopCat where
  forget₂ := {
    obj X := TopCat.of X
    map f := TopCat.ofHom ⟨f, f.continuous⟩
    map_id _ := rfl
    map_comp _ _ := rfl }
  forget_comp := rfl

/-- Forgetful functor to topological spaces. -/
abbrev space : StageCat ⥤ TopCat := forget₂ _ _

@[simp] theorem space_map_apply (f : X ⟶ Y) (x : X) : space.map f x = f x := rfl

/-- Constant map. -/
def const (y : Y) : X ⟶ Y := ⟨fun _ => y, X.stage.smooth_const Y.stage⟩

@[simp] theorem const_apply (y : Y) (x : X) : (const y : X ⟶ Y) x = y := rfl

/-- Restriction to an open subset. -/
@[instance_reducible] def cut (X : StageCat) (U : Opens X) : StageCat :=
  of (X.stage.cut U)

def incl (U : Opens X) : X.cut U ⟶ X :=
  ⟨_, X.stage.smooth_cut U⟩

@[simp] theorem incl_apply (U : Opens X) (x : U) : incl U x = x := rfl

/-- The manifold on a finite dimensional normed space. -/
@[instance_reducible] def room (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : StageCat := of (Room E)

/-- A categorical isomorphism is an isomorphism of germs everywhere. -/
theorem localIso (e : X ≅ Y) (x : X) :
    X.stage.LocalIso Y.stage e.hom e.inv x :=
  ⟨⟨Eventually.of_forall (fun _ => CategoryTheory.congr_fun e.hom_inv_id _),
     Eventually.of_forall (fun _ => CategoryTheory.congr_fun e.inv_hom_id _)⟩,
   e.hom.smooth x, e.inv.smooth _⟩

end StageCat

/-- Complex manifolds as a category. -/
structure SceneCat where
  carrier : Type
  [str : TopologicalSpace carrier]
  scene : Scene carrier

namespace SceneCat

attribute [instance] str
instance : CoeSort SceneCat Type := ⟨carrier⟩
attribute [coe] carrier

variable {X Y Z : SceneCat}

instance (X : SceneCat) : T2Space X := X.scene.t2
instance (X : SceneCat) : SecondCountableTopology X := X.scene.secondCountable

/-- Bundle a scene. -/
@[instance_reducible] def of {A : Type} [TopologicalSpace A] (M : Scene A) : SceneCat where
  carrier := A
  scene := M

/-- Morphisms in `SceneCat`. -/
structure Hom (X Y : SceneCat) where
  toFun' : X → Y
  property : X.scene.Hol Y.scene toFun'

instance : Category SceneCat where
  Hom := Hom
  id X := ⟨_, X.scene.hol_id⟩
  comp f g := ⟨_, f.property.trans g.property⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Copy of morphism data to serve as bundled functions for the
`ConcreteCategory` instance. -/
@[ext]
structure Arrow (X Y : SceneCat) where
  toFun : X → Y
  property : X.scene.Hol Y.scene toFun

instance : FunLike (Arrow X Y) X Y where
  coe := Arrow.toFun
  coe_injective _ _ := Arrow.ext

instance : ConcreteCategory SceneCat Arrow where
  hom f := ⟨_, f.property⟩
  ofHom f := ⟨_, f.property⟩
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

@[ext] theorem ext {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.ext_apply h

theorem Hom.hol (f : X ⟶ Y) : X.scene.Hol Y.scene f := f.property

theorem Hom.continuous (f : X ⟶ Y) : Continuous f := f.hol.continuous

/-- Bundle a holomorphic map as a morphism. -/
def homMk (f : X → Y) (h : X.scene.Hol Y.scene f) : X ⟶ Y := ⟨f,h⟩

@[simp] theorem coe_homMk (f : X → Y) (h : X.scene.Hol Y.scene f) :
    (homMk f h : X → Y) = f := rfl

@[simp] theorem coe_mk (f : X → Y) (h : X.scene.Hol Y.scene f) :
    (ConcreteCategory.hom (X := X) (Y := Y) ⟨f,h⟩ : X → Y) = f := rfl

theorem coe_id (X : SceneCat) : (𝟙 X : X → X) = fun x => x := rfl

theorem coe_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X → Z) = fun x => g (f x) := rfl

abbrev stage (X : SceneCat) : Stage X := X.scene.toStage

theorem Hom.smooth (f : X ⟶ Y) : X.stage.Smooth Y.stage f := f.hol.smooth

instance : HasForget₂ SceneCat StageCat where
  forget₂ := {
    obj X := StageCat.of X.stage
    map f := ⟨f, f.smooth⟩
    map_id _ := rfl
    map_comp _ _ := rfl }
  forget_comp := rfl

/-- Forgetful functor to smooth manifolds. -/
abbrev forget : SceneCat ⥤ StageCat := forget₂ _ _

@[simp] theorem forget_map_apply (f : X ⟶ Y) (x : X) : forget.map f x = f x := rfl

instance : HasForget₂ SceneCat TopCat where
  forget₂ := forget ⋙ StageCat.space
  forget_comp := rfl

/-- Forgetful functor to topological spaces. -/
abbrev space : SceneCat ⥤ TopCat := forget₂ _ _

@[simp] theorem space_map_apply (f : X ⟶ Y) (x : X) : space.map f x = f x := rfl

/-- Constant map. -/
def const (y : Y) : X ⟶ Y := ⟨fun _ => y, X.scene.hol_const Y.scene⟩

@[simp] theorem const_apply (y : Y) (x : X) : (const y : X ⟶ Y) x = y := rfl

/-- Restriction to an open subset. -/
@[instance_reducible] def cut (X : SceneCat) (U : Opens X) : SceneCat :=
  of (X.scene.cut U)

def incl (U : Opens X) : X.cut U ⟶ X :=
  ⟨_, X.scene.hol_cut U⟩

@[simp] theorem incl_apply (U : Opens X) (x : U) : incl U x = x := rfl

/-- The manifold on a finite dimensional normed space. -/
@[instance_reducible] def salon (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : SceneCat := of (Salon E)

/-- A categorical isomorphism is an isomorphism of germs everywhere. -/
theorem localIso (e : X ≅ Y) (x : X) :
    X.scene.LocalIso Y.scene e.hom e.inv x :=
  ⟨StageCat.localIso (forget.mapIso e) x, e.hom.hol x⟩

/-- Opposite complex structure. -/
@[instance_reducible] def conjugate : SceneCat ⥤ SceneCat where
  obj X := of X.scene.opp
  map f := ⟨_, f.hol.opp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem conjugate_map_apply (f : X ⟶ Y) (x : X) : conjugate.map f x = f x := rfl

/-- Conjugation is involutive. -/
def involution : conjugate ⋙ conjugate ≅ 𝟭 SceneCat where
  hom := {
    app X := ⟨fun x => x, Scene.hol_opp_left.mpr X.scene.opp.hol_id⟩
    naturality _ _ _ := rfl }
  inv := {
    app X := ⟨fun x => x, Scene.hol_opp_left.mp X.scene.opp.hol_id⟩
    naturality _ _ _ := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem involution_hom_apply (x : X) : involution.hom.app X x = x := rfl
theorem involution_inv_apply (x : X) : involution.inv.app X x = x := rfl

end SceneCat

namespace Stage

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
variable {M : Stage A} {N : Stage B} {f : A → B}

def Smooth.hom (hf : M.Smooth N f) : StageCat.of M ⟶ StageCat.of N := ⟨f, hf⟩

@[simp] theorem Smooth.coe_hom (hf : M.Smooth N f) : (hf.hom : A → B) = f := rfl

end Stage

namespace Scene

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
variable {M : Scene A} {N : Scene B} {f : A → B}

def Hol.hom (hf : M.Hol N f) : SceneCat.of M ⟶ SceneCat.of N := ⟨f, hf⟩

@[simp] theorem Hol.coe_hom (hf : M.Hol N f) : (hf.hom : A → B) = f := rfl

end Scene

namespace StageCat

instance : ProdCat StageCat where
  prod X Y := of (X.stage.prod Y.stage)
  fst X Y := ⟨_, X.stage.smooth_fst Y.stage⟩
  snd X Y := ⟨_, X.stage.smooth_snd Y.stage⟩
  fork f g := ⟨_, f.smooth.prodMk g.smooth⟩
  fork_fst _ _ := rfl
  fork_snd _ _ := rfl
  ext h k := ext fun x => Prod.ext (CategoryTheory.congr_fun h x) (CategoryTheory.congr_fun k x)

variable {A X Y X' Y' : StageCat}

theorem prod_eq (X Y : StageCat) : X ×ᶜ Y = of (X.stage.prod Y.stage) := rfl

@[simp] theorem fst_apply (p : ↑(X ×ᶜ Y)) : ProdCat.fst X Y p = p.1 := rfl
@[simp] theorem snd_apply (p : ↑(X ×ᶜ Y)) : ProdCat.snd X Y p = p.2 := rfl

@[simp] theorem fork_apply (f : A ⟶ X) (g : A ⟶ Y) (a : A) :
    ProdCat.fork f g a = (f a, g a) := rfl

@[simp] theorem pm_apply (f : X ⟶ X') (g : Y ⟶ Y') (p : ↑(X ×ᶜ Y)) :
    ProdCat.pm f g p = (f p.1, g p.2) := rfl

theorem cmp_space (X Y : StageCat) :
    ProdCat.cmp space X Y = 𝟙 (space.obj X ×ᶜ space.obj Y) := rfl

theorem preserves_space : ProdCat.Preserves space :=
  fun X Y => (inferInstance : IsIso (𝟙 (space.obj X ×ᶜ space.obj Y)))

end StageCat

namespace SceneCat

instance : ProdCat SceneCat where
  prod X Y := of (X.scene.prod Y.scene)
  fst X Y := ⟨_, X.scene.hol_fst Y.scene⟩
  snd X Y := ⟨_, X.scene.hol_snd Y.scene⟩
  fork f g := ⟨_, f.hol.prodMk g.hol⟩
  fork_fst _ _ := rfl
  fork_snd _ _ := rfl
  ext h k := ext fun x => Prod.ext (CategoryTheory.congr_fun h x) (CategoryTheory.congr_fun k x)

variable {A X Y X' Y' : SceneCat}

theorem prod_eq (X Y : SceneCat) : X ×ᶜ Y = of (X.scene.prod Y.scene) := rfl

@[simp] theorem fst_apply (p : ↑(X ×ᶜ Y)) : ProdCat.fst X Y p = p.1 := rfl
@[simp] theorem snd_apply (p : ↑(X ×ᶜ Y)) : ProdCat.snd X Y p = p.2 := rfl

@[simp] theorem fork_apply (f : A ⟶ X) (g : A ⟶ Y) (a : A) :
    ProdCat.fork f g a = (f a, g a) := rfl

@[simp] theorem pm_apply (f : X ⟶ X') (g : Y ⟶ Y') (p : ↑(X ×ᶜ Y)) :
    ProdCat.pm f g p = (f p.1, g p.2) := rfl

theorem cmp_space (X Y : SceneCat) :
    ProdCat.cmp space X Y = 𝟙 (space.obj X ×ᶜ space.obj Y) := rfl

theorem preserves_space : ProdCat.Preserves space :=
  fun X Y => (inferInstance : IsIso (𝟙 (space.obj X ×ᶜ space.obj Y)))

theorem cmp_forget (X Y : SceneCat) :
    ProdCat.cmp forget X Y = 𝟙 (forget.obj X ×ᶜ forget.obj Y) := rfl

theorem preserves_forget : ProdCat.Preserves forget :=
  fun X Y => (inferInstance : IsIso (𝟙 (forget.obj X ×ᶜ forget.obj Y)))

theorem cmp_conjugate (X Y : SceneCat) :
    ProdCat.cmp conjugate X Y = 𝟙 (conjugate.obj X ×ᶜ conjugate.obj Y) := rfl

theorem preserves_conjugate : ProdCat.Preserves conjugate :=
  fun X Y => (inferInstance : IsIso (𝟙 (conjugate.obj X ×ᶜ conjugate.obj Y)))

end SceneCat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
