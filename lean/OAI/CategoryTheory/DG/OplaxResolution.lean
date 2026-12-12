import OAI.CategoryTheory.DG.Chains.Cofibrations
import OAI.CategoryTheory.DG.RestrictionOfScalars

/-!
A vertical oplax monoidal resolution induces compatible resolutions of algebra and module
representations.
-/

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

abbrev Index (X : TotalRep) := X.base.Obj

abbrev mapIndex {X Y : TotalRep} (f : X ⟶ Y) : Index X → Index Y := f.base.obj

abbrev rep (X : TotalRep) : DGModule X.base := X.rep

structure Data where
  M (X : TotalRep) : DGModule X.base
  map {X Y : TotalRep} (f : X ⟶ Y) : M X ⟶ DGModule.restrict f.base (M Y)
  unit : M (𝟙_ TotalRep) ⟶ rep (𝟙_ TotalRep)
  pair (X Y : TotalRep) : M (X ⊗ Y) ⟶ (M X).externalTensor (M Y)

namespace Data

abbrev fiberObj (s : Data) (X) (a : Index X) := (s.M X).C a

abbrev mapPiece (s : Data) {X Y : TotalRep} (f : X ⟶ Y) (a : Index X) :
    s.fiberObj X a ⟶ s.fiberObj Y (mapIndex f a) := (s.map f).app a

abbrev unitComponent (s : Data) : s.fiberObj (𝟙_ TotalRep) () ⟶ 𝟙_ Cochain := s.unit.app ()

abbrev tensorComponent (s : Data) (X Y) (a : Index X) (b : Index Y) :
    s.fiberObj (X ⊗ Y) (a, b) ⟶ s.fiberObj X a ⊗ s.fiberObj Y b :=
  (s.pair X Y).app (a, b)

end Data

structure OplaxLift extends Data where
  id (X a) : toData.mapPiece (𝟙 X) a = 𝟙 _
  comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) (a) :
    toData.mapPiece (f ≫ g) a = toData.mapPiece f a ≫ toData.mapPiece g (mapIndex f a)
  natural {X Y X' Y'} (f : X ⟶ X') (g : Y ⟶ Y') (a b) :
    toData.tensorComponent X Y a b ≫ (toData.mapPiece f a ⊗ₘ toData.mapPiece g b) =
      toData.mapPiece (f ⊗ₘ g) (a, b) ≫ toData.tensorComponent X' Y' (mapIndex f a) (mapIndex g b)

  left (X a) :
    (λ_ (toData.fiberObj X a)).inv =
      toData.mapPiece (λ_ X).inv a ≫ toData.tensorComponent (𝟙_ TotalRep) X () a ≫ toData.unitComponent ▷ₘ _
  right (X a) :
    (ρ_ (toData.fiberObj X a)).inv =
      toData.mapPiece (ρ_ X).inv a ≫ toData.tensorComponent X (𝟙_ TotalRep) a () ≫ _ ◁ₘ toData.unitComponent
  assoc (X Y Z a b c) :
    toData.tensorComponent (X ⊗ Y) Z (a, b) c ≫ toData.tensorComponent X Y a b ▷ₘ _ ≫ (α_ _ _ _).hom =
      toData.mapPiece (α_ X Y Z).hom ((a, b), c) ≫
        toData.tensorComponent X (Y ⊗ Z) a (b, c) ≫ _ ◁ₘ toData.tensorComponent Y Z b c

namespace OplaxLift

open TotalRepOver
variable (s : OplaxLift)

def functor : TotalRep ⥤ TotalRep where
  obj X := ⟨X.base, s.M X⟩
  map f := ⟨f.base, s.map f⟩
  map_id X := hom_ext rfl (fun a => heq_of_eq (s.id X a))
  map_comp f g := hom_ext rfl (fun a => heq_of_eq (s.comp f g a))

def eps : s.functor.obj (𝟙_ TotalRep) ⟶ 𝟙_ TotalRep :=
  ⟨𝟙 _, s.unit⟩

def delta (X Y) :
    s.functor.obj (X ⊗ Y) ⟶ s.functor.obj X ⊗ s.functor.obj Y :=
  ⟨𝟙 _, s.pair X Y⟩

lemma delta_nat {X Y X' Y' : TotalRep} (f : X ⟶ X') (g : Y ⟶ Y') :
    s.delta X Y ≫ (s.functor.map f ⊗ₘ s.functor.map g) =
      s.functor.map (f ⊗ₘ g) ≫ s.delta X' Y' :=
  hom_ext rfl (fun a => heq_of_eq (s.natural f g a.1 a.2))

lemma delta_left (X) :
    (λ_ (s.functor.obj X)).inv =
      s.functor.map (λ_ X).inv ≫ s.delta _ X ≫ s.eps ▷ₘ _ :=
  hom_ext (by
    change (λ_ X.base).inv =
      (λ_ X.base).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ₘ _
    rw [id_whiskerRight, id_comp, comp_id])
    (fun a => heq_of_eq (s.left X a))

lemma delta_right (X) :
    (ρ_ (s.functor.obj X)).inv =
      s.functor.map (ρ_ X).inv ≫ s.delta X _ ≫ _ ◁ₘ s.eps :=
  hom_ext (by
    change (ρ_ X.base).inv =
      (ρ_ X.base).inv ≫ 𝟙 _ ≫ _ ◁ₘ 𝟙 _
    rw [whiskerLeft_id, id_comp, comp_id])
    (fun a => heq_of_eq (s.right X a))

lemma delta_assoc (X Y Z) :
    s.delta (X ⊗ Y) Z ≫ s.delta X Y ▷ₘ s.functor.obj Z ≫ (α_ _ _ _).hom =
      s.functor.map (α_ X Y Z).hom ≫ s.delta X (Y ⊗ Z) ≫ _ ◁ₘ s.delta Y Z :=
  hom_ext (by
    change 𝟙 _ ≫ 𝟙 _ ▷ₘ _ ≫ (α_ X.base Y.base Z.base).hom =
      (α_ X.base Y.base Z.base).hom ≫ 𝟙 _ ≫ _ ◁ₘ 𝟙 _
    simp)
    (fun a => heq_of_eq (s.assoc X Y Z a.1.1 a.1.2 a.2))

instance : s.functor.OplaxMonoidal where
  η := s.eps
  δ := s.delta
  δ_natural_left f X := by
    simpa only [s.functor.map_id, tensorHom_id] using s.delta_nat f (𝟙 X)
  δ_natural_right X f := by
    simpa only [s.functor.map_id, id_tensorHom] using s.delta_nat (𝟙 X) f
  oplax_left_unitality := s.delta_left
  oplax_right_unitality := s.delta_right
  oplax_associativity := s.delta_assoc

end OplaxLift

end

end OAI.CategoryTheory.DG.BarResolution

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category
local infixr:81 " ◁ₘ " => MonoidalCategoryStruct.whiskerLeft
local infixl:82 " ▷ₘ " => MonoidalCategoryStruct.whiskerRight

@[implicit_reducible]
def identityOplaxLift : OplaxLift where
  M := rep
  map f := f.hom
  unit := 𝟙 _
  pair X Y := 𝟙 _
  id _ _ := rfl
  comp _ _ _ := rfl
  natural _ _ _ _ := rfl
  left X a := by
    change (λ_ _).inv = (λ_ ((rep X).C a)).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ₘ _
    simp
  right X a := by
    change (ρ_ _).inv = (ρ_ ((rep X).C a)).inv ≫ 𝟙 _ ≫ _ ◁ₘ 𝟙 _
    simp
  assoc X Y Z a b c := by
    change 𝟙 _ ≫ 𝟙 _ ▷ₘ _ ≫ (α_ _ _ _).hom =
      (α_ ((rep X).C a) ((rep Y).C b) ((rep Z).C c)).hom ≫ 𝟙 _ ≫ _ ◁ₘ 𝟙 _
    simp

namespace OplaxLift

@[ext]
structure FiberMap (s t : OplaxLift) where
  app (X a) : s.fiberObj X a ⟶ t.fiberObj X a
  comm {X Y} (f : X ⟶ Y) (a) :
    s.mapPiece f a ≫ app Y (mapIndex f a) = app X a ≫ t.mapPiece f a
  unitComponent : app (𝟙_ TotalRep) () ≫ t.unitComponent = s.unitComponent
  tensorComponent (X Y a b) :
    app (X ⊗ Y) (a, b) ≫ t.tensorComponent X Y a b =
      s.tensorComponent X Y a b ≫ (app X a ⊗ₘ app Y b)

variable {s t u : OplaxLift}

@[ext]
structure Hom (s t : OplaxLift) extends FiberMap s t where
  linear (X) {a b} (x : X.base.homComplex a b) (m) :
    app X b (((s.M X).act a b).e x m) =
      ((t.M X).act a b).e x (app X a m)

def FiberMap.id (s) : FiberMap s s where
  app _ _ := 𝟙 _
  comm _ _ := rfl
  unitComponent := rfl
  tensorComponent _ _ _ _ := by rw [id_tensorHom_id]; rfl

def FiberMap.seq (i : FiberMap s t) (j : FiberMap t u) : FiberMap s u where
  app X a := i.app X a ≫ j.app X a
  comm _ _ := by rw [← Category.assoc,i.comm,Category.assoc,j.comm]; rfl
  unitComponent := by rw [Category.assoc,j.unitComponent,i.unitComponent]
  tensorComponent _ _ _ _ := by
    rw [Category.assoc, j.tensorComponent, ← Category.assoc, i.tensorComponent, Category.assoc,
      tensorHom_comp_tensorHom]

instance : Category OplaxLift where
  Hom := OplaxLift.Hom
  id s := ⟨FiberMap.id s, by intros; rfl⟩
  comp {s t u} i j := ⟨i.toFiberMap.seq j.toFiberMap, by
    intro X a b x m
    dsimp only [FiberMap.seq]
    rw [Chains.comp_apply, i.linear, j.linear]; rfl⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Hom.module (i : s ⟶ t) (X) : s.M X ⟶ t.M X :=
  { app := i.app X
    linear := i.linear X }

def Hom.transform (i : s ⟶ t) : s.functor ⟶ t.functor where
  app X := ⟨𝟙 _, i.module X⟩
  naturality _ _ f :=
    TotalRepOver.hom_ext rfl (fun a => heq_of_eq (i.comm f a))

open Functor.OplaxMonoidal

lemma Hom.transform_unit (i : s ⟶ t) :
    i.transform.app _ ≫ η t.functor = η s.functor :=
  TotalRepOver.hom_ext rfl (fun _ => heq_of_eq i.unitComponent)

lemma Hom.transform_pair (i : s ⟶ t) (X Y) :
    i.transform.app (X ⊗ Y) ≫ δ t.functor X Y =
      δ s.functor X Y ≫ (i.transform.app X ⊗ₘ i.transform.app Y) :=
  TotalRepOver.hom_ext (by
    change 𝟙 (X.base ⊗ Y.base) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    rw [id_tensorHom_id])
    (fun a => heq_of_eq (i.tensorComponent X Y a.1 a.2))

end OplaxLift

end

end OAI.CategoryTheory.DG.BarResolution

namespace OAI.CategoryTheory.DG.BarResolution

noncomputable section

open _root_.CategoryTheory MonoidalCategory Limits OAI.Algebra.BigradedComplex BigradedDG _root_.OAI.CategoryTheory.DG.DGCat
  Chains

set_option backward.isDefEq.respectTransparency false

open Category

open Functor.OplaxMonoidal

structure Resolution where
  oplaxLift : OplaxLift
  augmentation : oplaxLift ⟶ identityOplaxLift
  hp (X) : (oplaxLift.M X).ProjectivelyCofibrant
  weakEq_module (X) : WeakEq (augmentation.module X)
  iso_eta : IsIso (η oplaxLift.functor)

namespace Resolution

variable (d : Resolution)

/-- Vertical oplax resolution. -/
abbrev R := d.oplaxLift.functor

def aug : d.R ⟶ 𝟭 TotalRep := d.augmentation.transform

instance : IsIso (η d.oplaxLift.functor) := d.iso_eta

@[reassoc]
lemma pair (X Y : TotalRep) :
    δ d.R X Y ≫ (d.aug.app X ⊗ₘ d.aug.app Y) =
      d.aug.app (X ⊗ Y) :=
  (d.augmentation.transform_pair X Y).symm

lemma unit : d.aug.app _ = η d.R :=
  d.augmentation.transform_unit

lemma weakEq (X : TotalRep) : WeakEq (d.aug.app X).hom :=
  d.weakEq_module X

end Resolution

end

end OAI.CategoryTheory.DG.BarResolution

/-! ## Resolutions -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}
  {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}
  {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

variable (r : BarResolution.Resolution)
open Functor.OplaxMonoidal

namespace BarResolution.Resolution

theorem aug_unzip {X Y Z : TotalRep} (f : X ⟶ Y ⊗ Z) :
    r.aug.app X ≫ f =
      (r.R.map f ≫ δ r.R Y Z) ≫ (r.aug.app Y ⊗ₘ r.aug.app Z) := by
  rw [assoc, r.pair]
  exact (r.aug.naturality f).symm

theorem aug_out {X : TotalRep} (f : X ⟶ 𝟙_ TotalRep) :
    r.aug.app X ≫ f =
      r.R.map f ≫ η r.R := by
  rw [← r.unit]
  exact (r.aug.naturality f).symm

end BarResolution.Resolution

namespace AlgebraRep

def resolve (K : AlgebraRep A) : AlgebraRep A where
  obj x := (r.R.obj (K.total.obj x)).rep
  map f := (r.R.map (K.total.map f)).hom
  split p := TotalRep.tensorHom (r.R.map (K.total.split p) ≫ δ r.R _ _)
  unit v := (r.R.map (K.total.unit v) ≫ η r.R).hom
  law := (K.total.post r.R).law

def Map.resolve (c : Map a K L) :
    Map a (K.resolve r) (L.resolve r) where
  app x := (r.R.map (c.total.app x)).hom
  maps := {
    nat h := (c.total.post r.R).maps.nat h
    split p := (c.total.post r.R).maps.split p
    unit v := (c.total.post r.R).maps.unit v
  }

def augmentation (K : AlgebraRep A) : K.resolve r ⟶ K where
  app x := (r.aug.app (K.total.obj x)).hom
  maps := {
    nat f := r.aug.naturality (K.total.map f)
    split p := r.aug_unzip (K.total.split p)
    unit v := r.aug_out (K.total.unit v)
  }

theorem weakEq_augmentation (K : AlgebraRep A) : WeakEq (K.augmentation r) :=
  fun x => r.weakEq (K.total.obj x)

theorem hp_resolve (K : AlgebraRep A) (x) : DGModule.ProjectivelyCofibrant ((K.resolve r).obj x) :=
  r.hp (K.total.obj x)

theorem Map.total_ext_app {c c' : Map a K L} (h : ∀ x, c.total.app x = c'.total.app x) :
    c = c' :=
  Map.ext (funext fun x => eq_of_heq (TotalRepOver.Hom.mk.inj (h x)).2)

theorem resolve_refl (K : AlgebraRep A) :
    K.refl.resolve r = (K.resolve r).refl :=
  Map.total_ext_app fun x => r.R.map_id (K.total.obj x)

theorem Map.resolve_comp (c : Map a K L) (d : Map b L T) :
    (c.comp d).resolve r = (c.resolve r).comp (d.resolve r) :=
  total_ext_app fun x => r.R.map_comp (c.total.app x) (d.total.app _)

theorem Map.augmentation_resolve (c : Map a K L) :
    (c.resolve r).comp (L.augmentation r) = (K.augmentation r).comp c :=
  total_ext_app fun x => r.aug.naturality (c.total.app x)

end AlgebraRep

/-! ## Resolve broad modules -/

namespace ModuleRep

def rawResolve (M : ModuleRep K X) : ModuleRep (K.resolve r) X where
  obj x := (r.R.obj (M.total.obj x)).rep
  map f := (r.R.map (M.total.map f)).hom
  split p := TotalRep.tensorHom (r.R.map (M.total.split p) ≫ δ r.R _ _)
  law := (M.total.post r.R).law

def rawMap (f : Map c u M N) :
    Map (c.resolve r) u (M.rawResolve r) (N.rawResolve r) where
  app x := (r.R.map (f.total.app x)).hom
  maps := {
    nat h := (f.total.post r.R).maps.nat h
    split p := (f.total.post r.R).maps.split p
  }

def rawAugmentation (M : ModuleRep K X) : Map (K.augmentation r) X.refl (M.rawResolve r) M where
  app x := (r.aug.app (M.total.obj x)).hom
  maps := {
    nat f := r.aug.naturality (M.total.map f)
    split p := r.aug_unzip (M.total.split p)
  }

def resolve (M : ModuleRep K X) : ModuleRep K X :=
  (M.rawResolve r).changeCoeff (K.augmentation r)

def augmentation (M : ModuleRep K X) : M.resolve r ⟶ M :=
  changeCoeffFactor (K.augmentation r) K.refl (M.rawAugmentation r)

theorem weakEq_augmentation (M : ModuleRep K X) : WeakEq (M.augmentation r) :=
  fun x => r.weakEq (M.total.obj x)

theorem hp_resolve (M : ModuleRep K X) (x) : DGModule.ProjectivelyCofibrant ((M.resolve r).obj x) :=
  r.hp (M.total.obj x)

def Map.resolve (f : Map c u M N) :
    Map c u (M.resolve r) (N.resolve r) :=
  ((M.rawResolve r).changeCoeffCocartesian (K.augmentation r)).test c u
    ((rawMap r f).comp ((N.rawResolve r).changeCoeffMap (L.augmentation r)))
    (fun x => (r.aug.naturality (c.total.app x)).symm)
    (rawMap r f).app
    (fun _ => rfl)

theorem Map.total_ext_app {f g : Map c u M N} (h : ∀ x, f.total.app x = g.total.app x) :
    f = g :=
  Map.ext (funext fun x => eq_of_heq (TotalRepOver.Hom.mk.inj (h x)).2)

theorem resolve_refl (M : ModuleRep K X) :
    M.refl.resolve r = (M.resolve r).refl :=
  Map.total_ext_app fun x => r.R.map_id (M.total.obj x)

theorem Map.resolve_comp (f : Map c u M N) (g : Map d w N P) :
    (f.comp g).resolve r = (f.resolve r).comp (g.resolve r) :=
  total_ext_app fun x => r.R.map_comp (f.total.app x) (g.total.app _)

theorem Map.augmentation_resolve (f : Map c u M N) :
    (f.resolve r).comp (N.augmentation r) = (M.augmentation r).comp f :=
  total_ext_app fun x => r.aug.naturality (f.total.app x)

variable (K X)

def resolutionFun : ModuleRep K X ⥤ ModuleRep K X where
  obj := resolve r
  map := Map.resolve r
  map_id := resolve_refl r
  map_comp := Map.resolve_comp r

def resolutionFunAugmentation : resolutionFun K X r ⟶ 𝟭 _ where
  app := ModuleRep.augmentation r
  naturality _ _ := Map.augmentation_resolve r

end ModuleRep

end

end OAI.CategoryTheory.DG
