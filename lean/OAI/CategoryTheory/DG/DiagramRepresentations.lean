import OAI.CategoryTheory.DG.ExternalTensor
import OAI.CategoryTheory.DG.ModuleDiagram

/-!
Representations of algebra and module diagrams carry compatible splitting maps. Module cocones
induce functors into the category of Segal representations.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DGModule

variable {V W U : Type} {loose : Bool}
  {j : V → W} {k : W → U}
  {A : AlgebraDiagram V DG.DGCat} {B : AlgebraDiagram W DG.DGCat} {D : AlgebraDiagram U DG.DGCat}
  {a : AlgebraDiagram.Map j A B} {b : AlgebraDiagram.Map k B D}

section
variable {A₁ A₂ A₃ : DG.DGCat} {M₁ : DGModule A₁} {M₂ : DGModule A₂} {M₃ : DGModule A₃}

def TotalRep.tensorArrow (f : A₁ ⟶ A₂ ⊗ A₃) (g : M₁ ⟶ restrict f (M₂.externalTensor M₃)) :
    (show TotalRep from ⟨_, M₁⟩) ⟶ ⟨_, M₂⟩ ⊗ ⟨_, M₃⟩ :=
  ⟨f, g⟩

def TotalRep.unitArrow (f : A₁ ⟶ 𝟙_ DG.DGCat) (g : M₁ ⟶ restrict f scalar) :
    (show TotalRep from ⟨_, M₁⟩) ⟶ 𝟙_ TotalRep :=
  ⟨f, g⟩

end

structure AlgebraRep (A : AlgebraDiagram V DG.DGCat) where
  obj (x) : DGModule (A.obj x)
  map {x y} (f : VertexString.ActiveMap false x y) :
    obj x ⟶ restrict (A.map f) (obj y)
  split {x l r} (p : CutAt x l r) :
    obj x ⟶ restrict (A.split p) (externalTensor (obj l) (obj r))
  unit (v) : obj (one v) ⟶ restrict (A.unit v) scalar
  law : @AlgebraDiagram.Law V TotalRep inferInstance inferInstance
    (fun x => ⟨_, obj x⟩)
    (fun f => ⟨A.map f, map f⟩)
    (fun p => TotalRep.tensorArrow (A.split p) (split p))
    (fun v => TotalRep.unitArrow (A.unit v) (unit v))

def AlgebraRep.total (K : AlgebraRep A) : AlgebraDiagram V TotalRep where
  obj x := ⟨_, K.obj x⟩
  map f := ⟨A.map f, K.map f⟩
  split p := TotalRep.tensorArrow (A.split p) (K.split p)
  unit v := TotalRep.unitArrow (A.unit v) (K.unit v)
  law := K.law

variable {K : AlgebraRep A} {L : AlgebraRep B} {T : AlgebraRep D}
  {X : ModuleDiagram A loose} {Y : ModuleDiagram B loose} {Z : ModuleDiagram D loose}

/-- Representation layer of a module. -/
structure ModuleRep (K : AlgebraRep A) (X : ModuleDiagram A loose) where
  obj (x) : DGModule (X.obj x)
  map {x y} (f : VertexString.ActiveMap loose x y) :
    obj x ⟶ restrict (X.map f) (obj y)
  split {x l r} (p : CutAt x l r) :
    obj x ⟶ restrict (X.split p) (externalTensor (K.obj l) (obj r))
  law : ModuleDiagram.Law K.total
    (fun x => ⟨_, obj x⟩)
    (fun f => ⟨X.map f, map f⟩)
    (fun p => TotalRep.tensorArrow (X.split p) (split p))

def ModuleRep.total (N : ModuleRep K X) : ModuleDiagram K.total loose where
  obj x := ⟨_, N.obj x⟩
  map f := ⟨X.map f, N.map f⟩
  split p := TotalRep.tensorArrow (X.split p) (N.split p)
  law := N.law

def AlgebraRep.Segal (K : AlgebraRep A) : Prop :=
  ∀ ⦃x l r⦄ (p : CutAt x l r), WeakEq (K.split p)

def ModuleRep.Segal (N : ModuleRep K X) : Prop :=
  ∀ ⦃x l r⦄ (p : CutAt x l r), WeakEq (N.split p)

/-- Module fibre at a colour. -/
abbrev ModuleRep.atVertex (N : ModuleRep K X) (v : V) : DGModule (X.atVertex v) := N.obj (one v)

/-! ## Maps, categories -/

namespace AlgebraRep

@[ext] structure Map (a : AlgebraDiagram.Map j A B) (K : AlgebraRep A) (L : AlgebraRep B) where
  app (x) : K.obj x ⟶ restrict (a.app x) (L.obj (x.relabel j))
  maps : AlgebraDiagram.Maps j K.total L.total (fun x => ⟨a.app x, app x⟩)

def Map.total (c : Map a K L) : AlgebraDiagram.Map j K.total L.total where
  app x := ⟨a.app x, c.app x⟩
  maps := c.maps

def Map.comp (c : Map a K L) (d : Map b L T) :
    Map (a.comp b) K T where
  app x := overComp (c.app x) (d.app _)
  maps := (c.total.comp d.total).maps

def refl (K : AlgebraRep A) : Map A.refl K K where
  app _ := 𝟙 _
  maps := K.total.refl.maps

def Map.Quasi (c : Map a K L) : Prop :=
  ∀ x, WeakEq (c.app x)

instance : Category (AlgebraRep A) where
  Hom := Map A.refl
  id := refl
  comp := Map.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev Map.component {L : AlgebraRep A} (f : K ⟶ L) (x) : K.obj x ⟶ L.obj x := f.app x

variable (A) in
def ev (x : VertexString V) : AlgebraRep A ⥤ DGModule (A.obj x) where
  obj K := K.obj x
  map f := f.app x
  map_id _ := rfl
  map_comp _ _ := rfl

instance : Relative (AlgebraRep A) := Relative.detect (AlgebraRep.ev A)

end AlgebraRep

variable {c : AlgebraRep.Map a K L} {d : AlgebraRep.Map b L T}
  {u : ModuleDiagram.Map a X Y} {w : ModuleDiagram.Map b Y Z}
  {M : ModuleRep K X} {N : ModuleRep L Y} {P : ModuleRep T Z}

namespace ModuleRep

@[ext] structure Map (c : AlgebraRep.Map a K L) (u : ModuleDiagram.Map a X Y)
    (M : ModuleRep K X) (N : ModuleRep L Y) where
  app (x) : M.obj x ⟶ restrict (u.app x) (N.obj (x.relabel j))
  maps : ModuleDiagram.Maps c.total M.total N.total (fun x => ⟨u.app x, app x⟩)

def Map.total (f : Map c u M N) : ModuleDiagram.Map c.total M.total N.total where
  app x := ⟨u.app x, f.app x⟩
  maps := f.maps

def Map.comp (f : Map c u M N) (g : Map d w N P) :
    Map (c.comp d) (u.comp w) M P where
  app x := overComp (f.app x) (g.app _)
  maps := (f.total.comp g.total).maps

def refl (M : ModuleRep K X) : Map K.refl X.refl M M where
  app _ := 𝟙 _
  maps := M.total.refl.maps

def Map.Quasi (f : Map c u M N) : Prop :=
  ∀ x, WeakEq (f.app x)

abbrev Map.atVertex (f : Map c u M N) (v) :
    M.atVertex v ⟶ restrict (u.atVertex v) (N.atVertex (j v)) := f.app (one v)

instance : Category (ModuleRep K X) where
  Hom := Map K.refl X.refl
  id := refl
  comp := Map.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

abbrev Map.component {N : ModuleRep K X} (f : M ⟶ N) (x) : M.obj x ⟶ N.obj x := f.app x

variable (K X)

def ev (x : VertexString V) : ModuleRep K X ⥤ DGModule (X.obj x) where
  obj M := M.obj x
  map f := f.app x
  map_id _ := rfl
  map_comp _ _ := rfl

instance : Relative (ModuleRep K X) := Relative.detect (ModuleRep.ev K X)

theorem ev_homotopical (x : VertexString V) : Homotopical (ModuleRep.ev K X x) :=
  fun _ _ _ h => h x

end ModuleRep

section

private abbrev π := TotalRepOver.π (𝟭 DG.DGCat)

def AlgebraDiagram.base (I : AlgebraDiagram V TotalRep) : AlgebraDiagram V DG.DGCat where
  obj x := (I.obj x).base
  map f := (I.map f).base
  split p := (I.split p).base
  unit v := (I.unit v).base
  law := (I.post π).law

variable {I : AlgebraDiagram V TotalRep} {J : AlgebraDiagram W TotalRep}

def TotalRep.tensorHom {X Y Z : TotalRep} (p : X ⟶ Y ⊗ Z) :
    X.rep ⟶ restrict p.base (externalTensor Y.rep Z.rep) := p.hom

def AlgebraDiagram.algebraRep (I : AlgebraDiagram V TotalRep) : AlgebraRep I.base where
  obj x := (I.obj x).rep
  map t := (I.map t).hom
  split p := TotalRep.tensorHom (I.split p)
  unit v := (I.unit v).hom
  law := I.law

def ModuleDiagram.base (R : ModuleDiagram I loose) : ModuleDiagram I.base loose where
  obj x := (R.obj x).base
  map f := (R.map f).base
  split p := (R.split p).base
  law := (R.post π).law

def ModuleDiagram.moduleRep (R : ModuleDiagram I loose) : ModuleRep I.algebraRep R.base where
  obj x := (R.obj x).rep
  map t := (R.map t).hom
  split p := TotalRep.tensorHom (R.split p)
  law := R.law

def AlgebraDiagram.Map.base (i : Map j I J) : Map j I.base J.base where
  app x := (i.app x).base
  maps := (i.post π).maps

def AlgebraDiagram.Map.algebraRep (i : Map j I J) :
    AlgebraRep.Map i.base I.algebraRep J.algebraRep where
  app x := (i.app x).hom
  maps := i.maps

variable {i : AlgebraDiagram.Map j I J} {R : ModuleDiagram I loose} {S : ModuleDiagram J loose}

def ModuleDiagram.Map.base (f : Map i R S) : Map i.base R.base S.base where
  app x := (f.app x).base
  maps := (f.post π).maps

def ModuleDiagram.Map.moduleRep (f : Map i R S) :
    ModuleRep.Map i.algebraRep f.base R.moduleRep S.moduleRep where
  app x := (f.app x).hom
  maps := f.maps

end

/-! ## Reindexing -/

section

variable {X : ModuleDiagram A} {Y : ModuleDiagram B} {u : ModuleDiagram.Map a X Y}
  {M : ModuleRep K X} {N : ModuleRep L Y}

def ModuleRep.pre (M : ModuleRep K X) : ModuleRep K X.pre where
  obj := M.obj
  map f := M.map f.flex
  split := M.split
  law := M.total.pre.law

def ModuleRep.Map.pre (f : Map c u M N) : Map c u.pre M.pre N.pre where
  app := f.app
  maps := f.total.pre.maps

variable (K X)

/-- Discard module actions. -/
def ModuleRep.toPre : ModuleRep K X ⥤ ModuleRep K X.pre where
  obj := pre
  map f := ModuleRep.Map.pre f
  map_id _ := rfl
  map_comp _ _ := rfl

theorem ModuleRep.toPre_homotopical : Homotopical (toPre K X) :=
  fun _ _ _ h => h

end

/-! ## Homotopy category -/

variable (K X)

def ModuleRep.segalObjects : ObjectProperty (Ho (ModuleRep K X)) :=
  fun M => M.obj.Segal

abbrev SegalRep := (ModuleRep.segalObjects K X).FullSubcategory

namespace SegalRep

abbrev inclusion : SegalRep K X ⥤ Ho (ModuleRep K X) := (ModuleRep.segalObjects K X).ι

/-- Objectwise evaluation. -/
def ev (x : VertexString V) : SegalRep K X ⥤ Ho (DGModule (X.obj x)) :=
  inclusion K X ⋙ (ModuleRep.ev_homotopical K X x).lift

/-- Evaluation on module fibre at a colour. -/
abbrev atVertex (v : V) : SegalRep K X ⥤ Ho (DGModule (X.atVertex v)) :=
  SegalRep.ev K X (one v)

variable {K X}

def lift {loose' : Bool} {Y : ModuleDiagram B loose'} (F : ModuleRep K X ⥤ ModuleRep L Y)
    (d : Homotopical F) (s : ∀ ⦃M : ModuleRep K X⦄, M.Segal → (F.obj M).Segal) :
    SegalRep K X ⥤ SegalRep L Y :=
  (ModuleRep.segalObjects L Y).lift (inclusion K X ⋙ d.lift) (fun M => s M.property)

/-- Underlying broad module. -/
abbrev raw (M : SegalRep K X) : ModuleRep K X := M.obj.obj

theorem segal (M : SegalRep K X) : M.raw.Segal := M.property

end SegalRep

def ModuleRep.Segal.segalRep {K : AlgebraRep A} {X : ModuleDiagram A loose} {M : ModuleRep K X}
    (h : M.Segal) : SegalRep K X := ⟨.of M, h⟩

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category

universe v v' u u'

open VertexString MonoidalCategory

variable {V : Type}
section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : AlgebraDiagram V C}

namespace ModuleDiagram

noncomputable def snoc (X : ModuleDiagram A false) (v : V) : ModuleDiagram A where
  obj x := X.obj (x.snoc v)
  map f := X.map (f.snoc v)
  split p := X.split (p.snoc v)
  law := {
    map_id _ := by rw [VertexString.ActiveMap.id_snoc, X.law.map_id]
    map_comp f g := by rw [VertexString.ActiveMap.comp_snoc, X.law.map_comp]
    nat e := X.law.nat (e.snoc v)
    coassoc p q r s := X.law.coassoc (p.snoc v) q (r.snoc v) (s.snoc v)
    start x := X.law.start (x.snoc v)
  }

variable {X : ModuleDiagram A false} {Y : ModuleDiagram A}

noncomputable def Hom.snoc {Z : ModuleDiagram A false} (f : X.Hom Z) (v : V) :
    (X.snoc v).Hom (Z.snoc v) :=
  ⟨fun x => f.app (x.snoc v), fun a => f.maps.nat (a.snoc v), fun p => f.maps.split (p.snoc v)⟩

noncomputable def consume (Y : ModuleDiagram A) (v : V) : (Y.pre.snoc v).Hom Y where
  app x := Y.map (.consume x v)
  maps := {
    nat f := by
      change Y.map ((f.snoc v).flex) ≫ Y.map (.consume _ v) = Y.map (.consume _ v) ≫ Y.map f
      rw [← Y.law.map_comp, ← Y.law.map_comp, f.snoc_consume]
      rfl
    split {x l r} p := by
      have h := Y.law.nat (CutAt.Fits.consume v p)
      rw [A.law.map_id] at h
      exact h
  }

noncomputable def Hom.mate (f : X.Hom Y.pre) (v : V) : (X.snoc v).Hom Y :=
  (Hom.snoc f v).then (Y.consume v)

namespace SnocAdjunction

open VertexString.ActiveMap

variable (g : ∀ v, (X.snoc v).Hom Y)
  {x y : VertexString V} {v : V}

abbrev dup (hx : x.finalColor = v) : VertexString.ActiveMap false x (x.snoc v) :=
  (VertexString.ActiveMap.id (loose := false) x).grow hx

noncomputable def app (x : VertexString V) : X.obj x ⟶ Y.obj x :=
  X.map (.repeatLast x) ≫ (g x.finalColor).app x

theorem app_eq (hx : x.finalColor = v) :
    app g x = X.map (dup hx) ≫ (g v).app x := by subst v; rfl

theorem dup_consume (hx : x.finalColor = v) :
    (dup hx).flex.comp (.consume x v) = .id x := by
  subst v
  exact repeat_consume _

theorem natural_dup (f : VertexString.ActiveMap false x y) (hy : y.finalColor = v) :
    f.comp (dup hy) = (dup (f.finalColor_eq.trans hy)).comp (f.flex.snoc v) := by
  apply via_consume
  rw [flex_comp, VertexString.ActiveMap.assoc, dup_consume, flex_comp, VertexString.ActiveMap.assoc,
      snoc_consume,
    ← VertexString.ActiveMap.assoc, dup_consume]
  rfl

noncomputable def map : X.Hom Y.pre where
  app := app g
  maps := {
    nat {x y} f := by
      rw [app_eq g rfl, app_eq g f.finalColor_eq,
        ← X.law.map_comp_assoc, natural_dup, X.law.map_comp_assoc]
      erw [(g y.finalColor).maps.nat f.flex, Category.assoc]
      rfl
    split {x l r} p := by
      erw [app_eq g rfl, app_eq g p.finalColor_eq.symm, Category.assoc,
          (g x.finalColor).maps.split p]
      let e := (CutAt.Fits.id (loose := false) p).grow rfl
      erw [X.law.nat_assoc e, A.law.map_id, tensorHom_comp_tensorHom]
      exact congrArg (X.split p ≫ ·) (congrArg (· ⊗ₘ _) (id_comp _))
  }

theorem dup_tail (x : VertexString V) (v : V) :
    (dup (x.finalColor_snoc v)).comp ((VertexString.ActiveMap.consume x v).snoc v) = .id _ := by
  apply via_consume
  rw [flex_comp, VertexString.ActiveMap.assoc, snoc_consume, ← VertexString.ActiveMap.assoc,
      dup_consume]
  rfl

theorem mate_map (v : V) : Hom.mate (map g) v = g v := by
  apply Map.ext; funext x
  change app g (x.snoc v) ≫ Y.map (.consume x v) = _
  erw [app_eq g (x.finalColor_snoc v), Category.assoc,
    ← (g v).maps.nat (.consume x v), ← X.law.map_comp_assoc, dup_tail,
    X.law.map_id, id_comp]

theorem map_mate (f : X.Hom Y.pre) : map (fun v => Hom.mate f v) = f := by
  apply Map.ext; funext x
  change X.map (.repeatLast x) ≫ f.app (x.snoc _) ≫ Y.map (.consume x _) = _
  rw [f.maps.nat_assoc]
  change f.app x ≫ Y.map (repeatLast x).flex ≫ Y.map (.consume x _) = f.app x
  erw [← Y.law.map_comp, repeat_consume, Y.law.map_id, comp_id]

end SnocAdjunction

noncomputable def mateEquiv (X : ModuleDiagram A false) (Y : ModuleDiagram A) :
    X.Hom Y.pre ≃ (∀ v, (X.snoc v).Hom Y) where
  toFun f v := Hom.mate f v
  invFun := SnocAdjunction.map
  left_inv := SnocAdjunction.map_mate
  right_inv g := funext (SnocAdjunction.mate_map g)

end ModuleDiagram
end

namespace ModuleRep
variable {A : AlgebraDiagram V DG.DGCat} {K : AlgebraRep A} {X : ModuleDiagram A}

noncomputable def snoc {Z : ModuleDiagram A false} (M : ModuleRep K Z) (v : V) :
    ModuleRep K (Z.snoc v) where
  obj x := M.obj (x.snoc v)
  map f := M.map (f.snoc v)
  split p := M.split (p.snoc v)
  law := (M.total.snoc v).law

noncomputable def consume (N : ModuleRep K X) (v : V) :
    Map K.refl (X.consume v) (N.pre.snoc v) N where
  app x := N.map (.consume x v)
  maps := (N.total.consume v).maps

noncomputable def snocFunctor (K : AlgebraRep A) (Z : ModuleDiagram A false) (v : V) :
    ModuleRep K Z ⥤ ModuleRep K (Z.snoc v) where
  obj M := M.snoc v
  map f := ⟨fun x => f.app (x.snoc v), (ModuleDiagram.Hom.snoc f.total v).maps⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem homotopical_snocFunctor (K : AlgebraRep A) (Z : ModuleDiagram A false) (v : V) :
    Homotopical (snocFunctor K Z v) :=
  fun _ _ _ w x => w (x.snoc v)

variable {M : ModuleRep K X.pre} {N : ModuleRep K X}

noncomputable def mate (f : M ⟶ N.pre) (v : V) :
    Map K.refl (X.consume v) (M.snoc v) N :=
  ((snocFunctor K _ v).map f).comp (N.consume v)

private theorem total_lift (g : M.total.Hom N.total.pre)
    (h : ∀ x, (g.app x).base = 𝟙 _) :
    ∃ f : M ⟶ N.pre, f.total = g := by
  have k {S T : TotalRep} (f : S ⟶ T) {b : S.base ⟶ T.base} (e : f.base = b) :
      ∃ m, (⟨b,m⟩ : S ⟶ T) = f := by subst b; exact ⟨_,rfl⟩
  choose m hm using fun x => k (g.app x) (h x)
  exact ⟨⟨m, (funext hm).symm ▸ g.maps⟩, ModuleDiagram.Map.ext (funext hm)⟩

theorem mate_surjective (g : ∀ v, Map K.refl (X.consume v) (M.snoc v) N) :
    ∃ f : M ⟶ N.pre, ∀ v, mate f v = g v := by
  let gs : ∀ v, (M.total.snoc v).Hom N.total := fun v => (g v).total
  let t := (ModuleDiagram.mateEquiv M.total N.total).symm gs
  have e : ModuleDiagram.mateEquiv M.total N.total t = gs := Equiv.apply_symm_apply _ _
  obtain ⟨f, hf⟩ := total_lift t fun x => by
    change X.map (VertexString.ActiveMap.repeatLast x).flex ≫ X.map (.consume x _) = _
    erw [← X.law.map_comp, VertexString.ActiveMap.repeat_consume, X.law.map_id]
    rfl
  rw [← hf] at e
  refine ⟨f, fun v => Map.ext (funext fun x => ?_)⟩
  have z : (mate f v).total = (g v).total := congrFun e v
  exact eq_of_heq (TotalRepOver.Hom.mk.inj (congrArg (ModuleDiagram.Map.app · x) z)).2

end ModuleRep

end

end OAI.CategoryTheory.DG

/-!
## Coactions

The input to linear transposition.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString
open _root_.CategoryTheory hiding Arrow
open Category MonoidalCategory
open DGModule

variable {V W : Type} {j : V → W}
  {B : AlgebraDiagram V DG.DGCat} {B' : AlgebraDiagram W DG.DGCat}
  {K : AlgebraRep B} {K' : AlgebraRep B'}
  {F : ModuleDiagram B} {F' : ModuleDiagram B'} {Z Z' : DG.DGCat}
  {b : AlgebraDiagram.Map j B B'}
  {c : AlgebraRep.Map b K K'} {f : ModuleDiagram.Map b F F'} {z : Z ⟶ Z'}

/-- Raw realization of a representation as a broad module, reading as restriction on bare
entries. -/
structure ModuleCocone (K : AlgebraRep B) (F : ModuleDiagram B) (Z : DG.DGCat) where
  leg (p : V) : F.atVertex p ⟶ Z
  raw : DGModule Z ⥤ ModuleRep K F
  evalIso (p : V) :
    raw ⋙ ModuleRep.ev K F (one p) ≅ pull (leg p)

namespace ModuleCocone

def evalIsoApp (C : ModuleCocone K F Z) (p : V) (E : DGModule Z) :
    (C.raw.obj E).atVertex p ≅ restrict (C.leg p) E :=
  (C.evalIso p).app E

/-- Change from one coaction to another. -/
structure Change (c : AlgebraRep.Map b K K') (f : ModuleDiagram.Map b F F') (z : Z ⟶ Z')
    (C : ModuleCocone K F Z) (C' : ModuleCocone K' F' Z') where
  leg (p) : CommSq (C.leg p) (f.atVertex p) z (C'.leg (j p))
  app (E : DGModule Z') :
    ModuleRep.Map c f (C.raw.obj (restrict z E)) (C'.raw.obj E)
  natural {D E : DGModule Z'} (i : D ⟶ E) :
    (C.raw.map ((pull z).map i)).comp (app E) =
      (app D).comp (C'.raw.map i)
  atVertex (p : V) (E : DGModule Z') :
    (app E).atVertex p ≫ (pull (f.atVertex p)).map (C'.evalIsoApp (j p) E).hom =
      (C.evalIsoApp p (restrict z E)).hom ≫ restrictCast (leg p).w E

structure LiftsToSegalRep (C : ModuleCocone K F Z) : Prop where
  segal (E : DGModule Z) : (C.raw.obj E).Segal
  homotopical : Homotopical C.raw

variable {C : ModuleCocone K F Z}

def LiftsToSegalRep.lift (h : C.LiftsToSegalRep) : Ho (DGModule Z) ⥤ SegalRep K F :=
  (ModuleRep.segalObjects K F).lift h.homotopical.lift (fun E => h.segal E.obj)

/-- Derived equivalence property. -/
structure IsDerivedEquivalence (C : ModuleCocone K F Z) : Prop extends C.LiftsToSegalRep where
  equivalence : toLiftsToSegalRep.lift.IsEquivalence

def LiftsToSegalRep.evalIso (h : C.LiftsToSegalRep) (p : V) :
    h.lift ⋙ SegalRep.atVertex K F p ≅ (derivedRestrict (C.leg p)).functor :=
  NatIso.ofComponents
    (fun E => (localizationFunctor _).mapIso (C.evalIsoApp p E.obj))
    (by
      intro D E i
      refine Ho.naturality (h.lift ⋙ SegalRep.atVertex K F p) (derivedRestrict (C.leg p)).functor
        (fun M => ho (C.evalIsoApp p M).hom) ?_ i
      intro M N j
      change (ModuleRep.ev_homotopical K F (one p)).map (h.homotopical.map (ho j)) ≫ ho _ =
        ho _ ≫ derivedRestrict (C.leg p) (ho j)
      rw [h.homotopical.map_ho, Homotopical.map_ho, derivedRestrict_ho, ← ho_comp, ← ho_comp]
      exact congrArg ho ((C.evalIso p).hom.naturality j))

end ModuleCocone

end

end OAI.CategoryTheory.DG
