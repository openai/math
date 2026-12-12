import Mathlib.CategoryTheory.Limits.Shapes.Connected
import OAI.CategoryTheory.DG.SplitDiagram

/-!
Allowing noninvertible unit maps gives pointwise colimits of split diagrams. Connected colimits
retain the unit isomorphisms.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

namespace SplitExtension
universe v v' v'' u u' u''

structure Unnormalized (J : Type u) [Category.{v} J] [HasProjections J]
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] where
  obj (x : J) : C
  map {x y : J} {f : x ⟶ y} (hf : Active f) : obj x ⟶ obj y
  map_id (x : J) : map (Active.id x) = 𝟙 _
  map_comp {x y z : J} {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g) :
    map (hf.comp hg) = map hf ≫ map hg
  unit {x : J} (hx : IsEmpty (Slot x)) : obj x ⟶ 𝟙_ C
  unit_natural {x y : J} {f : x ⟶ y} (hf : Active f) (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y)) :
    map hf ≫ unit hy = unit hx
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    obj x ⟶ obj a ⊗ obj b
  natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) :
    map hf ≫ split cy = split cx ≫ (map hl ⊗ₘ map hr)
  flip {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    split c.flip = split c ≫ (β_ _ _).hom
  cons {x e : J} {p : x ⟶ e} {q : x ⟶ x} (c : Cuts p q) (eq : q = 𝟙 x) (he : IsEmpty (Slot e)) :
    split c ≫ unit he ▷ obj x = (λ_ _).inv
  coassoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
      (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) :
    split f ≫ split d ▷ obj c ≫ (α_ _ _ _).hom =
      split g ≫ obj a ◁ split e

attribute [reassoc] Unnormalized.map_comp Unnormalized.unit_natural Unnormalized.natural
  Unnormalized.flip Unnormalized.cons Unnormalized.coassoc
attribute [local simp] Unnormalized.map_id Unnormalized.map_comp

variable {J : Type u} [Category.{v} J] [HasProjections J]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]

namespace Unnormalized

variable (F G : Unnormalized J C)

/-- Use ordinary diagram constructions through this. -/
def activeCat : ActiveCat J ⥤ C where
  obj x := F.obj x.underlying
  map f := F.map f.active
  map_id _ := F.map_id _
  map_comp _ _ := F.map_comp _ _

@[ext]
structure Hom where
  app (x : J) : F.obj x ⟶ G.obj x
  natural {x y : J} {f : x ⟶ y} (hf : Active f) :
    F.map hf ≫ app y = app x ≫ G.map hf
  unit {e : J} (he : IsEmpty (Slot e)) :
    app e ≫ G.unit he = F.unit he
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    app x ≫ G.split c = F.split c ≫ (app a ⊗ₘ app b)

attribute [reassoc] Hom.natural Hom.unit Hom.split

instance : Category.{max u v'} (Unnormalized J C) where
  Hom := Hom
  id X := {
    app := fun _ => 𝟙 _
    natural := by simp
    unit := by simp
    split := by simp
  }
  comp f g := {
    app := fun x => f.app x ≫ g.app x
    natural := by intros; rw [f.natural_assoc, g.natural, assoc]
    unit := by intros; rw [assoc, g.unit, f.unit]
    split := by intros; rw [assoc, g.split, f.split_assoc, tensorHom_comp_tensorHom]
  }

def forget (J : Type u) [Category.{v} J] [HasProjections J]
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] :
    Unnormalized J C ⥤ ActiveCat J ⥤ C where
  obj := activeCat
  map f := {
    app := fun x => f.app x.underlying
    naturality := fun _ _ _ => f.natural _
  }

/-- A useful notation for componentwise equations. -/
def eval (x : J) : Unnormalized J C ⥤ C where
  obj H := H.obj x
  map f := f.app x
  map_id _ := rfl
  map_comp _ _ := rfl

variable {F G} {I : Type u''} [Category.{v''} I]

theorem ext {f g : F ⟶ G} (h : ∀ x, f.app x = g.app x) : f = g :=
  Hom.ext (funext h)

/-- Any cocone colimit after evaluation is already colimit. -/
def reflects {D : I ⥤ Unnormalized J C} (T : Cocone D)
    (h : ∀ x : J, IsColimit ((eval x).mapCocone T)) : IsColimit T := by
  let t (S : Cocone D) (x : J) : T.pt.obj x ⟶ S.pt.obj x :=
    (h x).desc ((eval x).mapCocone S)
  have fac (S : Cocone D) (x : J) (i : I) :
      (T.ι.app i).app x ≫ t S x = (S.ι.app i).app x :=
    (h x).fac ((eval x).mapCocone S) i
  have detect (x : J) {z : C} (f g : T.pt.obj x ⟶ z)
      (hfg : ∀ i, (T.ι.app i).app x ≫ f = (T.ι.app i).app x ≫ g) : f = g :=
    (h x).hom_ext hfg
  let desc (S : Cocone D) : T.pt ⟶ S.pt :=
    { app := t S
      natural := fun {_ _ _} hf => detect _ _ _ (fun i => by
        erw [← (T.ι.app i).natural_assoc, fac, (S.ι.app i).natural, ← fac, assoc]; rfl)
      unit := fun {_} he => detect _ _ _ (fun i => by
        erw [← assoc, fac, (S.ι.app i).unit, (T.ι.app i).unit])
      split := fun {_ _ _ _ _} c => detect _ _ _ (fun i => by
        erw [← assoc, fac, (S.ι.app i).split, (T.ι.app i).split_assoc,
          tensorHom_comp_tensorHom, fac, fac]) }
  exact {
    desc := desc
    fac := fun S i => ext (fun x => fac S x i)
    uniq := fun S f hf => ext (fun x =>
      detect _ _ _ (fun i => (congrArg (fun g => g.app x) (hf i)).trans (fac S x i).symm))
  }

instance [HasColimitsOfShape I C] :
    ReflectsColimitsOfShape I (forget J C) where
  reflectsColimit {_} := ⟨fun {T} h => ⟨reflects T (fun x =>
    isColimitOfPreserves ((evaluation (ActiveCat J) C).obj ⟨x⟩) h)⟩⟩

namespace PointwiseColimit

/- Construct colimits by pointwise descent. -/

variable [HasColimitsOfShape I C] (D : I ⥤ Unnormalized J C)

def value (x : J) : C := colimit (D ⋙ eval x)

def inclusion (i : I) (x : J) : (D.obj i).obj x ⟶ value D x :=
  colimit.ι (D ⋙ eval x) i

@[reassoc]
lemma cocone_w {i j : I} (f : i ⟶ j) (x : J) :
    (D.map f).app x ≫ inclusion D j x = inclusion D i x :=
  colimit.w (D ⋙ eval x) f

lemma hom_ext {x : J} {z : C} {f g : value D x ⟶ z}
    (h : ∀ i : I, inclusion D i x ≫ f = inclusion D i x ≫ g) :
    f = g := colimit.hom_ext h

variable {x : J}

def desc {z : C} (k : ∀ i, (D.obj i).obj x ⟶ z)
    (h : ∀ {i j} (f : i ⟶ j), (D.map f).app x ≫ k j = k i) :
    value D x ⟶ z :=
  colimit.desc (D ⋙ eval x) {
    pt := z
    ι := { app := k, naturality := fun _ _ f => (h f).trans (comp_id _).symm }
  }

lemma inclusion_desc {z : C} (k : ∀ i, (D.obj i).obj x ⟶ z) (h) (i : I) :
    inclusion D i x ≫ desc D k h = k i :=
  by unfold inclusion desc; exact colimit.ι_desc _ i

def map {y : J} {f : x ⟶ y} (hf : Active f) : value D x ⟶ value D y :=
  desc D (fun i => (D.obj i).map hf ≫ inclusion D i _) (fun p => by
    rw [← (D.map p).natural_assoc, cocone_w])

def split {a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    value D x ⟶ value D a ⊗ value D b :=
  desc D (fun i => (D.obj i).split c ≫ (inclusion D i _ ⊗ₘ inclusion D i _))
    (fun f => by rw [(D.map f).split_assoc, tensorHom_comp_tensorHom, cocone_w, cocone_w])

def unit (he : IsEmpty (Slot x)) : value D x ⟶ 𝟙_ C :=
  desc D (fun i => (D.obj i).unit he) (fun f => (D.map f).unit he)

@[reassoc]
lemma inclusion_map {y : J} {f : x ⟶ y} (hf : Active f) (i : I) :
    inclusion D i x ≫ map D hf = (D.obj i).map hf ≫ inclusion D i y := inclusion_desc ..

@[reassoc]
lemma inclusion_split {a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (i : I) :
    inclusion D i x ≫ split D c = (D.obj i).split c ≫ (inclusion D i _ ⊗ₘ inclusion D i _) :=
      inclusion_desc ..

lemma inclusion_unit (he : IsEmpty (Slot x)) (i : I) :
    inclusion D i x ≫ unit D he = (D.obj i).unit he := inclusion_desc ..

def result : Unnormalized J C where
  obj := value D
  map := map D
  map_id _ := hom_ext D fun i => by rw [inclusion_map, map_id, id_comp, comp_id]
  map_comp _ _ := hom_ext D fun i => by
    rw [inclusion_map, map_comp, assoc, inclusion_map_assoc, inclusion_map]
  unit := unit D
  unit_natural _ _ _ := hom_ext D fun i => by
    rw [inclusion_map_assoc, inclusion_unit, inclusion_unit, unit_natural]
  split := split D
  natural cx cy hf hl hr el er := hom_ext D fun i => by
    rw [inclusion_map_assoc, inclusion_split,
      (D.obj i).natural_assoc cx cy hf hl hr el er, tensorHom_comp_tensorHom,
      inclusion_split_assoc, tensorHom_comp_tensorHom, inclusion_map, inclusion_map]
  flip _ := hom_ext D fun i => by
    rw [inclusion_split, inclusion_split_assoc, flip, assoc, BraidedCategory.braiding_naturality]
  cons c eq he := hom_ext D fun i => by
    rw [inclusion_split_assoc, tensorHom_comp_whiskerRight, inclusion_unit,
      leftUnitor_inv_naturality, ← (D.obj i).cons c eq he, assoc,
      tensorHom_def]
  coassoc d e f g h₁ h₂ h₃ := hom_ext D fun i => by
    rw [inclusion_split_assoc, tensorHom_comp_whiskerRight_assoc,
      inclusion_split, ← whiskerRight_comp_tensorHom, assoc, associator_naturality,
      (D.obj i).coassoc_assoc d e f g h₁ h₂ h₃, whiskerLeft_comp_tensorHom,
      inclusion_split_assoc, tensorHom_comp_whiskerLeft, inclusion_split]

def leg (i : I) : D.obj i ⟶ result D where
  app := inclusion D i
  natural hf := (inclusion_map D hf i).symm
  unit he := inclusion_unit D he i
  split c := inclusion_split D c i

def cocone : Cocone D where
  pt := result D
  ι := {
    app := leg D
    naturality := fun _ _ f =>
      (ext (fun x => cocone_w D f x)).trans (comp_id _).symm
  }

def isColimitAt (x : J) : IsColimit ((eval x).mapCocone (cocone D)) :=
  colimit.isColimit (D ⋙ eval x)

def isColimit : IsColimit (cocone D) := reflects _ (isColimitAt D)

instance : HasColimitsOfShape I (Unnormalized J C) :=
  ⟨fun {D} => ⟨⟨cocone D, isColimit D⟩⟩⟩

instance (x : J) : PreservesColimitsOfShape I (eval (C := C) x) :=
  ⟨fun {D} => preservesColimit_of_preserves_colimit_cocone (isColimit D) (isColimitAt D x)⟩

instance : PreservesColimitsOfShape I (forget J C) :=
  ⟨fun {D} => preservesColimit_of_preserves_colimit_cocone (isColimit D)
    (evaluationJointlyReflectsColimits _ (fun x => isColimitAt D x.underlying))⟩

end PointwiseColimit

def recover (F : Unnormalized J C) (h : ∀ {x : J} (e : IsEmpty (Slot x)), IsIso (F.unit e)) :
    SplitDiagram J C where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp
  unit e := letI := h e; asIso (F.unit e)
  unit_natural := F.unit_natural
  split := F.split
  natural := F.natural
  flip := F.flip
  cons := F.cons
  coassoc := F.coassoc

def embedObj (X : SplitDiagram J C) : Unnormalized J C where
  obj := X.obj
  map := X.map
  map_id := X.map_id
  map_comp := X.map_comp
  unit e := (X.unit e).hom
  unit_natural := X.unit_natural
  split := X.split
  natural := X.natural
  flip := X.flip
  cons := X.cons
  coassoc := X.coassoc

variable (J C)

/-- Full subcategory inclusion. -/
def embed : SplitDiagram J C ⥤ Unnormalized J C where
  obj := embedObj
  map f := {
    app := f.app
    natural := f.natural
    unit := f.unit
    split := f.split
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def fullyFaithful : (embed J C).FullyFaithful where
  preimage f := {
    app := f.app
    natural := f.natural
    unit := f.unit
    split := f.split
  }
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (embed J C).Full := (fullyFaithful J C).full

instance : (embed J C).Faithful := (fullyFaithful J C).faithful

variable {J C} [HasColimitsOfShape I C] [IsConnected I]
variable (D : I ⥤ SplitDiagram J C)
namespace PointwiseColimit

lemma blank {x : J} (e : IsEmpty (Slot x)) :
    IsIso ((result (D ⋙ embed J C)).unit e) := by
  let E := D ⋙ embed J C
  let u (i : I) : (D.obj i).obj x ≅ 𝟙_ C := (D.obj i).unit e
  let s (i : I) := (u i).inv ≫ inclusion E i x
  have hw (i : I) : (u i).hom ≫ s i = inclusion E i x :=
    (u i).hom_inv_id_assoc _
  have ck : ∀ i j, s i = s j := by
    apply constant_of_preserves_morphisms
    intro i j f
    apply (cancel_epi (u i).hom).1
    have p : (D.map f).app x ≫ (u j).hom = (u i).hom := (D.map f).unit e
    rw [hw, ← p, assoc, hw]
    exact (cocone_w E f x).symm
  have leg (i : I) : inclusion E i x ≫ unit E e = (u i).hom := inclusion_unit E e i
  let i := Classical.arbitrary I
  change IsIso (unit E e)
  refine ⟨s i, hom_ext E ?_, ?_⟩
  · intro j
    erw [← assoc, leg, ck i j, hw, comp_id]
  · unfold s
    erw [assoc, leg, (u i).inv_hom_id]

def normalizedCocone : Cocone D where
  pt := (result (D ⋙ embed J C)).recover (blank D)
  ι := {
    app := fun i => (fullyFaithful J C).preimage (leg (D ⋙ embed J C) i)
    naturality := fun _ _ f => (embed J C).map_injective
      ((cocone (D ⋙ embed J C)).ι.naturality f)
  }

def normalizedColimit : IsColimit (normalizedCocone D) :=
  isColimitOfReflects (embed J C) (isColimit (D ⋙ embed J C))

instance : HasColimitsOfShape I (SplitDiagram J C) :=
  ⟨fun {D} => ⟨⟨normalizedCocone D, normalizedColimit D⟩⟩⟩

instance : PreservesColimitsOfShape I (embed J C) :=
  ⟨fun {D} => preservesColimit_of_preserves_colimit_cocone
    (normalizedColimit D) (isColimit (D ⋙ embed J C))⟩

end PointwiseColimit

end Unnormalized

instance {I : Type u''} [Category.{v''} I] [HasColimitsOfShape I C] :
    ReflectsColimitsOfShape I (SplitDiagram.forget J C) :=
  inferInstanceAs (ReflectsColimitsOfShape I (Unnormalized.embed J C ⋙ Unnormalized.forget J C))

instance {I : Type u''} [Category.{v''} I] [HasColimitsOfShape I C] [IsConnected I] :
    PreservesColimitsOfShape I (SplitDiagram.forget J C) :=
  inferInstanceAs (PreservesColimitsOfShape I (Unnormalized.embed J C ⋙ Unnormalized.forget J C))

end SplitExtension

end

end OAI.CategoryTheory.DG

/-!
## Postcomposition by braided functors

`SplitDiagram.post J F`. We also expose raw postcomposition by oplax braided functors, used
to lift left adjoints of postcomposition.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe v w u s

universe v' u'

variable {J : Type u'} [Category.{v'} J] [HasProjections J]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type s} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]

open OplaxMonoidal

namespace SplitExtension.Unnormalized

variable (F : C ⥤ D)

def PreservesBraiding [F.OplaxMonoidal] : Prop :=
  ∀ x y : C, F.map (β_ x y).hom ≫ δ F y x =
    δ F x y ≫ (β_ (F.obj x) (F.obj y)).hom

theorem preservesBraiding [F.Braided] : PreservesBraiding F := fun x y => by
  rw [F.map_braiding, assoc, assoc, Monoidal.μ_δ, comp_id]

variable [F.OplaxMonoidal] (wF : PreservesBraiding F)

def postObj (X : Unnormalized J C) : Unnormalized J D where
  obj x := F.obj (X.obj x)
  map hf := F.map (X.map hf)
  map_id x := by rw [X.map_id, F.map_id]
  map_comp _ _ := by rw [X.map_comp, F.map_comp]
  unit e := F.map (X.unit e) ≫ η F
  unit_natural _ _ _ := by rw [← F.map_comp_assoc, X.unit_natural]
  split c := F.map (X.split c) ≫ δ F _ _

  natural c d hf hl hr el er := by
    rw [← F.map_comp_assoc, X.natural c d hf hl hr el er,
      assoc, δ_natural, ← F.map_comp_assoc]
  flip _ := by rw [X.flip, F.map_comp_assoc, wF _ _, assoc]
  cons c eq he := by
    rw [left_unitality F, ← X.cons c eq he,
      comp_whiskerRight, assoc, δ_natural_left_assoc, ← F.map_comp_assoc]
  coassoc d e f g p q r := by
    rw [comp_whiskerRight, assoc, assoc,
      δ_natural_left_assoc, associativity, MonoidalCategory.whiskerLeft_comp,
      assoc, δ_natural_right_assoc]
    simp only [← F.map_comp_assoc]
    rw [X.coassoc d e f g p q r]

variable (J) in
def post : Unnormalized J C ⥤ Unnormalized J D where
  obj := postObj F wF
  map g := {
    app := fun x => F.map (g.app x)
    natural := fun hf => by
      erw [← F.map_comp, ← F.map_comp, g.natural hf]
    unit := fun e => by erw [← F.map_comp_assoc, g.unit e]; rfl
    split := fun c => by
      erw [← F.map_comp_assoc, g.split c, assoc, δ_natural, ← F.map_comp_assoc]
  }
  map_id _ := ext (fun _ => F.map_id _)
  map_comp _ _ := ext (fun _ => F.map_comp _ _)

end SplitExtension.Unnormalized

namespace SplitDiagram

open SplitExtension

variable (F : C ⥤ D) [F.Braided]

def postObj (X : SplitDiagram J C) : SplitDiagram J D :=
  (Unnormalized.postObj F (Unnormalized.preservesBraiding F) (Unnormalized.embedObj X)).recover
    (fun e => by
    change IsIso (F.map (X.unit e).hom ≫ η F)
    infer_instance)

variable (J) in
def post : SplitDiagram J C ⥤ SplitDiagram J D where
  obj := postObj F
  map g := (Unnormalized.fullyFaithful J D).preimage
    ((Unnormalized.post J F (Unnormalized.preservesBraiding F)).map ((Unnormalized.embed J C).map g))
  map_id _ := Hom.ext (funext (fun _ => F.map_id _))
  map_comp _ _ := Hom.ext (funext (fun _ => F.map_comp _ _))

variable (X : SplitDiagram J C)

theorem post_obj_map {x y : J} {f : x ⟶ y} (hf : Active f) :
    ((post J F).obj X).map hf = F.map (X.map hf) := rfl

theorem post_obj_unit {x : J} (e : IsEmpty (Slot x)) :
    (((post J F).obj X).unit e).hom = F.map (X.unit e).hom ≫ η F := rfl

theorem post_obj_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    ((post J F).obj X).split c = F.map (X.split c) ≫ δ F _ _ := rfl

theorem post_map_app {X Y : SplitDiagram J C} (f : X ⟶ Y) (x : J) :
    ((post J F).map f).app x = F.map (f.app x) := rfl

end SplitDiagram

variable {F : C ⥤ D} [F.Braided] [Relative C] [Relative D]

variable (J) in
theorem Homotopical.splitDiagramPost (d : Homotopical F) : Homotopical (SplitDiagram.post J F) := by
  intro X Y f hf x
  exact d (hf x)

theorem SplitDiagram.Segal.post {X : SplitDiagram J C} (h : X.Segal) (d : Homotopical F) :
    ((SplitDiagram.post J F).obj X).Segal := by
  intro _ _ _ _ _ c
  rw [SplitDiagram.post_obj_split]
  exact (d (h c)).comp (WeakEq.iso _)

end

end OAI.CategoryTheory.DG
