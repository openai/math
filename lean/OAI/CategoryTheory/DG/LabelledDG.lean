import OAI.CategoryTheory.DG.DiagramRecursion
import OAI.CategoryTheory.DG.MarkedTensor
import OAI.CategoryTheory.DG.SplitDiagram

/-!
Labels select objects in a marked DG category. A morphism specifies the isomorphisms relating the
labels to their images.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

open _root_.CategoryTheory Category MonoidalCategory
open ArrowUnit

structure LabelledDG where
  base : MarkedDG
  Label : Type
  mark : Label → base.Obj

namespace LabelledDG

variable {X Y Z X' Y' Z' : LabelledDG}

@[ext]
structure Hom (X Y : LabelledDG) where
  base : X.base ⟶ Y.base
  label : X.Label ⟶ Y.Label
  arrowUnit : X.Label → ArrowUnit Y.base.dg
  representsIso (z : X.Label) :
    RepresentsIso (base.obj (X.mark z)) (Y.mark (label z)) (arrowUnit z)

def Hom.id (X : LabelledDG) : Hom X X :=
  ⟨𝟙 _, 𝟙 _, 1, fun _ => representsIso_one.mpr rfl⟩

def Hom.comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  ⟨f.base ≫ g.base, f.label ≫ g.label,
    fun z => g.base.arrowUnit (f.arrowUnit z) * g.arrowUnit (f.label z),
    fun z => (g.base.representsIso (f.representsIso z)).mul (g.representsIso _)⟩

instance : Category LabelledDG where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (id_comp _) rfl <| funext fun z => by
    change f.base.arrowUnit 1 * f.arrowUnit z = _
    rw [map_one, one_mul]
  comp_id f := Hom.ext (comp_id _) rfl <| funext fun z => by
    change MarkedDG.Hom.arrowUnit (𝟙 _) (f.arrowUnit z) * 1 = _
    rw [mul_one, MarkedDG.id_arrowUnit]
  assoc f g h := Hom.ext (assoc ..) rfl <| funext fun z => by
    simp only [Hom.comp, map_mul, MarkedDG.comp_arrowUnit, mul_assoc]
    rfl

lemma hom_ext {f g : X ⟶ Y}
    (base : f.base = g.base) (label : f.label = g.label)
    (tone : ∀ z, f.arrowUnit z = g.arrowUnit z) : f = g :=
  Hom.ext base label (funext tone)

lemma comp_arrowUnit (f : X ⟶ Y) (g : Y ⟶ Z) (z) :
    (f ≫ g).arrowUnit z = g.base.arrowUnit (f.arrowUnit z) * g.arrowUnit (f.label z) := rfl

def π : LabelledDG ⥤ MarkedDG × Type where
  obj X := (X.base, X.Label)
  map f := ⟨f.base, f.label⟩
  map_id _ := rfl
  map_comp _ _ := rfl

open RepLift

lemma cart (f : X ⟶ Y) (ff : MarkedDG.QuasiFullyFaithful f.base) : Cartesian π f := by
  rintro Z h ⟨b, l⟩ heq
  change Z.base ⟶ X.base at b
  change Z.Label ⟶ X.Label at l
  have eb : b ≫ f.base = h.base := congrArg (fun a => a.1) heq
  have el : l ≫ f.label = h.label := congrArg (fun a => a.2) heq
  have atz (z : Z.Label) :
      ∃ p, RepresentsIso (b.obj (Z.mark z)) (X.mark (l z)) p ∧
        f.base.arrowUnit p * f.arrowUnit (l z) = h.arrowUnit z := by
    have s := h.representsIso z
    rw [← eb, ← el] at s
    obtain ⟨p, hp, e⟩ := ff.arrowUnit_surj (i := b.obj (Z.mark z)) (j := X.mark (l z))
      (s.mul (f.representsIso (l z)).inv)
    exact ⟨p, hp, by rw [e, inv_mul_cancel_right]⟩
  choose p hp pe using atz
  refine ⟨⟨b, l, p, hp⟩, ⟨rfl, hom_ext eb el pe⟩, ?_⟩
  rintro g ⟨e, eq⟩
  have eb' : g.base = b := congrArg (fun a => a.1) e
  have el' : g.label = l := congrArg (fun a => a.2) e
  refine hom_ext eb' el' fun z => ?_
  subst b l
  apply ff.arrowUnit_inj (g.representsIso z) (hp z)
  apply mul_right_cancel (b := f.arrowUnit (g.label z))
  exact (congrArg (fun a => a.arrowUnit z) eq).trans (pe z).symm

lemma co (f : X ⟶ Y) (bij : Function.Bijective f.label) : Cocartesian π f := by
  rintro Z h ⟨b, l⟩ heq
  change Y.base ⟶ Z.base at b
  change Y.Label ⟶ Z.Label at l
  have eb : f.base ≫ b = h.base := congrArg (fun a => a.1) heq
  have el : f.label ≫ l = h.label := congrArg (fun a => a.2) heq
  let e := Equiv.ofBijective _ bij
  let p (z) := (b.arrowUnit (f.arrowUnit (e.symm z)))⁻¹ * h.arrowUnit (e.symm z)
  have pe (x) : p (f.label x) = (b.arrowUnit (f.arrowUnit x))⁻¹ * h.arrowUnit x := by
    change p (e x) = _
    simp only [p, e.symm_apply_apply]
  have s (z) : RepresentsIso (b.obj (Y.mark z)) (Z.mark (l z)) (p z) := by
    obtain ⟨x, rfl⟩ := bij.surjective z
    have hs := h.representsIso x
    rw [← eb, ← el] at hs
    rw [pe]
    exact (b.representsIso (f.representsIso x)).inv.mul hs
  have eq (x) : b.arrowUnit (f.arrowUnit x) * p (f.label x) = h.arrowUnit x := by
    rw [pe, mul_inv_cancel_left]
  refine ⟨⟨b, l, p, s⟩, ⟨rfl, hom_ext eb el eq⟩, ?_⟩
  rintro g ⟨eg, eqg⟩
  have eb' : g.base = b := congrArg (fun a => a.1) eg
  have el' : g.label = l := congrArg (fun a => a.2) eg
  refine hom_ext eb' el' fun z => ?_
  subst b l
  obtain ⟨x, rfl⟩ := bij.surjective z
  exact mul_left_cancel ((congrArg (fun a => a.arrowUnit x) eqg).trans (eq x).symm)

private lemma obj_cancel {A B : MarkedDG} (b : A ≅ B) (x) :
    b.inv.obj (b.hom.obj x) = x :=
  congrArg (fun f => f.obj x) b.hom_inv_id

def strictLabelsIso (b : X.base ≅ Y.base) (l : X.Label ≅ Y.Label)
    (h : ∀ z, b.hom.obj (X.mark z) = Y.mark (l.hom z)) : X ≅ Y where
  hom := ⟨b.hom, l.hom, 1, fun z => representsIso_one.mpr (h z)⟩
  inv := ⟨b.inv, l.inv, 1, fun z => representsIso_one.mpr (by
    rw [← Iso.inv_hom_id_apply l z, ← h, obj_cancel, Iso.inv_hom_id_apply])⟩
  hom_inv_id := hom_ext b.hom_inv_id l.hom_inv_id fun _ => by
    change b.inv.arrowUnit 1 * 1 = 1; rw [map_one, mul_one]
  inv_hom_id := hom_ext b.inv_hom_id l.inv_hom_id fun _ => by
    change b.hom.arrowUnit 1 * 1 = 1; rw [map_one, mul_one]

def iso (b : X.base ≅ Y.base) (l : X.Label ≅ Y.Label)
    (p : X.Label → ArrowUnit Y.base.dg)
    (h : ∀ z, RepresentsIso (b.hom.obj (X.mark z)) (Y.mark (l.hom z)) (p z)) :
    X ≅ Y where
  hom := ⟨b.hom, l.hom, p, h⟩
  inv := ⟨b.inv, l.inv,
    fun z => (b.inv.arrowUnit (p (l.inv z)))⁻¹, fun z => by
      have s := b.inv.representsIso (h (l.inv z))
      rw [Iso.inv_hom_id_apply, obj_cancel] at s
      exact s.inv⟩

  hom_inv_id := hom_ext b.hom_inv_id l.hom_inv_id fun z => by
    change b.inv.arrowUnit (p z) * (b.inv.arrowUnit (p (l.inv (l.hom z))))⁻¹ = 1
    rw [Iso.hom_inv_id_apply, mul_inv_cancel]
  inv_hom_id := hom_ext b.inv_hom_id l.inv_hom_id fun z => by
    change b.hom.arrowUnit ((b.inv.arrowUnit (p (l.inv z)))⁻¹) * p (l.inv z) = 1
    rw [_root_.map_inv, ← MarkedDG.comp_arrowUnit, b.inv_hom_id, MarkedDG.id_arrowUnit,
        inv_mul_cancel]

def box (X Y : LabelledDG) : LabelledDG :=
  ⟨X.base ⊗ Y.base, X.Label ⊗ Y.Label,
    fun z => (X.mark z.1, Y.mark z.2)⟩

def boxMap (f : X ⟶ Y) (g : X' ⟶ Y') : box X X' ⟶ box Y Y' :=
  ⟨f.base ⊗ₘ g.base, f.label ⊗ₘ g.label,
    fun z => tensorCode (f.base.obj (X.mark z.1)) (g.base.obj (X'.mark z.2))
      (f.arrowUnit z.1) (g.arrowUnit z.2),
    fun z => (f.representsIso z.1).tensorCode (g.representsIso z.2)⟩

instance : MonoidalCategoryStruct LabelledDG where
  tensorObj := box
  tensorHom := boxMap
  whiskerLeft X _ _ f := boxMap (𝟙 X) f
  whiskerRight f Y := boxMap f (𝟙 Y)
  tensorUnit := ⟨𝟙_ MarkedDG, 𝟙_ Type, id⟩
  associator _ _ _ := strictLabelsIso (α_ _ _ _) (α_ _ _ _) fun _ => rfl
  leftUnitor _ := strictLabelsIso (λ_ _) (λ_ _) fun _ => rfl
  rightUnitor _ := strictLabelsIso (ρ_ _) (ρ_ _) fun _ => rfl

lemma tensor_arrowUnit (f : X ⟶ Y) (g : X' ⟶ Y') (z) :
    (f ⊗ₘ g).arrowUnit z =
      tensorCode (f.base.obj (X.mark z.1)) (g.base.obj (X'.mark z.2))
        (f.arrowUnit z.1) (g.arrowUnit z.2) := rfl

def StrictLabels (f : X ⟶ Y) : Prop := ∀ z, f.arrowUnit z = 1

namespace StrictLabels

lemma comp {f : X ⟶ Y} {g : Y ⟶ Z} (a : StrictLabels f) (b : StrictLabels g) :
    StrictLabels (f ≫ g) := by
  intro z
  rw [comp_arrowUnit, a, b, map_one, mul_one]

lemma tensor {f : X ⟶ Y} {g : X' ⟶ Y'} (a : StrictLabels f) (b : StrictLabels g) :
    StrictLabels (f ⊗ₘ g) := by
  intro z
  rw [tensor_arrowUnit, a, b, tensorCode_one]

lemma id (X) : StrictLabels (𝟙 X) := fun _ => rfl

lemma whisker {f : X ⟶ Y} (a : StrictLabels f) (Z) : StrictLabels (Z ◁ f) := (id _).tensor a

lemma right {f : X ⟶ Y} (a : StrictLabels f) (Z) : StrictLabels (f ▷ Z) := a.tensor (id _)

lemma alpha (X Y Z) : StrictLabels (α_ X Y Z).hom := fun _ => rfl

lemma alpha' (X Y Z) : StrictLabels (α_ X Y Z).inv := fun _ => rfl

lemma arrowUnit_eq {f g : X ⟶ Y} (a : StrictLabels f) (b : StrictLabels g) (z) :
    f.arrowUnit z = g.arrowUnit z := (a z).trans (b z).symm

lemma square {w : LabelledDG} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ w} {d : w ⟶ Z}
    (hb : StrictLabels b) (hc : StrictLabels c)
    (h : ∀ z, b.base.arrowUnit (a.arrowUnit z) = d.arrowUnit (c.label z)) (z) :
    (a ≫ b).arrowUnit z = (c ≫ d).arrowUnit z := by
  rw [comp_arrowUnit, comp_arrowUnit, hb, hc, map_one, one_mul, mul_one, h]

end StrictLabels

lemma tensor_ids (X Y : LabelledDG) : (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 _ :=
  hom_ext (id_tensorHom_id X.base Y.base) rfl
    (((StrictLabels.id X).tensor (StrictLabels.id Y)).arrowUnit_eq (StrictLabels.id _))

lemma tensor_comp (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    (f ⊗ₘ f') ≫ (g ⊗ₘ g') = (f ≫ g) ⊗ₘ (f' ≫ g') := by
  refine hom_ext (tensorHom_comp_tensorHom f.base f'.base g.base g'.base) rfl fun z => ?_
  exact ((congrArg₂ (fun a b : ArrowUnit (Z.base ⊗ Z'.base).dg => a * b)
    (MarkedDG.tensor_arrowUnit g.base g'.base (f.representsIso z.1) (f'.representsIso z.2)) rfl).trans
      (tensorCode_mul (g.base.representsIso (f.representsIso z.1)) (g.representsIso _)
        (g'.base.representsIso (f'.representsIso z.2)) (g'.representsIso _)).symm)

private lemma pent (w x y z : LabelledDG) :
    ((α_ w x y).hom ▷ z) ≫ (α_ w (x ⊗ y) z).hom ≫ (w ◁ (α_ x y z).hom) =
      (α_ (w ⊗ x) y z).hom ≫ (α_ w x (y ⊗ z)).hom :=
  hom_ext (pentagon w.base x.base y.base z.base) rfl <|
    StrictLabels.arrowUnit_eq (((StrictLabels.alpha _ _ _).right _).comp
      ((StrictLabels.alpha _ _ _).comp ((StrictLabels.alpha _ _ _).whisker _)))
      ((StrictLabels.alpha _ _ _).comp (StrictLabels.alpha _ _ _))

instance : MonoidalCategory LabelledDG where
  tensorHom_def f g := by
    exact (tensor_comp f (𝟙 _) (𝟙 _) g).trans
      (by rw [comp_id, id_comp]) |>.symm
  id_tensorHom_id := tensor_ids
  tensorHom_comp_tensorHom := tensor_comp
  whiskerLeft_id := tensor_ids
  id_whiskerRight := tensor_ids
  associator_naturality f g h :=
    hom_ext (associator_naturality f.base g.base h.base) rfl <|
      StrictLabels.square (StrictLabels.alpha _ _ _) (StrictLabels.alpha _ _ _) fun z =>
        MarkedDG.assoc_tensorUnitCode (f.representsIso z.1.1) (g.representsIso z.1.2) (h.representsIso z.2)
  leftUnitor_naturality f :=
    hom_ext (leftUnitor_naturality f.base) rfl <|
      StrictLabels.square (fun _ => rfl) (fun _ => rfl) fun z =>
        MarkedDG.left_tensorUnitCode (f.representsIso z.2)
  rightUnitor_naturality f :=
    hom_ext (rightUnitor_naturality f.base) rfl <|
      StrictLabels.square (fun _ => rfl) (fun _ => rfl) fun z =>
        MarkedDG.right_tensorUnitCode (f.representsIso z.1)

  pentagon := pent
  triangle X Y :=
    hom_ext (triangle X.base Y.base) rfl <|
      StrictLabels.arrowUnit_eq ((StrictLabels.alpha _ _ _).comp (StrictLabels.whisker (fun _ => rfl) _))
        (StrictLabels.right (fun _ => rfl) _)

def swap (X Y : LabelledDG) : X ⊗ Y ≅ Y ⊗ X :=
  strictLabelsIso (β_ _ _) (β_ _ _) fun _ => rfl

lemma StrictLabels.swap (X Y) : StrictLabels (swap X Y).hom := fun _ => rfl

open BraidedCategory in
lemma swap_nat (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g) ≫ (swap _ _).hom = (swap _ _).hom ≫ (g ⊗ₘ f) :=
  hom_ext (braiding_naturality f.base g.base) rfl <|
    StrictLabels.square (StrictLabels.swap _ _) (StrictLabels.swap _ _) fun z =>
      MarkedDG.swap_tensorUnitCode (f.representsIso z.1) (g.representsIso z.2)

open BraidedCategory in
instance : SymmetricCategory LabelledDG where
  braiding := swap
  braiding_naturality_left f Z := swap_nat f (𝟙 Z)
  braiding_naturality_right X _ _ f := swap_nat (𝟙 X) f
  hexagon_forward X Y Z :=
    hom_ext (hexagon_forward X.base Y.base Z.base) rfl <|
      StrictLabels.arrowUnit_eq ((StrictLabels.alpha _ _ _).comp ((StrictLabels.swap _ _).comp (StrictLabels.alpha _ _ _)))
        (((StrictLabels.swap _ _).right _).comp ((StrictLabels.alpha _ _ _).comp ((StrictLabels.swap _ _).whisker _)))
  hexagon_reverse X Y Z :=
    hom_ext (hexagon_reverse X.base Y.base Z.base) rfl <|
      StrictLabels.arrowUnit_eq ((StrictLabels.alpha' _ _ _).comp ((StrictLabels.swap _ _).comp (StrictLabels.alpha' _ _ _)))
        (((StrictLabels.swap _ _).whisker _).comp ((StrictLabels.alpha' _ _ _).comp ((StrictLabels.swap _ _).right _)))

  symmetry X Y :=
    hom_ext (SymmetricCategory.symmetry X.base Y.base) rfl <|
      StrictLabels.arrowUnit_eq ((StrictLabels.swap _ _).comp (StrictLabels.swap _ _)) (StrictLabels.id _)

instance : π.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := by intros; simp only [Iso.refl_hom, id_comp, comp_id]; rfl
    μIso_hom_natural_right := by intros; simp only [Iso.refl_hom, id_comp, comp_id]; rfl
    associativity := by
      intros
      simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, id_comp, comp_id]
      rfl
    left_unitality := by intros; simp only [Iso.refl_hom, id_whiskerRight, id_comp]; rfl
    right_unitality := by intros; simp only [Iso.refl_hom, whiskerLeft_id, id_comp]; rfl
  }

instance : π.Braided where
  braided X Y := (id_comp (π.map (β_ X Y).hom)).trans (comp_id _).symm

end LabelledDG

end

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

open _root_.CategoryTheory Category MonoidalCategory ArrowUnit

universe v u

variable {J : Type u} [Category.{v} J] [HasProjections J]

abbrev ArrowUnit.tensorMarked {X Y : MarkedDG} (i : X.Obj) (j : Y.Obj) (p : ArrowUnit X.dg)
    (q : ArrowUnit Y.dg) :
    ArrowUnit (X ⊗ Y).dg :=
  tensorCode i j p q

@[simp] lemma ArrowUnit.tensorMarked_one {X Y : MarkedDG} (i : X.Obj) (j : Y.Obj) :
    tensorMarked i j 1 1 = 1 :=
  tensorCode_one i j

set_option genSizeOf false
set_option genInjectivity false

structure DiagramLabelling (X : SplitDiagram J MarkedDG) (L : SplitDiagram J Type) where
  mark (x : J) (z : L.obj x) : (X.obj x).Obj
  map {x y : J} {f : x ⟶ y} (hf : Active f) (z : L.obj x) : ArrowUnit (X.obj y).dg
  unit {x : J} (hx : IsEmpty (Slot x)) (z : L.obj x) : ArrowUnit (𝟙_ MarkedDG).dg
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (z : L.obj x) :
    ArrowUnit (X.obj a ⊗ X.obj b).dg
  representsIso_map {x y : J} {f : x ⟶ y} (hf : Active f) (z : L.obj x) :
    RepresentsIso ((X.map hf).obj (mark x z)) (mark y (L.map hf z)) (map hf z)
  representsIso_unit {x : J} (hx : IsEmpty (Slot x)) (z : L.obj x) :
    RepresentsIso ((X.unit hx).hom.obj (mark x z)) () (unit hx z)
  representsIso_split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (z : L.obj x) :
    RepresentsIso ((X.split c).obj (mark x z))
      (mark a (L.split c z).1, mark b (L.split c z).2) (split c z)
  map_id (x : J) (z : L.obj x) : map (Active.id x) z = 1
  map_comp {x y w : J} {f : x ⟶ y} {g : y ⟶ w} (hf : Active f) (hg : Active g) (z : L.obj x) :
    map (hf.comp hg) z = (X.map hg).arrowUnit (map hf z) * map hg (L.map hf z)
  unit_natural {x y : J} {f : x ⟶ y} (hf : Active f)
      (hx : IsEmpty (Slot x)) (hy : IsEmpty (Slot y)) (z : L.obj x) :
    (X.unit hy).hom.arrowUnit (map hf z) * unit hy (L.map hf z) = unit hx z
  natural {x y a b a' b' : J} {f : x ⟶ y} {l : a ⟶ a'} {r : b ⟶ b'}
      {p : x ⟶ a} {q : x ⟶ b} {p' : y ⟶ a'} {q' : y ⟶ b'}
      (cx : Cuts p q) (cy : Cuts p' q')
      (hf : Active f) (hl : Active l) (hr : Active r)
      (el : f ≫ p' = p ≫ l) (er : f ≫ q' = q ≫ r) (z : L.obj x) :
    (X.split cy).arrowUnit (map hf z) * split cy (L.map hf z) =
      (X.map hl ⊗ₘ X.map hr).arrowUnit (split cx z) *
        tensorMarked ((X.map hl).obj (mark a (L.split cx z).1))
          ((X.map hr).obj (mark b (L.split cx z).2))
          (map hl (L.split cx z).1) (map hr (L.split cx z).2)
  flip {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (z : L.obj x) :
    split c.flip z = (β_ (X.obj a) (X.obj b)).hom.arrowUnit (split c z)
  unit_left {x e : J} {p : x ⟶ e} {q : x ⟶ x}
      (c : Cuts p q) (eq : q = 𝟙 x) (he : IsEmpty (Slot e)) (z : L.obj x) :
    ((X.unit he).hom ▷ X.obj x).arrowUnit (split c z) *
      tensorMarked () (mark x (L.split c z).2) (unit he (L.split c z).1)
        (1 : ArrowUnit (X.obj x).dg) = 1
  coassoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
      {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
      {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
      (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
      (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) (z : L.obj x) :
    (α_ (X.obj a) (X.obj b) (X.obj c)).hom.arrowUnit (
        (X.split d ▷ X.obj c).arrowUnit (split f z) *
          tensorMarked ((X.split d).obj (mark ab (L.split f z).1))
            (mark c (L.split f z).2) (split d (L.split f z).1) (1 : ArrowUnit (X.obj c).dg)) =
      (X.obj a ◁ X.split e).arrowUnit (split g z) *
        tensorMarked (mark a (L.split g z).1)
          ((X.split e).obj (mark bc (L.split g z).2))
          (1 : ArrowUnit (X.obj a).dg) (split e (L.split g z).2)

namespace DiagramLabelling

variable {X Y Z : SplitDiagram J MarkedDG} {L M N : SplitDiagram J Type}

structure Hom (s : DiagramLabelling X L) (t : DiagramLabelling Y M) (f : X ⟶ Y) (g : L ⟶ M) where
  arrowUnit (x : J) (z : L.obj x) : ArrowUnit (Y.obj x).dg
  representsIso (x : J) (z : L.obj x) : RepresentsIso ((f.app x).obj (s.mark x z))
    (t.mark x (g.app x z)) (arrowUnit x z)
  natural {x y : J} {a : x ⟶ y} (ha : Active a) (z : L.obj x) :
    (f.app y).arrowUnit (s.map ha z) * arrowUnit y (L.map ha z) =
      (Y.map ha).arrowUnit (arrowUnit x z) * t.map ha (g.app x z)
  unit {x : J} (hx : IsEmpty (Slot x)) (z : L.obj x) :
    (Y.unit hx).hom.arrowUnit (arrowUnit x z) * t.unit hx (g.app x z) = s.unit hx z
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (z : L.obj x) :
    (Y.split c).arrowUnit (arrowUnit x z) * t.split c (g.app x z) =
      (f.app a ⊗ₘ f.app b).arrowUnit (s.split c z) *
        tensorMarked ((f.app a).obj (s.mark a (L.split c z).1))
          ((f.app b).obj (s.mark b (L.split c z).2))
          (arrowUnit a (L.split c z).1) (arrowUnit b (L.split c z).2)

variable {s : DiagramLabelling X L} {t : DiagramLabelling Y M} {u : DiagramLabelling Z N}
  {f : X ⟶ Y} {g : L ⟶ M} {f' : Y ⟶ Z} {g' : M ⟶ N}

lemma Hom.ext {a b : s.Hom t f g} (tone : ∀ x z, a.arrowUnit x z = b.arrowUnit x z) : a = b := by
  cases a; cases b; congr
  funext; apply tone

def Hom.cast (a : s.Hom t f g) {i : X ⟶ Y} {j : L ⟶ M} (e : f = i) (d : g = j) :
    s.Hom t i j where
  arrowUnit := a.arrowUnit
  representsIso := by subst i j; exact a.representsIso
  natural := by subst i j; exact a.natural
  unit := by subst i j; exact a.unit
  split := by subst i j; exact a.split

/-! ## Totalization -/

private lemma arrowUnit_post {A B C : LabelledDG} (g : A ⟶ B) {h : B ⟶ C}
    (hh : LabelledDG.StrictLabels h) (z) : (g ≫ h).arrowUnit z = h.base.arrowUnit
      (g.arrowUnit z) := by
  rw [LabelledDG.comp_arrowUnit, hh, mul_one]

private lemma arrowUnit_post' {A B C D : LabelledDG} (f : A ⟶ B) (g : B ⟶ C) {h : C ⟶ D}
    (hh : LabelledDG.StrictLabels h) (z) :
    (f ≫ g ≫ h).arrowUnit z = h.base.arrowUnit ((f ≫ g).arrowUnit z) := by
  rw [← assoc, arrowUnit_post _ hh]

def total (s : DiagramLabelling X L) : SplitDiagram J LabelledDG where
  obj x := ⟨X.obj x, L.obj x, s.mark x⟩
  map hf := ⟨X.map hf, L.map hf, s.map hf, s.representsIso_map hf⟩
  unit he := LabelledDG.iso (X.unit he) (L.unit he) (s.unit he) (s.representsIso_unit he)
  split c := ⟨X.split c, L.split c, s.split c, s.representsIso_split c⟩
  map_id x := LabelledDG.hom_ext (X.map_id x) (L.map_id x) (s.map_id x)
  map_comp hf hg := LabelledDG.hom_ext (X.map_comp hf hg) (L.map_comp hf hg) (s.map_comp hf hg)
  unit_natural hf hx hy := LabelledDG.hom_ext (X.unit_natural hf hx hy) (L.unit_natural hf hx hy)
    (s.unit_natural hf hx hy)
  natural cx cy hf hl hr el er := LabelledDG.hom_ext (X.natural cx cy hf hl hr el er)
    (L.natural cx cy hf hl hr el er) (s.natural cx cy hf hl hr el er)
  flip c := LabelledDG.hom_ext (X.flip c) (L.flip c) fun z => by
    rw [arrowUnit_post _ (by intro; rfl)]
    exact s.flip c z
  cons c eq he := LabelledDG.hom_ext (X.cons c eq he) (L.cons c eq he) (s.unit_left c eq he)
  coassoc d e f g e₁ e₂ e₃ := LabelledDG.hom_ext (X.coassoc d e f g e₁ e₂ e₃)
    (L.coassoc d e f g e₁ e₂ e₃) fun z => by
      rw [arrowUnit_post' _ _ (LabelledDG.StrictLabels.alpha _ _ _)]
      exact s.coassoc d e f g e₁ e₂ e₃ z

def Hom.total (a : s.Hom t f g) : s.total ⟶ t.total where
  app x := ⟨f.app x, g.app x, a.arrowUnit x, a.representsIso x⟩
  natural ha := LabelledDG.hom_ext (f.natural ha) (g.natural ha) (a.natural ha)
  unit he := LabelledDG.hom_ext (f.unit he) (g.unit he) (a.unit he)
  split c := LabelledDG.hom_ext (f.split c) (g.split c) (a.split c)

def rawBase : LabelledDG ⥤ MarkedDG where
  obj X := X.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

def rawLabel : LabelledDG ⥤ Type where
  obj X := X.Label
  map f := f.label
  map_id _ := rfl
  map_comp _ _ := rfl

variable (J) in
def base : SplitDiagram J LabelledDG ⥤ SplitDiagram J MarkedDG where
  obj X := {
    obj := rawBase.obj ∘ X.obj
    map hf := rawBase.map (X.map hf)
    unit he := rawBase.mapIso (X.unit he)
    split c := rawBase.map (X.split c)
    map_id x := congrArg rawBase.map (X.map_id x)
    map_comp hf hg := congrArg rawBase.map (X.map_comp hf hg)
    unit_natural hf hx hy := congrArg rawBase.map (X.unit_natural hf hx hy)
    natural c d f l r p q := congrArg rawBase.map (X.natural c d f l r p q)
    flip c := congrArg rawBase.map (X.flip c)
    cons c eq he := congrArg rawBase.map (X.cons c eq he)
    coassoc d e f g p q r := congrArg rawBase.map (X.coassoc d e f g p q r)
  }
  map f := {
    app x := rawBase.map (f.app x)
    natural ha := congrArg rawBase.map (f.natural ha)
    unit he := congrArg rawBase.map (f.unit he)
    split c := congrArg rawBase.map (f.split c)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (J) in
def label : SplitDiagram J LabelledDG ⥤ SplitDiagram J Type where
  obj X := {
    obj := rawLabel.obj ∘ X.obj
    map hf := rawLabel.map (X.map hf)
    unit he := rawLabel.mapIso (X.unit he)
    split c := rawLabel.map (X.split c)
    map_id x := congrArg rawLabel.map (X.map_id x)
    map_comp hf hg := congrArg rawLabel.map (X.map_comp hf hg)
    unit_natural hf hx hy := congrArg rawLabel.map (X.unit_natural hf hx hy)
    natural c d f l r p q := congrArg rawLabel.map (X.natural c d f l r p q)
    flip c := congrArg rawLabel.map (X.flip c)
    cons c eq he := congrArg rawLabel.map (X.cons c eq he)
    coassoc d e f g p q r := congrArg rawLabel.map (X.coassoc d e f g p q r)
  }
  map f := {
    app x := rawLabel.map (f.app x)
    natural ha := congrArg rawLabel.map (f.natural ha)
    unit he := congrArg rawLabel.map (f.unit he)
    split c := congrArg rawLabel.map (f.split c)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma arrowUnit_congr {A B : LabelledDG} {f g : A ⟶ B} (eq : f = g) (z) :
    f.arrowUnit z = g.arrowUnit z := congrArg (fun a => a.arrowUnit z) eq

def pack (S : SplitDiagram J LabelledDG) : DiagramLabelling ((base J).obj S) ((label J).obj S) where
  mark x := (S.obj x).mark
  map hf := (S.map hf).arrowUnit
  unit he := (S.unit he).hom.arrowUnit
  split c := (S.split c).arrowUnit
  representsIso_map hf := (S.map hf).representsIso
  representsIso_unit he := (S.unit he).hom.representsIso
  representsIso_split c := (S.split c).representsIso
  map_id x := arrowUnit_congr (S.map_id x)
  map_comp hf hg := arrowUnit_congr (S.map_comp hf hg)
  unit_natural hf hx hy := arrowUnit_congr (S.unit_natural hf hx hy)
  natural c d f l r p q := arrowUnit_congr (S.natural c d f l r p q)
  flip c z := (arrowUnit_congr (S.flip c) z).trans (arrowUnit_post _ (by intro; rfl) _)
  unit_left c eq he := arrowUnit_congr (S.cons c eq he)
  coassoc d e f g p q r z := by
    have eq := arrowUnit_congr (S.coassoc d e f g p q r) z
    rw [arrowUnit_post' _ _ (LabelledDG.StrictLabels.alpha _ _ _)] at eq
    exact eq

def packHom {S T : SplitDiagram J LabelledDG} (f : S ⟶ T) :
    (pack S).Hom (pack T) ((base J).map f) ((label J).map f) where
  arrowUnit x := (f.app x).arrowUnit
  representsIso x := (f.app x).representsIso
  natural ha := arrowUnit_congr (f.natural ha)
  unit he := arrowUnit_congr (f.unit he)
  split c := arrowUnit_congr (f.split c)

def id (s : DiagramLabelling X L) : s.Hom s (𝟙 X) (𝟙 L) := packHom (𝟙 s.total)

def Hom.comp (a : s.Hom t f g) (b : t.Hom u f' g') : s.Hom u (f ≫ f') (g ≫ g') :=
  packHom (a.total ≫ b.total)

-- Postcomposition by `MarkedDG.labels`, but retaining the explicit unit inverse as well.

variable (J) in
def labels : SplitDiagram J MarkedDG ⥤ SplitDiagram J Type where
  obj X := {
    obj := MarkedDG.labels.obj ∘ X.obj
    map hf := MarkedDG.labels.map (X.map hf)
    unit he := MarkedDG.labels.mapIso (X.unit he)
    split c := MarkedDG.labels.map (X.split c)
    map_id x := congrArg MarkedDG.labels.map (X.map_id x)
    map_comp hf hg := congrArg MarkedDG.labels.map (X.map_comp hf hg)
    unit_natural hf hx hy := congrArg MarkedDG.labels.map (X.unit_natural hf hx hy)
    natural c d f l r p q := congrArg MarkedDG.labels.map (X.natural c d f l r p q)
    flip c := congrArg MarkedDG.labels.map (X.flip c)
    cons c eq he := congrArg MarkedDG.labels.map (X.cons c eq he)
    coassoc d e f g p q r := congrArg MarkedDG.labels.map (X.coassoc d e f g p q r)
  }
  map f := {
    app x := MarkedDG.labels.map (f.app x)
    natural ha := congrArg MarkedDG.labels.map (f.natural ha)
    unit he := congrArg MarkedDG.labels.map (f.unit he)
    split c := congrArg MarkedDG.labels.map (f.split c)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

def canonical (X : SplitDiagram J MarkedDG) : DiagramLabelling X ((labels J).obj X) where
  mark _ z := z
  map _ _ := 1
  unit _ _ := 1
  split _ _ := 1
  representsIso_map _ _ := representsIso_one.mpr rfl
  representsIso_unit _ _ := representsIso_one.mpr rfl
  representsIso_split _ _ := representsIso_one.mpr rfl
  map_id _ _ := rfl
  map_comp _ _ _ := by simp
  unit_natural _ _ _ _ := by simp
  natural := by intros; simp
  flip := by intros; simp
  unit_left := by intros; simp
  coassoc := by intros; simp

def canonicalMap (f : X ⟶ Y) : (canonical X).Hom (canonical Y) f ((labels J).map f) where
  arrowUnit _ _ := 1
  representsIso _ _ := representsIso_one.mpr rfl
  natural _ _ := by simp [canonical]
  unit _ _ := by simp [canonical]
  split _ _ := by simp [canonical]

end DiagramLabelling

end

end OAI.CategoryTheory.DG
