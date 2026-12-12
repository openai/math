import OAI.CategoryTheory.DG.InducedDiagram

/-!
A DK presentation compares a marked DG category with a strict model. Its labels recover the marked
category up to isomorphism.
-/

/-! A convenient way to track a low presentation, a strict high object and the comparison
between them. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

structure DKPresentation where
  marked : MarkedDG
  strict : DG.DGCat
  inclusion : marked ⟶ strict.marked
  dk : DKEquivalence inclusion

namespace DKPresentation
variable {X Y Z : DKPresentation}

def labelled (X : DKPresentation) : LabelledDG :=
  ⟨X.strict.marked, X.marked.Obj, X.inclusion.obj⟩

def fullModel (X : DKPresentation) : LabelledDG.FullModel X.labelled X.marked :=
  ⟨X.inclusion, X.dk.qff, .refl _, fun _ => rfl⟩

@[ext]
structure Hom (X Y : DKPresentation) where
  strict : X.strict ⟶ Y.strict
  label : X.marked.Obj → Y.marked.Obj
  arrowUnit : X.marked.Obj → ArrowUnit Y.strict.marked.dg
  representsIso (z : X.marked.Obj) : RepresentsIso (strict.obj (X.inclusion.obj z)) (Y.inclusion.obj (label z)) (arrowUnit z)

namespace Hom

def labelled (f : DKPresentation.Hom X Y) : X.labelled ⟶ Y.labelled :=
  ⟨MarkedDG.strict f.strict, ↾f.label, f.arrowUnit, f.representsIso⟩

lemma labelled_ext {f g : DKPresentation.Hom X Y} (h : f.strict = g.strict)
    (t : f.labelled = g.labelled) :
    f = g :=
  Hom.ext h (congrArg (fun a z => a.label z) t) (congrArg (fun a => a.arrowUnit) t)

def of (a : X.strict ⟶ Y.strict) (t : X.labelled ⟶ Y.labelled) (e : MarkedDG.strict a = t.base) :
    DKPresentation.Hom X Y :=
  ⟨a, t.label, t.arrowUnit, fun z => by
    change RepresentsIso ((MarkedDG.strict a).obj _) _ _
    rw [e]
    exact t.representsIso z⟩

lemma labelled_of (a : X.strict ⟶ Y.strict) (t : X.labelled ⟶ Y.labelled) (e : MarkedDG.strict a = t.base) :
    (of a t e).labelled = t :=
  LabelledDG.Hom.ext e rfl rfl

def id (X : DKPresentation) : DKPresentation.Hom X X := of (𝟙 _) (𝟙 _) rfl

def comp (f : DKPresentation.Hom X Y) (g : DKPresentation.Hom Y Z) : DKPresentation.Hom X Z :=
  of (f.strict ≫ g.strict) (f.labelled ≫ g.labelled) (strict_comp _ _)

lemma labelled_id (X : DKPresentation) : (id X).labelled = 𝟙 _ := rfl

lemma labelled_comp (f : DKPresentation.Hom X Y) (g : DKPresentation.Hom Y Z) :
    (comp f g).labelled = f.labelled ≫ g.labelled :=
  labelled_of ..

end Hom

instance : Category.{0} DKPresentation where
  Hom := DKPresentation.Hom
  id := Hom.id
  comp := DKPresentation.Hom.comp
  id_comp f := Hom.labelled_ext (id_comp f.strict) (by rw [Hom.labelled_comp, Hom.labelled_id, id_comp])
  comp_id f := Hom.labelled_ext (comp_id f.strict) (by rw [Hom.labelled_comp, Hom.labelled_id, comp_id])
  assoc f g h := Hom.labelled_ext (assoc f.strict g.strict h.strict) (by simp only [Hom.labelled_comp, assoc])

lemma labelled_id (X : DKPresentation) : (𝟙 X : X ⟶ X).labelled = 𝟙 _ := rfl

lemma labelled_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).labelled = f.labelled ≫ g.labelled := f.labelled_comp g

def strictFunctor : DKPresentation ⥤ DG.DGCat where
  obj := DKPresentation.strict
  map := Hom.strict
  map_id _ := rfl
  map_comp _ _ := rfl

def labelsFunctor : DKPresentation ⥤ LabelledDG where
  obj := labelled
  map := Hom.labelled
  map_id := labelled_id
  map_comp := labelled_comp

structure LiftIso (X Y : DKPresentation) where
  strict : X.strict ≅ Y.strict
  labelled : X.labelled ≅ Y.labelled
  hom : MarkedDG.strict strict.hom = labelled.hom.base
  inv : MarkedDG.strict strict.inv = labelled.inv.base

def LiftIso.iso (i : LiftIso X Y) : X ≅ Y where
  hom := Hom.of _ _ i.hom
  inv := Hom.of _ _ i.inv
  hom_inv_id := Hom.labelled_ext i.strict.hom_inv_id (by
    rw [labelled_comp, Hom.labelled_of, Hom.labelled_of, labelled_id, Iso.hom_inv_id])
  inv_hom_id := Hom.labelled_ext i.strict.inv_hom_id (by
    rw [labelled_comp, Hom.labelled_of, Hom.labelled_of, labelled_id, Iso.inv_hom_id])

lemma LiftIso.labelled_hom (i : LiftIso X Y) : i.iso.hom.labelled = i.labelled.hom :=
  Hom.labelled_of _ _ i.hom

lemma LiftIso.labelled_inv (i : LiftIso X Y) : i.iso.inv.labelled = i.labelled.inv :=
  Hom.labelled_of _ _ i.inv

/-- An arrow is invertible if high part is invertible and labels bijective. -/
lemma iso (f : X ⟶ Y) [IsIso f.strict] (h : Function.Bijective f.label) : IsIso f :=
  let i := asIso f.strict
  let l : X.labelled.Label ≅ Y.labelled.Label := Equiv.toIso (Equiv.ofBijective f.label h)
  let t :=
    LabelledDG.iso (X := X.labelled) (Y := Y.labelled) (Q.mapIso i) l f.arrowUnit f.representsIso
  inferInstanceAs (IsIso ((⟨i, t, rfl, rfl⟩ : LiftIso X Y).iso.hom))

def Hom.marked (f : X ⟶ Y) : X.marked ⟶ Y.marked :=
  X.fullModel.arrow Y.fullModel f.labelled

lemma Hom.read (f : X ⟶ Y) : X.fullModel.IsInduced Y.fullModel f.labelled f.marked :=
  X.fullModel.isInduced Y.fullModel f.labelled

lemma Hom.comparison (f : X ⟶ Y) :
    Comparison (X.inclusion ≫ MarkedDG.strict f.strict) (f.marked ≫ Y.inclusion) f.arrowUnit :=
  f.read.comparison

def markedFunctor : DKPresentation ⥤ MarkedDG where
  obj := marked
  map := Hom.marked
  map_id X := (DKPresentation.Hom.read _).transfer X.fullModel.id (labelled_id X)
  map_comp f g := (DKPresentation.Hom.read _).transfer (f.read.comp g.read) (labelled_comp _ _)

lemma marked_id (X : DKPresentation) : (𝟙 X : X ⟶ X).marked = 𝟙 X.marked :=
  markedFunctor.map_id X

lemma marked_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).marked = f.marked ≫ g.marked :=
  markedFunctor.map_comp _ _

lemma comp_arrowUnit (f : X ⟶ Y) (g : Y ⟶ Z) (z) :
    (f ≫ g).arrowUnit z = (MarkedDG.strict g.strict).arrowUnit (f.arrowUnit z) *
      g.arrowUnit (f.marked.obj z) := rfl

lemma ext {f g : X ⟶ Y}
    (lo : f.marked = g.marked) (hi : f.strict = g.strict) (tone : ∀ z, f.arrowUnit z =
        g.arrowUnit z) :
    f = g :=
  Hom.ext hi (congrArg MarkedDG.Hom.obj lo) (funext tone)

/-- Build an `DKPresentation` arrow over given low and high maps. -/
def arrow (lo : X.marked ⟶ Y.marked) (hi : X.strict ⟶ Y.strict) (tone : X.marked.Obj →
      ArrowUnit Y.strict.marked.dg)
    (t : Comparison (X.inclusion ≫ MarkedDG.strict hi) (lo ≫ Y.inclusion) tone) : X ⟶ Y :=
  ⟨hi, lo.obj, tone, t.representsIso⟩

lemma arrow_marked (lo : X.marked ⟶ Y.marked) (hi : X.strict ⟶ Y.strict)
    (tone : X.marked.Obj → ArrowUnit Y.strict.marked.dg)
    (t : Comparison (X.inclusion ≫ MarkedDG.strict hi) (lo ≫ Y.inclusion) tone) :
    (arrow lo hi tone t).marked = lo :=
  Y.dk.qff.cancel (fun _ => rfl) ((arrow lo hi tone t).comparison.eq t)

lemma Hom.dk (f : X ⟶ Y) : DKEquivalence f.marked ↔ DGCat.DKEquivalence f.strict := by
  rw [← Q_dk]
  exact ⟨fun l => X.dk.of_comp_right (f.comparison.symm.dk (l.comp Y.dk)),
    fun h => Y.dk.of_comp_left (f.comparison.dk (X.dk.comp h))⟩

lemma iso_of_iso (f : X ⟶ Y) (hi : IsIso f.strict) (lo : IsIso f.marked) : IsIso f :=
  iso f (labels.mapIso (asIso f.marked)).toEquiv.bijective

end DKPresentation

end

end OAI.CategoryTheory.DG

/-! ## `PresentsHom` relation -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace DKPresentation
variable {X Y Z X' Y' : DKPresentation}

def box (X Y : DKPresentation) : DKPresentation where
  marked := X.marked ⊗ Y.marked
  strict := X.strict ⊗ Y.strict
  inclusion := X.inclusion ⊗ₘ Y.inclusion
  dk := X.dk.tensor Y.dk

def unit : DKPresentation :=
  ⟨𝟙_ MarkedDG, 𝟙_ DG.DGCat, 𝟙 _, dk_of_iso _⟩

def boxHom (f : X ⟶ Y) (g : X' ⟶ Y') : box X X' ⟶ box Y Y' :=
  Hom.of (f.strict ⊗ₘ g.strict) (f.labelled ⊗ₘ g.labelled) (strict_tensor f.strict g.strict)

lemma boxHom_labelled (f : X ⟶ Y) (g : X' ⟶ Y') :
    (boxHom f g).labelled = f.labelled ⊗ₘ g.labelled :=
  Hom.labelled_of _ _ (strict_tensor f.strict g.strict)

def assocIso (X Y Z : DKPresentation) : LiftIso (box (box X Y) Z) (box X (box Y Z)) where
  strict := α_ X.strict Y.strict Z.strict
  labelled := α_ X.labelled Y.labelled Z.labelled
  hom := rfl
  inv := rfl

def leftIso (X : DKPresentation) : LiftIso (box unit X) X :=
  ⟨λ_ X.strict, λ_ X.labelled, rfl, rfl⟩

def rightIso (X : DKPresentation) : LiftIso (box X unit) X :=
  ⟨ρ_ X.strict, ρ_ X.labelled, rfl, rfl⟩

def swapIso (X Y : DKPresentation) : LiftIso (box X Y) (box Y X) :=
  ⟨β_ X.strict Y.strict, β_ X.labelled Y.labelled, rfl, rfl⟩

instance : MonoidalCategoryStruct DKPresentation where
  tensorObj := box
  tensorHom := boxHom
  whiskerLeft X _ _ f := boxHom (𝟙 X) f
  whiskerRight f X := boxHom f (𝟙 X)
  tensorUnit := unit
  associator X Y Z := (assocIso X Y Z).iso
  leftUnitor X := (leftIso X).iso
  rightUnitor X := (rightIso X).iso

def swap (X Y : DKPresentation) : X ⊗ Y ≅ Y ⊗ X := (swapIso X Y).iso

variable {A B C A' B' : LabelledDG}

abbrev PresentsObj (X : DKPresentation) (A : LabelledDG) := A = X.labelled

structure PresentsHom (f : X ⟶ Y) (a : A ⟶ B) : Prop where
  src : PresentsObj X A
  tgt : PresentsObj Y B
  eq : HEq a f.labelled

variable {f g : X ⟶ Y} {a b : A ⟶ B}

lemma presentsObj (X : DKPresentation) : PresentsObj X X.labelled := rfl

lemma presentsHom (f : X ⟶ Y) : PresentsHom f f.labelled := ⟨rfl, rfl, .rfl⟩

lemma PresentsHom.ext (h : PresentsHom f a) (k : PresentsHom g b) (hi : f.strict = g.strict)
    (e : a = b) : f = g :=
  Hom.labelled_ext hi <| eq_of_heq (h.eq.symm.trans (by rw [e]; exact k.eq))

lemma PresentsHom.transfer (h : PresentsHom f a) (k : PresentsHom g b) (e : f = g) : a = b :=
  eq_of_heq (h.eq.trans (by rw [e]; exact k.eq.symm))

lemma PresentsObj.id (h : PresentsObj X A) : PresentsHom (𝟙 X) (𝟙 A) := by
  subst A
  exact presentsHom _

lemma PresentsHom.comp {g : Y ⟶ Z} {b : B ⟶ C}
    (h : PresentsHom f a) (k : PresentsHom g b) : PresentsHom (f ≫ g) (a ≫ b) := by
  refine ⟨h.src, k.tgt, ?_⟩
  obtain ⟨rfl, rfl, p⟩ := h
  obtain ⟨_, rfl, q⟩ := k
  rw [eq_of_heq p, eq_of_heq q, labelled_comp]

lemma presentsUnitObj : PresentsObj (𝟙_ DKPresentation) (𝟙_ LabelledDG) := rfl

lemma PresentsObj.tensor (h : PresentsObj X A) (k : PresentsObj Y B) :
    PresentsObj (X ⊗ Y) (A ⊗ B) := by
  subst A B
  rfl

lemma PresentsHom.tensor {g : X' ⟶ Y'} {b : A' ⟶ B'}
    (h : PresentsHom f a) (k : PresentsHom g b) : PresentsHom (f ⊗ₘ g) (a ⊗ₘ b) := by
  refine ⟨h.src.tensor k.src, h.tgt.tensor k.tgt, ?_⟩
  obtain ⟨rfl, rfl, p⟩ := h
  obtain ⟨rfl, rfl, q⟩ := k
  rw [eq_of_heq p, eq_of_heq q]
  exact heq_of_eq (boxHom_labelled f g).symm

lemma PresentsHom.right (h : PresentsHom f a) (k : PresentsObj Z C) :
    PresentsHom (f ▷ Z) (a ▷ C) := h.tensor k.id

lemma PresentsObj.whisker (k : PresentsObj Z C) (h : PresentsHom f a) :
    PresentsHom (Z ◁ f) (C ◁ a) := k.id.tensor h

namespace PresentsObj

variable (x : PresentsObj X A)
include x

lemma assoc (y : PresentsObj Y B) (z : PresentsObj Z C) :
    PresentsHom (α_ X Y Z).hom (α_ A B C).hom := by
  refine ⟨(x.tensor y).tensor z, x.tensor (y.tensor z), ?_⟩
  subst A B C
  exact heq_of_eq (assocIso X Y Z).labelled_hom.symm

lemma assoc' (y : PresentsObj Y B) (z : PresentsObj Z C) :
    PresentsHom (α_ X Y Z).inv (α_ A B C).inv := by
  refine ⟨x.tensor (y.tensor z), (x.tensor y).tensor z, ?_⟩
  subst A B C
  exact heq_of_eq (assocIso X Y Z).labelled_inv.symm

lemma left : PresentsHom (λ_ X).hom (λ_ A).hom := by
  refine ⟨presentsUnitObj.tensor x, x, ?_⟩
  subst A
  exact heq_of_eq (leftIso X).labelled_hom.symm

lemma left' : PresentsHom (λ_ X).inv (λ_ A).inv := by
  refine ⟨x, presentsUnitObj.tensor x, ?_⟩
  subst A
  exact heq_of_eq (leftIso X).labelled_inv.symm

lemma right : PresentsHom (ρ_ X).hom (ρ_ A).hom := by
  refine ⟨x.tensor presentsUnitObj, x, ?_⟩
  subst A
  exact heq_of_eq (rightIso X).labelled_hom.symm

lemma swap (y : PresentsObj Y B) : PresentsHom (DKPresentation.swap X Y).hom (β_ A B).hom := by
  refine ⟨x.tensor y, y.tensor x, ?_⟩
  subst A B
  exact heq_of_eq (swapIso X Y).labelled_hom.symm

end PresentsObj

end DKPresentation

end

end OAI.CategoryTheory.DG

/-! ## Symmetric monoidal structure -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace DKPresentation
variable {X Y Z X' Y' : DKPresentation}

lemma tensor_id (X Y : DKPresentation) : (𝟙 X ⊗ₘ 𝟙 Y) = 𝟙 (X ⊗ Y) :=
  let x := presentsObj X
  let y := presentsObj Y
  (x.id.tensor y.id).ext (x.tensor y).id
    (id_tensorHom_id X.strict Y.strict) (id_tensorHom_id ..)

lemma pent (W X Y Z : DKPresentation) :
    ((α_ W X Y).hom ▷ Z) ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom =
    (α_ (W ⊗ X) Y Z).hom ≫ (α_ W X (Y ⊗ Z)).hom :=
  let w := presentsObj W
  let x := presentsObj X
  let y := presentsObj Y
  let z := presentsObj Z
  (((w.assoc x y).right z).comp
    ((w.assoc (x.tensor y) z).comp (w.whisker (x.assoc y z)))).ext
    (((w.tensor x).assoc y z).comp (w.assoc x (y.tensor z)))
    (pentagon W.strict X.strict Y.strict Z.strict) (pentagon ..)

instance : MonoidalCategory DKPresentation where
  tensorHom_def f g :=
    ((presentsHom f).tensor (presentsHom g)).ext
      (((presentsHom f).right (presentsHom g).src).comp ((presentsHom f).tgt.whisker (presentsHom g)))
      (tensorHom_def f.strict g.strict) (tensorHom_def ..)
  id_tensorHom_id := tensor_id
  tensorHom_comp_tensorHom f f' g g' :=
    (((presentsHom f).tensor (presentsHom f')).comp ((presentsHom g).tensor (presentsHom g'))).ext
      (((presentsHom f).comp (presentsHom g)).tensor ((presentsHom f').comp (presentsHom g')))
      (tensorHom_comp_tensorHom f.strict f'.strict g.strict g'.strict) (tensorHom_comp_tensorHom ..)
  whiskerLeft_id := tensor_id
  id_whiskerRight := tensor_id
  associator_naturality f g h :=
    let u := presentsHom f
    let v := presentsHom g
    let w := presentsHom h
    (((u.tensor v).tensor w).comp (u.tgt.assoc v.tgt w.tgt)).ext
      ((u.src.assoc v.src w.src).comp (u.tensor (v.tensor w)))
      (associator_naturality f.strict g.strict h.strict) (associator_naturality ..)
  leftUnitor_naturality f :=
    let u := presentsHom f
    ((presentsUnitObj.whisker u).comp u.tgt.left).ext (u.src.left.comp u)
      (leftUnitor_naturality f.strict) (leftUnitor_naturality ..)
  rightUnitor_naturality f :=
    let u := presentsHom f
    ((u.right presentsUnitObj).comp u.tgt.right).ext (u.src.right.comp u)
      (rightUnitor_naturality f.strict) (rightUnitor_naturality ..)
  pentagon := pent
  triangle X Y :=
    let x := presentsObj X
    let y := presentsObj Y
    ((x.assoc presentsUnitObj y).comp (x.whisker y.left)).ext (x.right.right y)
      (triangle X.strict Y.strict) (triangle ..)

open BraidedCategory

lemma swap_nat (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g) ≫ (DKPresentation.swap _ _).hom = (DKPresentation.swap _ _).hom ≫ (g ⊗ₘ f) :=
  let u := presentsHom f
  let v := presentsHom g
  ((u.tensor v).comp (u.tgt.swap v.tgt)).ext
    ((u.src.swap v.src).comp (v.tensor u))
    (braiding_naturality f.strict g.strict) (braiding_naturality ..)

instance : SymmetricCategory DKPresentation where
  braiding := DKPresentation.swap
  braiding_naturality_left f Z := DKPresentation.swap_nat f (𝟙 Z)
  braiding_naturality_right X _ _ f := DKPresentation.swap_nat (𝟙 X) f
  hexagon_forward X Y Z :=
    let x := presentsObj X
    let y := presentsObj Y
    let z := presentsObj Z
    ((x.assoc y z).comp ((x.swap (y.tensor z)).comp (y.assoc z x))).ext
      (((x.swap y).right z).comp ((y.assoc x z).comp (y.whisker (x.swap z))))
      (hexagon_forward X.strict Y.strict Z.strict) (hexagon_forward ..)
  hexagon_reverse X Y Z :=
    let x := presentsObj X
    let y := presentsObj Y
    let z := presentsObj Z
    ((x.assoc' y z).comp (((x.tensor y).swap z).comp (z.assoc' x y))).ext
      ((x.whisker (y.swap z)).comp ((x.assoc' z y).comp ((x.swap z).right y)))
      (hexagon_reverse X.strict Y.strict Z.strict) (hexagon_reverse ..)
  symmetry X Y :=
    let x := presentsObj X
    let y := presentsObj Y
    ((x.swap y).comp (y.swap x)).ext (x.tensor y).id
      (SymmetricCategory.symmetry X.strict Y.strict) (SymmetricCategory.symmetry ..)

lemma marked_tensor (f : X ⟶ Y) (g : X' ⟶ Y') :
    (f ⊗ₘ g).marked = f.marked ⊗ₘ g.marked :=
  (DKPresentation.Hom.read _).transfer (f.read.tensor g.read) (boxHom_labelled ..)

lemma marked_assoc (X Y Z : DKPresentation) :
    (α_ X Y Z).hom.marked = (α_ X.marked Y.marked Z.marked).hom :=
  (DKPresentation.Hom.read _).transfer (LabelledDG.FullModel.assoc X.fullModel Y.fullModel
      Z.fullModel)
    ((assocIso X Y Z).labelled_hom)

lemma marked_swap (X Y : DKPresentation) :
    (β_ X Y).hom.marked = (β_ X.marked Y.marked).hom :=
  (DKPresentation.Hom.read _).transfer (LabelledDG.FullModel.swap X.fullModel Y.fullModel)
    ((swapIso X Y).labelled_hom)

lemma marked_strictLabels (f : X ⟶ Y) (g : X.marked ⟶ Y.marked)
    (e : ∀ z, f.label z = g.obj z) (tone : ∀ z, f.arrowUnit z = 1)
    (w : X.inclusion ≫ MarkedDG.strict f.strict = g ≫ Y.inclusion) :
    f.marked = g :=
  Y.dk.qff.cancel e (f.comparison.eq ((comparison_one.mpr w).congr (fun z => (tone z).symm)))

lemma marked_left (X : DKPresentation) :
    (λ_ X).hom.marked = (λ_ X.marked).hom :=
  marked_strictLabels _ _ (fun _ => rfl) (fun _ => rfl) (leftUnitor_naturality X.inclusion)

lemma marked_right (X : DKPresentation) :
    (ρ_ X).hom.marked = (ρ_ X.marked).hom :=
  marked_strictLabels _ _ (fun _ => rfl) (fun _ => rfl) (rightUnitor_naturality X.inclusion)

lemma marked_whisker (X : DKPresentation) (f : Y ⟶ Z) :
    (X ◁ f).marked = X.marked ◁ f.marked :=
  (marked_tensor (𝟙 X) f).trans (by rw [marked_id]; rfl)

lemma marked_whiskerRight (f : X ⟶ Y) (Z : DKPresentation) :
    (f ▷ Z).marked = f.marked ▷ Z.marked :=
  (marked_tensor f (𝟙 Z)).trans (by rw [marked_id]; rfl)

instance : markedFunctor.Monoidal :=
  CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso _ _ := Iso.refl _
    μIso_hom_natural_left f X :=
      (comp_id _).trans ((marked_whiskerRight f X).symm.trans (id_comp _).symm)
    μIso_hom_natural_right X f :=
      (comp_id _).trans ((marked_whisker X f).symm.trans (id_comp _).symm)
    associativity X Y Z := by
      simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, id_whiskerRight, id_comp, comp_id]
      exact marked_assoc X Y Z
    left_unitality X := by
      simp only [Iso.refl_hom, id_whiskerRight, id_comp]
      exact (marked_left _).symm
    right_unitality X := by
      simp only [Iso.refl_hom, MonoidalCategory.whiskerLeft_id, id_comp]
      exact (marked_right _).symm
  }

instance : markedFunctor.Braided where
  braided X Y := (id_comp _).trans ((marked_swap X Y).trans (comp_id _).symm)

end DKPresentation

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor MonoidalCategory
open ArrowUnit MarkedDG

attribute [local irreducible] MarkedDG.Hom.arrowUnit ArrowUnit.tensorCode BigradedDG.tensor
  BigradedDG.Cochain.coh

namespace MarkedDG

variable {X Y Z : MarkedDG} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma DKEquivalence.comparison_lift (df : DKEquivalence f) {a b : Y ⟶ Z} {p}
    (t : Comparison (f ≫ a) (f ≫ b) p) :
    ∃ q, Comparison a b q ∧ ∀ z, q (f.obj z) = p z := by
  obtain ⟨g, s, v⟩ := df.lift (𝟙 Y)
  have u := v.post a
  have w := (v.post b).symm
  rw [id_comp, assoc] at u w
  refine ⟨_, (u.trans (t.pre g)).trans w, fun z => ?_⟩
  obtain ⟨r, h, e⟩ :=
    df.qff.arrowUnit_surj (i := z) (j := g.obj (f.obj z)) (v.representsIso (f.obj z))
  change a.arrowUnit (s (f.obj z)) * p (g.obj (f.obj z)) * (b.arrowUnit (s (f.obj z)))⁻¹ = p z
  rw [← e, ← comp_arrowUnit, ← comp_arrowUnit, ← t.natural_arrowUnit h, mul_inv_cancel_right]

lemma DKEquivalence.comparison_ext (df : DKEquivalence f) {a b : Y ⟶ Z} {p q}
    (t : Comparison a b p) (u : Comparison a b q)
    (h : ∀ z, p (f.obj z) = q (f.obj z)) :
    ∀ z, p z = q z := by
  intro z
  obtain ⟨x, r, s⟩ := df.cover z
  exact mul_right_cancel (b := b.arrowUnit r)
    (by rw [t.natural_arrowUnit s, u.natural_arrowUnit s, h])

end MarkedDG

namespace DKPresentation

open RepLift
variable {X Y Z : DKPresentation}

lemma cart_exists (g : Y ⟶ Z) (d : QuasiFullyFaithful (MarkedDG.strict g.strict)) (h : X ⟶ Z)
    (l : X.marked ⟶ Y.marked) (a : X.strict ⟶ Y.strict)
    (e : l ≫ g.marked = h.marked) (k : a ≫ g.strict = h.strict) :
    ∃ f : X ⟶ Y, f.marked = l ∧ f.strict = a ∧ f ≫ g = h := by
  have t := g.comparison.symm.pre l
  rw [← assoc, ← assoc, e] at t
  have w := h.comparison.trans t
  rw [← k, strict_comp, ← assoc] at w
  obtain ⟨p, s, r⟩ := d.comparison_lift w
  refine ⟨arrow _ _ _ s, arrow_marked .., rfl, ext ?_ k (fun z => ?_)⟩
  · rw [DKPresentation.marked_comp, arrow_marked, e]
  · rw [DKPresentation.comp_arrowUnit, arrow_marked]
    change (MarkedDG.strict g.strict).arrowUnit (p z) * _ = _
    rw [r]
    exact inv_mul_cancel_right _ _

lemma cart_ext (g : Y ⟶ Z) (d : QuasiFullyFaithful (MarkedDG.strict g.strict)) {f f' : X ⟶ Y}
    (lo : f.marked = f'.marked) (hi : f.strict = f'.strict)
    (eq : f ≫ g = f' ≫ g) :
    f = f' := by
  refine ext lo hi fun z => ?_
  apply d.arrowUnit_inj (f.comparison.representsIso z)
  · rw [hi, lo]
    exact f'.comparison.representsIso z
  · have e : (f ≫ g).arrowUnit z = (f' ≫ g).arrowUnit z := by rw [eq]
    rw [DKPresentation.comp_arrowUnit, DKPresentation.comp_arrowUnit, lo] at e
    exact mul_right_cancel e

lemma cart (g : Y ⟶ Z) (i : IsIso g.strict) : Cartesian markedFunctor g := by
  have d : QuasiFullyFaithful (MarkedDG.strict g.strict) := qff_of_iso (Q.map g.strict)
  intro X h l e
  obtain ⟨f, w, _, r⟩ := cart_exists g d h l (h.strict ≫ CategoryTheory.inv g.strict) e (by simp)
  refine ⟨f, ⟨w, r⟩, ?_⟩
  rintro f' ⟨s, t⟩
  have p := t.trans r.symm
  exact cart_ext g d (s.trans w.symm)
    ((cancel_mono g.strict).mp (congrArg Hom.strict p)) p

lemma co_exists (f : X ⟶ Y) (d : DKEquivalence f.marked) (h : X ⟶ Z)
    (l : Y.marked ⟶ Z.marked) (a : Y.strict ⟶ Z.strict)
    (e : f.marked ≫ l = h.marked) (k : f.strict ≫ a = h.strict) :
    ∃ g : Y ⟶ Z, g.marked = l ∧ g.strict = a ∧ f ≫ g = h := by
  have t := (f.comparison.post (MarkedDG.strict a)).symm
  rw [assoc, assoc, ← strict_comp, k] at t
  have w := t.trans h.comparison
  rw [← e, assoc] at w
  obtain ⟨p, s, r⟩ := d.comparison_lift w
  refine ⟨arrow _ _ _ s, arrow_marked .., rfl, ext ?_ k (fun z => ?_)⟩
  · rw [DKPresentation.marked_comp, arrow_marked, e]
  · rw [DKPresentation.comp_arrowUnit]
    change (MarkedDG.strict a).arrowUnit (f.arrowUnit z) * p (f.marked.obj z) = _
    rw [r]
    exact mul_inv_cancel_left _ _

lemma co_ext (f : X ⟶ Y) (d : DKEquivalence f.marked) {g g' : Y ⟶ Z}
    (lo : g.marked = g'.marked) (hi : g.strict = g'.strict)
    (eq : f ≫ g = f ≫ g') :
    g = g' := by
  refine ext lo hi (d.comparison_ext g.comparison ?_ (fun z => ?_))
  · rw [lo, hi]; exact g'.comparison
  · have e : (f ≫ g).arrowUnit z = (f ≫ g').arrowUnit z := by rw [eq]
    rw [DKPresentation.comp_arrowUnit, DKPresentation.comp_arrowUnit, hi] at e
    exact mul_left_cancel e

lemma co (f : X ⟶ Y) (i : IsIso f.strict) : Cocartesian markedFunctor f := by
  have d := f.dk.mpr ((Q_dk _).mp (dk_of_iso _))
  intro Z h l e
  obtain ⟨g, w, _, r⟩ := co_exists f d h l (CategoryTheory.inv f.strict ≫ h.strict) e (by simp)
  refine ⟨g, ⟨w, r⟩, ?_⟩
  rintro g' ⟨s, t⟩
  have p := t.trans r.symm
  exact co_ext f d (s.trans w.symm)
    ((cancel_epi f.strict).mp (congrArg Hom.strict p)) p

end DKPresentation

namespace MarkedDG

lemma DKEquivalence.factor {X Y Z : MarkedDG} {f : X ⟶ Y}
    (df : DKEquivalence f) (g : X ⟶ Z) :
    ∃ h p, Comparison g (f ≫ h) p := by
  obtain ⟨b, _, s⟩ := df.lift (𝟙 Y)
  have v := s.pre f
  rw [comp_id, ← assoc] at v
  nth_rw 1 [← id_comp f] at v
  obtain ⟨_, u, _⟩ := df.qff.comparison_lift v
  have t := u.post g
  rw [id_comp, assoc] at t
  exact ⟨_, _, t⟩

end MarkedDG

end

end OAI.CategoryTheory.DG
