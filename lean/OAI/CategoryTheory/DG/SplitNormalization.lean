import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.WithTerminal.Cone
import OAI.CategoryTheory.DG.DerivedTensor
import OAI.CategoryTheory.DG.SplitColimits

/-!
Normalization restores the nullary unit isomorphisms in left adjoints on split diagrams. Components
of nullary slices index the initial diagram.
-/

/-! At x take a copy of the monoidal unit for each component of the slice indexing blank
entrances to x. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe v w u s

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

namespace ActiveCat

def nullaryPair (J : Type) [SmallCategory J] [HasProjections J] : ObjectProperty (ActiveCat J) :=
  fun x => IsEmpty (Slot x.underlying)

abbrev Nullary (J : Type) [SmallCategory J] [HasProjections J] :=
  (nullaryPair J).FullSubcategory

def includeNullary (J : Type) [SmallCategory J] [HasProjections J] : Nullary J ⥤ ActiveCat J :=
  (nullaryPair J).ι

end ActiveCat

namespace SplitExtension.PointwiseLan

variable {I K : Type} [SmallCategory I] [SmallCategory K]
  {T : Type s} [Category.{w} T] [HasColimitsOfSize.{0, 0} T]
  (P : I ⥤ K) (D : I ⥤ T)

def leg {x : I} {y : K} (p : P.obj x ⟶ y) :
    D.obj x ⟶ (P.lan.obj D).obj y :=
  (P.lanUnit.app D).app x ≫ (P.lan.obj D).map p

lemma legPre {x z : I} {y : K} (f : x ⟶ z) (p : P.obj z ⟶ y) :
    leg P D (P.map f ≫ p) = D.map f ≫ leg P D p := by
  have h : D.map f ≫ (P.lanUnit.app D).app z =
      (P.lanUnit.app D).app x ≫ (P.lan.obj D).map (P.map f) :=
    (P.lanUnit.app D).naturality f
  unfold leg
  rw [map_comp, ← assoc (D.map f), h, assoc]

@[reassoc]
lemma legPost {x : I} {y z : K} (p : P.obj x ⟶ y) (g : y ⟶ z) :
    leg P D p ≫ (P.lan.obj D).map g = leg P D (p ≫ g) := by
  unfold leg
  rw [assoc, map_comp]

lemma leg_id (x : I) :
    leg P D (𝟙 (P.obj x)) = (P.lanUnit.app D).app x := by
  erw [leg, (P.lan.obj D).map_id, comp_id]

def isColimit (y : K) :
    IsColimit ((LeftExtension.mk (P.lan.obj D) (P.lanUnit.app D)).coconeAt y) :=
  isPointwiseLeftKanExtensionOfIsLeftKanExtension _ _ _

lemma hom_ext {y : K} {z : T} {f g : (P.lan.obj D).obj y ⟶ z}
    (h : ∀ {x : I} (p : P.obj x ⟶ y), leg P D p ≫ f = leg P D p ≫ g) :
    f = g :=
  (isColimit P D y).hom_ext (fun i => h i.hom)

variable {y : K} {z : T}
  (k : ∀ {x : I}, (P.obj x ⟶ y) → (D.obj x ⟶ z))
  (h : ∀ {a b : I} (f : a ⟶ b) (p : P.obj b ⟶ y),
    D.map f ≫ k p = k (P.map f ≫ p))

def desc : (P.lan.obj D).obj y ⟶ z :=
  (isColimit P D y).desc {
    pt := z
    ι := {
      app := fun i => k i.hom
      naturality := fun _ j f => (h f.left j.hom).trans
        ((congrArg k (CostructuredArrow.w f)).trans (comp_id _).symm)
    }
  }

lemma leg_desc {x : I} (p : P.obj x ⟶ y) :
    leg P D p ≫ desc P D k h = k p := by
  unfold desc
  exact (isColimit P D y).fac _ (.mk p)

end SplitExtension.PointwiseLan

namespace SplitExtension.Initial

open ActiveCat

abbrev underlying (b : Nullary J) := b.obj.underlying

theorem active {b : Nullary J} {x : J} (p : underlying b ⟶ x) : Active p :=
  fun s => (show IsEmpty (Slot (underlying b)) from b.property).false s |>.elim

def ofEmpty {x : J} (e : IsEmpty (Slot x)) : Nullary J := ⟨⟨x⟩, e⟩

def homMk {b b' : Nullary J} (p : underlying b ⟶ underlying b') : b ⟶ b' :=
  ⟨⟨p, active p⟩⟩

variable [HasColimitsOfSize.{0, 0} C] (C)

abbrev constantUnit (J : Type) [SmallCategory J] [HasProjections J] : Nullary J ⥤ C :=
  (const _).obj (𝟙_ C)

abbrev unitLan (J : Type) [SmallCategory J] [HasProjections J] : ActiveCat J ⥤ C :=
  (includeNullary J).lan.obj (constantUnit C J)

abbrev obj (x : J) : C := (unitLan C J).obj ⟨x⟩

def inclusion {x : J} (b : Nullary J) (p : underlying b ⟶ x) :
    𝟙_ C ⟶ obj C x :=
  PointwiseLan.leg (includeNullary J) (constantUnit C J) (x := b) (y := ⟨x⟩) ⟨p, active p⟩

section
omit [SymmetricCategory C]
lemma inclusion_precomp {x : J} (b b' : Nullary J) (p : underlying b ⟶ underlying b')
    (q : underlying b' ⟶ x) :
    inclusion C b (p ≫ q) = inclusion C b' q :=
  (PointwiseLan.legPre (includeNullary J) (constantUnit C J) (homMk p)
    (y := ⟨x⟩) ⟨q, active q⟩).trans (id_comp _)

def map {x y : J} {p : x ⟶ y} (hp : Active p) :
    obj C x ⟶ obj C y :=
  (unitLan C J).map ⟨p, hp⟩

@[reassoc]
lemma inclusion_map {x y : J} (b : Nullary J) (p : underlying b ⟶ x)
    {q : x ⟶ y} (hq : Active q) :
    inclusion C b p ≫ map C hq = inclusion C b (p ≫ q) :=
  PointwiseLan.legPost (includeNullary J) (constantUnit C J) (x := b) (y := ⟨x⟩) (z := ⟨y⟩)
    ⟨p, active p⟩ ⟨q, hq⟩

lemma hom_ext {x : J} {z : C} {f g : obj C x ⟶ z}
    (h : ∀ b p, inclusion C b p ≫ f = inclusion C b p ≫ g) : f = g :=
  PointwiseLan.hom_ext (includeNullary J) (constantUnit C J) (fun {b} p => h b p.underlying)

section

variable {x : J} {z : C}
    (k : ∀ b : Nullary J, (underlying b ⟶ x) → (𝟙_ C ⟶ z))
    (h : ∀ (b b' : Nullary J) (p : underlying b ⟶ underlying b') (q : underlying b' ⟶ x),
      k b' q = k b (p ≫ q))

def desc : obj C x ⟶ z :=
  PointwiseLan.desc (includeNullary J) (constantUnit C J) (y := ⟨x⟩) (fun {b} p => k b p.underlying)
    (fun {a b} p q => (id_comp _).trans (h a b p.hom.underlying q.underlying))

lemma inclusion_desc (b : Nullary J) (p : underlying b ⟶ x) :
    inclusion C b p ≫ desc C k h = k b p := by
  apply PointwiseLan.leg_desc
  exact fun {a b} p q => (id_comp _).trans (h a b p.hom.underlying q.underlying)

end

def counit {x : J} : obj C x ⟶ 𝟙_ C :=
  desc C (fun _ _ => 𝟙 _) (fun _ _ _ _ => rfl)

lemma inclusion_counit {x : J} (b : Nullary J) (p : underlying b ⟶ x) :
    inclusion C b p ≫ counit C = 𝟙 _ := inclusion_desc ..

def unitIso {x : J} (e : IsEmpty (Slot x)) : obj C x ≅ 𝟙_ C where
  hom := counit C
  inv := inclusion C (ofEmpty e) (𝟙 x)
  inv_hom_id := inclusion_counit ..
  hom_inv_id := hom_ext C (fun b p => by
    rw [← assoc, inclusion_counit, id_comp, comp_id]
    have h : inclusion C b (p ≫ 𝟙 x) = inclusion C (ofEmpty e) (𝟙 x) :=
      inclusion_precomp C b (ofEmpty e) p (𝟙 x)
    simpa only [comp_id] using h.symm)

def split {x y z : J} (p : x ⟶ y) (q : x ⟶ z) :
    obj C x ⟶ obj C y ⊗ obj C z :=
  desc C
    (fun b f => (λ_ _).inv ≫ (inclusion C b (f ≫ p) ⊗ₘ inclusion C b (f ≫ q)))
    (fun b b' f g => by
      rw [assoc, assoc, inclusion_precomp C b b', inclusion_precomp C b b'])

@[reassoc]
lemma inclusion_split {x y z : J} (b : Nullary J) (f : underlying b ⟶ x)
    (p : x ⟶ y) (q : x ⟶ z) :
    inclusion C b f ≫ split C p q =
      (λ_ _).inv ≫ (inclusion C b (f ≫ p) ⊗ₘ inclusion C b (f ≫ q)) :=
  inclusion_desc ..

end

def diagram (J : Type) [SmallCategory J] [HasProjections J] : SplitDiagram J C where
  obj := obj C
  map := map C
  map_id x := (unitLan C J).map_id ⟨x⟩
  map_comp {x y z p q} hp hq :=
    (unitLan C J).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) ⟨p, hp⟩ ⟨q, hq⟩
  unit := unitIso C
  unit_natural _ _ _ := hom_ext C (fun b f => by
    rw [inclusion_map_assoc]
    exact (inclusion_counit ..).trans (inclusion_counit ..).symm)
  split {x y z p q} _ := split C p q
  natural _ _ _ _ _ hp hq := hom_ext C (fun b f => by
    rw [inclusion_map_assoc, inclusion_split, assoc f, assoc f, hp, hq,
      inclusion_split_assoc, tensorHom_comp_tensorHom, inclusion_map, inclusion_map, assoc, assoc])
  flip _ := hom_ext C (fun b f => by
    rw [inclusion_split, inclusion_split_assoc, BraidedCategory.braiding_naturality,
      leftUnitor_inv_braiding_assoc, unitors_inv_equal])
  cons {_ _ p q} _ eq _ := hom_ext C (fun b f => by
    subst q
    change _ ≫ _ ≫ (counit C ▷ _) = _
    rw [inclusion_split_assoc, tensorHom_comp_whiskerRight, inclusion_counit, comp_id, id_tensorHom,
      ← leftUnitor_inv_naturality])

  coassoc _ _ _ _ hp hq hr := hom_ext C (fun b f => by
    rw [inclusion_split_assoc, tensorHom_comp_whiskerRight_assoc, inclusion_split,
      assoc f, assoc f, hp, hq,
      ← whiskerRight_comp_tensorHom, assoc, associator_naturality,
      ← assoc ((λ_ _).inv ▷ _), ← leftUnitor_tensor_inv,
      leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom,
      inclusion_split_assoc, tensorHom_comp_whiskerLeft, inclusion_split, assoc f, assoc f, hr])

variable {C} (X : SplitDiagram J C)

section
omit [HasColimitsOfSize.{0,0} C]

/-- Nullary operation. -/
def unitLeg {x : J} (b : Nullary J) (f : underlying b ⟶ x) : 𝟙_ C ⟶ X.obj x :=
  (X.unit b.property).inv ≫ X.map (active f)

@[reassoc]
lemma unitLeg_map {x y : J} (b : Nullary J) (f : underlying b ⟶ x)
    {p : x ⟶ y} (hp : Active p) :
    unitLeg X b f ≫ X.map hp = unitLeg X b (f ≫ p) := by
  rw [unitLeg, assoc, ← X.map_comp]
  rfl

lemma unitLeg_unit {x : J} (b : Nullary J) (f : underlying b ⟶ x) (e : IsEmpty (Slot x)) :
    unitLeg X b f ≫ (X.unit e).hom = 𝟙 _ := by
  rw [unitLeg, assoc, X.unit_natural _ b.property, Iso.inv_hom_id]

lemma unitLeg_precomp {x : J} (b b' : Nullary J) (p : underlying b ⟶ underlying b')
    (q : underlying b' ⟶ x) :
    unitLeg X b' q = unitLeg X b (p ≫ q) := by
  have h : unitLeg X b p = (X.unit b'.property).inv := by
    apply (cancel_mono (X.unit b'.property).hom).mp
    rw [unitLeg_unit, Iso.inv_hom_id]
  rw [← unitLeg_map X b p (active q), h]
  rfl

lemma blankCut (b : Nullary J) : Cuts (𝟙 (underlying b)) (𝟙 (underlying b)) :=
  ⟨Projects.id_mem _, Projects.id_mem _, Set.ext
    (fun s => (show IsEmpty (Slot (underlying b)) from b.property).false s |>.elim)⟩

lemma blank_split (b : Nullary J) :
    (X.unit b.property).inv ≫ X.split (blankCut b) =
      (λ_ _).inv ≫ ((X.unit b.property).inv ⊗ₘ (X.unit b.property).inv) := by
  apply (cancel_mono ((X.unit b.property).hom ▷ X.obj (underlying b))).mp
  rw [assoc, X.cons _ rfl, assoc, tensorHom_comp_whiskerRight,
      Iso.inv_hom_id, id_tensorHom, leftUnitor_inv_naturality]

lemma unitLeg_split {x y z : J} (b : Nullary J) (f : underlying b ⟶ x)
    {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    unitLeg X b f ≫ X.split c =
      (λ_ _).inv ≫ (unitLeg X b (f ≫ p) ⊗ₘ unitLeg X b (f ≫ q)) := by
  rw [unitLeg, assoc,
    X.natural (blankCut b) c (active f) (active (f ≫ p))
      (active (f ≫ q)) (id_comp _).symm (id_comp _).symm,
    ← assoc, blank_split, assoc, tensorHom_comp_tensorHom]
  rfl

end

def toApp (x : J) : obj C x ⟶ X.obj x :=
  desc C (unitLeg X) (unitLeg_precomp X)

@[reassoc]
lemma inclusion_toApp {x : J} (b : Nullary J) (f : underlying b ⟶ x) :
    inclusion C b f ≫ toApp X x = unitLeg X b f :=
  inclusion_desc ..

def toDiagram : diagram C J ⟶ X where
  app := toApp X
  natural hp := hom_ext C (fun b f => by
    change _ ≫ map C hp ≫ _ = _
    rw [inclusion_map_assoc, inclusion_toApp, inclusion_toApp_assoc, unitLeg_map])
  unit e := hom_ext C (fun b f => by
    change _ = _ ≫ counit C
    rw [inclusion_toApp_assoc, unitLeg_unit, inclusion_counit])
  split {_ _ _ p q} c := hom_ext C (fun b f => by
    change _ = _ ≫ split C p q ≫ _
    rw [inclusion_toApp_assoc, unitLeg_split, inclusion_split_assoc, tensorHom_comp_tensorHom,
      inclusion_toApp, inclusion_toApp])

omit [HasColimitsOfSize.{0, 0} C] in
lemma unitLeg_hom {X Y : SplitDiagram J C} (g : X ⟶ Y)
    {x : J} (b : Nullary J) (f : underlying b ⟶ x) :
    unitLeg X b f ≫ g.app x = unitLeg Y b f := by
  have h : (X.unit b.property).inv ≫ g.app _ = (Y.unit b.property).inv := by
    apply (cancel_mono (Y.unit b.property).hom).mp
    rw [assoc, g.unit, Iso.inv_hom_id, Iso.inv_hom_id]
  rw [unitLeg, assoc, g.natural, ← assoc, h]
  rfl

lemma unitLeg_inclusion (b : Nullary J) {x : J} (p : underlying b ⟶ x) :
    unitLeg (diagram C J) b p = inclusion C b p := by
  change inclusion C b (𝟙 _) ≫ map C _ = _
  rw [inclusion_map, id_comp]

def isInitial : IsInitial (diagram C J) :=
  IsInitial.ofUniqueHom toDiagram (fun Y f => SplitDiagram.Hom.ext (funext (fun x =>
    hom_ext C (fun b p => by
      erw [← unitLeg_inclusion, unitLeg_hom, unitLeg_hom]))))

instance : HasColimitsOfSize.{0, 0} (SplitDiagram J C) where
  has_colimits_of_shape I {_} := by
    let e := Under.equivalenceOfIsInitial (isInitial (C := C) (J := J))
    have : IsConnected (WithInitial I) :=
      IsConnected.of_constant_of_preserves_morphisms fun _ h a b =>
        (h (initial.to a)).symm.trans (h (initial.to b))
    exact Adjunction.hasColimitsOfShape_of_equivalence e.inverse

end SplitExtension.Initial

namespace SplitDiagram

open ActiveCat SplitExtension.Initial

/-- Blank unit points. -/
def fill (X : SplitDiagram J C) :
    (const (Nullary J)).obj (𝟙_ C) ⟶ includeNullary J ⋙ X.activeCat where
  app b := (X.unit b.property).inv
  naturality b d f := by
    change 𝟙 _ ≫ (X.unit d.property).inv = unitLeg X b f.hom.underlying
    rw [id_comp]
    apply (cancel_mono (X.unit d.property).hom).mp
    rw [unitLeg_unit, Iso.inv_hom_id]

lemma fill_natural {X Y : SplitDiagram J C} (g : X ⟶ Y) :
    X.fill ≫ whiskerLeft (includeNullary J) ((forget J C).map g) = Y.fill := by
  ext b
  change (X.unit b.property).inv ≫ g.app _ = (Y.unit b.property).inv
  apply (cancel_mono (Y.unit b.property).hom).mp
  rw [assoc, g.unit, Iso.inv_hom_id, Iso.inv_hom_id]

variable [HasColimitsOfSize.{0, 0} C]

lemma fillLan {X : SplitDiagram J C} (h : IsInitial X) :
    X.activeCat.IsLeftKanExtension X.fill := by
  have hs : (diagram C J).activeCat.IsLeftKanExtension (diagram C J).fill := by
    have hunit : (diagram C J).fill = (includeNullary J).lanUnit.app (constantUnit C J) := by
      ext b
      exact SplitExtension.PointwiseLan.leg_id (includeNullary J) (constantUnit C J) b
    rw [hunit]
    change ((includeNullary J).lan.obj (constantUnit C J)).IsLeftKanExtension _
    infer_instance
  exact isLeftKanExtension_of_iso (F' := (diagram C J).activeCat)
    ((forget J C).mapIso (isInitial.uniqueUpToIso h))
    _ _ (fill_natural _)

instance fillLan.bot :
    (⊥_ (SplitDiagram J C)).activeCat.IsLeftKanExtension (⊥_ (SplitDiagram J C)).fill :=
  fillLan initialIsInitial

/-- Pointwise cofibrancy of the initial `SplitDiagram`. -/
lemma initial_cofibrant_obj [HasCofFactorization C] [CofibrantUnit C]
    {X : SplitDiagram J C} (h : IsInitial X) (x : J) : Cofibrant (X.obj x) := by
  intro A B p hp
  constructor
  intro _ f _
  have : HasLiftingProperty (initial.to (𝟙_ C)) p :=
    (CofibrantUnit.cofibrant (C := C)) p hp
  have choose (a : 𝟙_ C ⟶ B) : ∃ k : 𝟙_ C ⟶ A, k ≫ p = a :=
    let sq : CommSq (initial.to _) (initial.to _) p a :=
        ⟨initial.hom_ext _ _⟩
    ⟨sq.lift, sq.fac_right⟩
  choose lift hlift using choose
  let e : SplitExtension.Initial.obj C x ≅ X.obj x :=
    ((evaluation (ActiveCat J) C).obj ⟨x⟩).mapIso
      ((forget J C).mapIso (isInitial.uniqueUpToIso h))
  let g := e.hom ≫ f
  let t : SplitExtension.Initial.obj C x ⟶ A :=
    desc C (fun b a => lift (inclusion C b a ≫ g)) (fun b b' a a' => by
      rw [inclusion_precomp C b b'])
  have fac : t ≫ p = g := hom_ext C (fun b a => by
    rw [← assoc]
    unfold t
    rw [inclusion_desc, hlift])
  exact ⟨⟨⟨e.inv ≫ t, initial.hom_ext _ _, by
    rw [assoc, fac]
    exact e.inv_hom_id_assoc _⟩⟩⟩

end SplitDiagram

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe v w u s

namespace SplitExtension
variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
variable {A : Type s} [Category.{w} A]

structure Normalization (R : SplitDiagram J C ⥤ A) where
  unnormalized : A ⥤ Unnormalized J C
  blank_iso {a b : A} (f : a ⟶ b) {x : J} (e : IsEmpty (Slot x)) :
    IsIso ((unnormalized.map f).app x)
  adj (a : A) (X : SplitDiagram J C) :
    (unnormalized.obj a ⟶ (Unnormalized.embed J C).obj X) ≃ (a ⟶ R.obj X)
  adj_left {a b : A} (f : a ⟶ b) {X : SplitDiagram J C} (g : unnormalized.obj b ⟶ (Unnormalized.embed J C).obj X) :
    adj a X (unnormalized.map f ≫ g) = f ≫ adj b X g
  adj_right {X Y : SplitDiagram J C} {a : A}
      (g : unnormalized.obj a ⟶ (Unnormalized.embed J C).obj X) (h : X ⟶ Y) :
    adj a Y (g ≫ (Unnormalized.embed J C).map h) = adj a X g ≫ R.map h

namespace Normalization

variable {R : SplitDiagram J C ⥤ A} (d : Normalization R)
variable [HasColimitsOfSize.{0, 0} C] [HasInitial A]

def initialMap : d.unnormalized.obj (⊥_ A) ⟶ (Unnormalized.embed J C).obj (⊥_ (SplitDiagram J C)) :=
  (d.adj _ _).symm (initial.to _)

/-- Normalization of a raw object. -/
def pushoutObj (a : A) : Unnormalized J C :=
  pushout (d.unnormalized.map (initial.to a)) d.initialMap

def normalizationMap (a : A) : d.unnormalized.obj a ⟶ d.pushoutObj a :=
  pushout.inl _ _

def initialLeg (a : A) : (Unnormalized.embed J C).obj (⊥_ (SplitDiagram J C)) ⟶ d.pushoutObj a :=
  pushout.inr _ _

lemma square (a : A) :
    IsPushout (d.unnormalized.map (initial.to a)) d.initialMap (d.normalizationMap a)
      (d.initialLeg a) :=
  IsPushout.of_hasPushout _ _

lemma normalized (a : A) {x : J} (e : IsEmpty (Slot x)) :
    IsIso ((d.pushoutObj a).unit e) := by
  have : IsIso ((d.initialLeg a).app x) :=
    ((d.square a).map (Unnormalized.eval x)).isIso_inr_of_isIso (d.blank_iso _ e)
  have : IsIso ((d.initialLeg a).app x ≫ (d.pushoutObj a).unit e) := by
    rw [(d.initialLeg a).unit]
    change IsIso ((⊥_ (SplitDiagram J C)).unit e).hom
    infer_instance
  exact IsIso.of_isIso_comp_left ((d.initialLeg a).app x) _

def leftAdjointObj (a : A) : SplitDiagram J C :=
  (d.pushoutObj a).recover (d.normalized a)

def lift {a : A} {X : SplitDiagram J C} (g : d.unnormalized.obj a ⟶
      (Unnormalized.embed J C).obj X) :
    d.leftAdjointObj a ⟶ X :=
  (Unnormalized.fullyFaithful J C).preimage <|
    pushout.desc g ((Unnormalized.embed J C).map (initial.to X))
      ((d.adj _ X).injective (initial.hom_ext _ _))

@[reassoc]
lemma normalizationMap_lift {a : A} {X : SplitDiagram J C} (g : d.unnormalized.obj a ⟶
      (Unnormalized.embed J C).obj X) :
    d.normalizationMap a ≫ (Unnormalized.embed J C).map (d.lift g) = g := by
  rw [lift, FullyFaithful.map_preimage]
  exact pushout.inl_desc ..

lemma leftAdjoint_ext {a : A} {X : SplitDiagram J C} (f g : d.leftAdjointObj a ⟶ X)
    (h : d.normalizationMap a ≫ (Unnormalized.embed J C).map f = d.normalizationMap a ≫
        (Unnormalized.embed J C).map g) : f = g := by
  apply (Unnormalized.embed J C).map_injective
  refine (d.square a).hom_ext h ?_
  let p : (⊥_ (SplitDiagram J C)) ⟶ d.leftAdjointObj a :=
    (Unnormalized.fullyFaithful J C).preimage (d.initialLeg a)
  exact congrArg ((Unnormalized.embed J C).map) (initial.hom_ext (p ≫ f) (p ≫ g))

def liftEquiv (a : A) (X : SplitDiagram J C) :
    (d.leftAdjointObj a ⟶ X) ≃ (d.unnormalized.obj a ⟶ (Unnormalized.embed J C).obj X) where
  toFun f := d.normalizationMap a ≫ (Unnormalized.embed J C).map f
  invFun g := d.lift g
  left_inv _ := d.leftAdjoint_ext _ _ (d.normalizationMap_lift _)
  right_inv := d.normalizationMap_lift

def homEquiv (a : A) (X : SplitDiagram J C) :
    (d.leftAdjointObj a ⟶ X) ≃ (a ⟶ R.obj X) :=
  (d.liftEquiv a X).trans (d.adj a X)

lemma homEquiv_natural (a : A) (X Y : SplitDiagram J C) (g : X ⟶ Y) (f : d.leftAdjointObj a ⟶ X) :
    d.homEquiv a Y (f ≫ g) = d.homEquiv a X f ≫ R.map g := by
  change d.adj a Y (_ ≫ (Unnormalized.embed J C).map (f ≫ g)) = _
  rw [map_comp, ← assoc, d.adj_right]
  rfl

def leftAdjoint : A ⥤ SplitDiagram J C :=
  Adjunction.leftAdjointOfEquiv d.homEquiv d.homEquiv_natural

def adjunction : d.leftAdjoint ⊣ R :=
  Adjunction.adjunctionOfEquivLeft d.homEquiv d.homEquiv_natural

lemma adjunction_unit (a : A) :
    d.adjunction.unit.app a = d.adj a (d.leftAdjoint.obj a) (d.normalizationMap a) := by
  change d.adj a (d.leftAdjointObj a) (_ ≫ (Unnormalized.embed J C).map (𝟙 _)) = _
  erw [(Unnormalized.embed J C).map_id, comp_id]
  rfl

lemma normalizationMap_natural {a b : A} (f : a ⟶ b) :
    d.unnormalized.map f ≫ d.normalizationMap b = d.normalizationMap a ≫
      (Unnormalized.embed J C).map (d.leftAdjoint.map f) := by
  apply (d.adj a (d.leftAdjoint.obj b)).injective
  erw [d.adj_left, d.adj_right (X := d.leftAdjoint.obj a), ← d.adjunction_unit, ← d.adjunction_unit]
  exact d.adjunction.unit.naturality f

lemma initialLeg_natural {a b : A} (f : a ⟶ b) :
    d.initialLeg a ≫ (Unnormalized.embed J C).map (d.leftAdjoint.map f) = d.initialLeg b := by
  let t (a : A) : (⊥_ (SplitDiagram J C)) ⟶ d.leftAdjoint.obj a :=
    (Unnormalized.fullyFaithful J C).preimage (d.initialLeg a)
  exact congrArg ((Unnormalized.embed J C).map) (initial.hom_ext (t a ≫ d.leftAdjoint.map f) (t b))

lemma push {a b : A} (f : a ⟶ b) :
    IsPushout (d.unnormalized.map f) (d.normalizationMap a) (d.normalizationMap b)
      ((Unnormalized.embed J C).map (d.leftAdjoint.map f)) := by
  apply IsPushout.of_left _ (d.normalizationMap_natural f) (d.square a)
  rw [← d.unnormalized.map_comp, initial.to_comp, d.initialLeg_natural]
  exact d.square b

end Normalization

namespace Coproduct

variable [HasColimitsOfSize.{0, 0} A] {I : Type} (X : I → A)

abbrev span :=
  WidePushoutShape.wideSpan (⊥_ A) X (fun _ => initial.to _)

def cone : Cocone (span X) where
  pt := ∐ X
  ι := {
    app := fun
      | none => initial.to _
      | some i => Sigma.ι X i
    naturality := by
      intro i j f
      change WidePushoutShape.Hom i j at f
      cases f with
      | id i =>
        change (span X).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
        rw [(span X).map_id]
        exact (id_comp _).trans (comp_id _).symm
      | init => exact initial.hom_ext _ _
  }

def isColimit : IsColimit (cone X) where
  desc T := Sigma.desc (fun i => T.ι.app (some i))
  fac T i := by
    cases i with
    | none => exact initial.hom_ext _ _
    | some i => exact Sigma.ι_comp_desc (f := X) (fun i => T.ι.app (some i)) i
  uniq T f hf := Sigma.hom_ext _ _ (fun i =>
    (hf (some i)).trans (Sigma.ι_comp_desc (f := X) (fun i => T.ι.app (some i)) i).symm)

variable {D : Type u} [Category.{v} D] [HasColimitsOfSize.{0, 0} D]
  (F : A ⥤ D)
  [PreservesColimitsOfShape (WidePushoutShape I) F]

lemma initial_square :
    IsPushout (Limits.Sigma.map (fun i => F.map (initial.to (X i))))
      (Sigma.desc (fun _ : I => 𝟙 _))
      (sigmaComparison F X)
      (F.map (initial.to (∐ X))) := by
  let h := isColimitOfPreserves F (isColimit X)
  apply IsPushout.mk'
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_map_assoc, ι_comp_sigmaComparison,
      ← F.map_comp, initial.to_comp, Sigma.ι_comp_desc_assoc, id_comp]
  · intro T f g hfg hbot
    apply h.hom_ext
    intro i
    cases i with
    | none => exact hbot
    | some i =>
        change F.map (Sigma.ι X i) ≫ f = F.map (Sigma.ι X i) ≫ g
        rw [← ι_comp_sigmaComparison, assoc, assoc, hfg]

  · intro T f g hfg
    let outs : Cocone (span X ⋙ F) :=
      { pt := T
        ι := {
          app := fun
            | none => g
            | some i => Sigma.ι (fun i => F.obj (X i)) i ≫ f
          naturality := by
            intro i j p
            change WidePushoutShape.Hom i j at p
            cases p with
            | id i =>
              change (span X ⋙ F).map (𝟙 _) ≫ _ = _ ≫ 𝟙 _
              rw [(span X ⋙ F).map_id]
              exact (id_comp _).trans (comp_id _).symm
            | init j =>
              have h' := congrArg (fun t => Sigma.ι _ j ≫ t) hfg
              rw [Sigma.ι_map_assoc, Sigma.ι_comp_desc_assoc, id_comp] at h'
              exact h'.trans (comp_id _).symm
        }
      }
    refine ⟨h.desc outs, ?_, h.fac outs none⟩
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison_assoc]
    exact h.fac outs (some i)

lemma square {X Y : I → A} (f : ∀ i, X i ⟶ Y i) :
    IsPushout (Limits.Sigma.map (fun i => F.map (f i)))
      (sigmaComparison F X)
      (sigmaComparison F Y)
      (F.map (Limits.Sigma.map f)) := by
  refine IsPushout.of_left ?_ ?_ (initial_square X F)
  · have h :
        Limits.Sigma.map (fun i => F.map (initial.to (X i))) ≫
          Limits.Sigma.map (fun i => F.map (f i)) =
        Limits.Sigma.map (fun i => F.map (initial.to (Y i))) := by
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_map_assoc, Sigma.ι_map, Sigma.ι_map, ← assoc, ← F.map_comp, initial.to_comp]
    rw [h, ← F.map_comp, initial.to_comp]
    exact initial_square Y F
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_map_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
      ← F.map_comp, ← F.map_comp, Sigma.ι_map]

end Coproduct

end SplitExtension

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe v w u s

variable {J : Type} [SmallCategory J] [HasProjections J]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type s} [Category.{w} D] [MonoidalCategory D] [SymmetricCategory D]
  {L : C ⥤ D} {R : D ⥤ C} [R.Braided] (adj : L ⊣ R)

namespace SplitExtension.Unnormalized.OplaxAdjunction

open LaxMonoidal OplaxMonoidal

variable [L.OplaxMonoidal] [adj.IsMonoidal]
include adj

theorem preservesBraiding : PreservesBraiding L := by
  intro x y
  apply (adj.homEquiv (x ⊗ y) (L.obj y ⊗ L.obj x)).injective
  erw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    adj.homEquiv_apply, adj.homEquiv_apply,
    adj.unit_app_tensor_comp_map_δ, adj.unit_app_tensor_comp_map_δ,
    assoc, LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc]
  rfl

variable (J)

def adjunction :
    post J L (OplaxAdjunction.preservesBraiding adj) ⊣ post J R
      (Unnormalized.preservesBraiding R) where
  unit := {
    app := fun X => {
      app := fun x => adj.unit.app (X.obj x)
      natural := fun hf => adj.unit.naturality (X.map hf)
      unit := fun e => by
        change _ ≫ R.map (L.map (X.unit e) ≫ η L) ≫ η R = _
        erw [R.map_comp_assoc, adj.unit_naturality_assoc,
          adj.unit_app_unit_comp_map_η_assoc, Monoidal.ε_η, comp_id]
        rfl
      split := fun c => by
        change _ ≫ R.map (L.map (X.split c) ≫ δ L _ _) ≫ δ R _ _ = _
        erw [R.map_comp_assoc, adj.unit_naturality_assoc,
          adj.unit_app_tensor_comp_map_δ_assoc, Monoidal.μ_δ, comp_id]
        rfl
    }
    naturality := fun _ _ f => ext (fun x => adj.unit.naturality (f.app x))
  }
  counit := {
    app := fun Y => {
      app := fun y => adj.counit.app (Y.obj y)
      natural := fun hf => adj.counit.naturality (Y.map hf)
      unit := fun e => by
        change _ ≫ Y.unit e = L.map (R.map (Y.unit e) ≫ η R) ≫ η L
        erw [← adj.map_ε_comp_counit_app_unit, ← L.map_comp_assoc, assoc,
          Monoidal.η_ε, comp_id, adj.counit_naturality]

      split := fun c => by
        change _ ≫ Y.split c = (L.map (R.map (Y.split c) ≫ δ R _ _) ≫ δ L _ _) ≫ _
        erw [assoc, ← adj.map_μ_comp_counit_app_tensor, ← L.map_comp_assoc, assoc,
          Monoidal.δ_μ, comp_id, adj.counit_naturality]
    }
    naturality := fun _ _ f => ext (fun y => adj.counit.naturality (f.app y))
  }
  left_triangle_components X := ext (fun x => adj.left_triangle_components (X.obj x))
  right_triangle_components Y := ext (fun y => adj.right_triangle_components (Y.obj y))

def normalization : Normalization (SplitDiagram.post J R) where
  unnormalized := embed J C ⋙ post J L (OplaxAdjunction.preservesBraiding adj)
  blank_iso := by
    intro X Y g x e
    have : IsIso (g.app x) := by
      have : IsIso (g.app x ≫ (Y.unit e).hom) := by rw [g.unit]; infer_instance
      exact IsIso.of_isIso_comp_right _ (Y.unit e).hom
    change IsIso (L.map (g.app x)); infer_instance
  adj X Y :=
    ((adjunction J adj).homEquiv (embedObj X) (embedObj Y)).trans
      ((fullyFaithful J C).homEquiv (X := X) (Y := (SplitDiagram.post J R).obj Y)).symm
  adj_left f _ g := (embed J C).map_injective
    ((adjunction J adj).homEquiv_naturality_left ((embed J C).map f) g)
  adj_right g h := (embed J C).map_injective
    ((adjunction J adj).homEquiv_naturality_right g ((embed J D).map h))

end SplitExtension.Unnormalized.OplaxAdjunction

namespace SplitDiagram
open SplitExtension

variable (J)

def postAdjunction : Normalization (post J R) :=
  letI := adj.leftAdjointOplaxMonoidal
  Unnormalized.OplaxAdjunction.normalization J adj

variable [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]

def leftPost : SplitDiagram J C ⥤ SplitDiagram J D :=
  (postAdjunction J adj).leftAdjoint

def leftPostAdj : leftPost J adj ⊣ post J R :=
  (postAdjunction J adj).adjunction

instance : (leftPost J adj).IsLeftAdjoint := (leftPostAdj J adj).isLeftAdjoint

def normalizeMap :
    forget J C ⋙ (whiskeringRight (ActiveCat J) C D).obj L ⟶
      leftPost J adj ⋙ forget J D where
  app X := (Unnormalized.forget J D).map ((postAdjunction J adj).normalizationMap X)
  naturality _ _ f := by
    have e :=
      congrArg ((Unnormalized.forget J D).map) ((postAdjunction J adj).normalizationMap_natural f)
    rw [(Unnormalized.forget J D).map_comp, (Unnormalized.forget J D).map_comp] at e
    exact e

variable {J}

theorem normalizeMap_unit (X : SplitDiagram J C) :
    whiskerLeft X.activeCat adj.unit ≫ whiskerRight ((normalizeMap J adj).app X) R =
    (forget J C).map ((leftPostAdj J adj).unit.app X) := by
  rw [leftPostAdj, Normalization.adjunction_unit]
  rfl

theorem normalizeMap_push {X Y : SplitDiagram J C} (f : X ⟶ Y) :
    IsPushout (whiskerRight ((forget J C).map f) L)
      ((normalizeMap J adj).app X) ((normalizeMap J adj).app Y)
      ((forget J D).map ((leftPost J adj).map f)) :=
  ((postAdjunction J adj).push f).map (Unnormalized.forget J D)

end SplitDiagram

end

end OAI.CategoryTheory.DG
