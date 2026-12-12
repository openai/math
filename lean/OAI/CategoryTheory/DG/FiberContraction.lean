import OAI.CategoryTheory.DG.OrderedContexts
import OAI.CategoryTheory.DG.PrismReflection
import OAI.CategoryTheory.DG.SplitPrismAction

/-!
Contractions in the fibers of a change of indexed categories imply full faithfulness on weights.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

open OAI.Topology.Prism Function Opposite

variable {X Y : Topology.Prismᵒᵖ ⥤ Type}

structure FiberContraction (f : X ⟶ Y) where
  surj (p) : Surjective (f.app p)
  homotopy {p} (x : X.obj p) (s : p.unop ⟶ interval) : X.obj p
  pull {p q} (g : p ⟶ q) (x : X.obj p) (s) :
    X.map g (homotopy x s) = homotopy (X.map g x) (g.unop ≫ s)
  image {p} (x : X.obj p) (s) : f.app p (homotopy x s) = f.app p x
  zero {p} (x : X.obj p) : homotopy x (const _ 0) = x
  one {p} (x y : X.obj p) : f.app p x = f.app p y →
    homotopy x (const _ 1) = homotopy y (const _ 1)

namespace FiberContraction
variable {f : X ⟶ Y} (a : FiberContraction f)

def choose {p} (y : Y.obj p) : X.obj p :=
  a.homotopy (Classical.choose (a.surj p y)) (const _ 1)

lemma choose_image {p} (y : Y.obj p) : f.app p (a.choose y) = y :=
  (a.image ..).trans (Classical.choose_spec (a.surj p _))

lemma choose_src {p} (x : X.obj p) :
    a.choose (f.app p x) = a.homotopy x (const _ 1) :=
  a.one _ _ (Classical.choose_spec (a.surj p _))

/-- A strict section. -/
def sectionMap : Y ⟶ X where
  app _ := ↾a.choose
  naturality p q g := by
    ext y
    obtain ⟨x, rfl⟩ := a.surj p y
    change a.choose (Y.map g (f.app p x)) = X.map g (a.choose _)
    rw [← f.naturality_apply, a.choose_src, a.choose_src, a.pull]
    rfl

lemma sectionMap_section : a.sectionMap ≫ f = 𝟙 _ := by
  ext p y; exact a.choose_image y

/-- Cylinder thickening on elements. -/
def cylinder : X.Elements ⥤ X.Elements where
  obj x := X.elementsMk (op (x.1.unop.prod interval))
    (a.homotopy (X.map (fst _ _).op x.2) (snd _ _))
  map {x y} g := ⟨(prodMap g.1.unop (𝟙 _)).op, by
    change X.map _ (a.homotopy (X.map _ x.2) _) = a.homotopy (X.map _ y.2) _
    rw [a.pull, ← X.map_comp_apply]
    conv_rhs => rw [← g.2, ← X.map_comp_apply]
    rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def toward_zero : a.cylinder ⟶ 𝟭 _ where
  app x := ⟨(onLeft _ (0 : interval)).op, by
    change X.map _ (a.homotopy (X.map _ x.2) _) = x.2
    rw [a.pull, ← X.map_comp_apply]
    exact (a.zero _).trans (X.map_id_apply ..)⟩
  naturality _ _ _ := rfl

def toward_one : a.cylinder ⟶ f.mapElements ⋙ a.sectionMap.mapElements where
  app x := ⟨(onLeft _ (1 : interval)).op, by
    change X.map _ (a.homotopy (X.map _ x.2) _) = a.choose (f.app _ x.2)
    rw [a.pull, ← X.map_comp_apply, a.choose_src]
    exact congrArg (fun z => a.homotopy z (const _ 1)) (X.map_id_apply ..)⟩
  naturality _ _ _ := rfl

include a in
lemma resolves : Resolves f := by
  apply (resolves_iff f).mpr
  apply weakEq_nerveMap_zigzag _ a.sectionMap.mapElements
  · exact .trans (.symm (.of_hom a.toward_one)) (.of_hom a.toward_zero)
  · change Zigzag (a.sectionMap ≫ f).mapElements _
    rw [a.sectionMap_section]
    exact .of_hom (𝟙 _)

end FiberContraction

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

open OAI.Topology.Prism Function

section
variable {J K : Type} [SmallCategory J] [SmallCategory K] [HasProjections J] [HasProjections K]
  {m : SplitPrismAction J} {F : J ⥤ K}

def FiberContraction.activeCat (h : PreservesSlots F) {x y : ActiveCat J}
    (a : FiberContraction (m.toPrismAction.compareWeight F x.underlying y.underlying)) :
    FiberContraction (m.activeCat.compareWeight h.toPreservesCuts.activeCat x y) where
  surj p g := by
    obtain ⟨f, e⟩ := a.surj p g.underlying
    change F.map f = g.underlying at e
    refine ⟨⟨f, ?_⟩, ActiveCat.Hom.ext e⟩
    have b : Active (F.map f) := e.symm ▸ g.active
    exact fun i => (h.mem_live_map f i).mp (b _)
  homotopy {p} f t := ⟨a.homotopy f.underlying t, by
    have e : F.map (a.homotopy f.underlying t) = F.map f.underlying := a.image f.underlying t
    have b : Active (F.map (a.homotopy f.underlying t)) := e.symm ▸ h.active f.active
    exact fun i => (h.mem_live_map _ i).mp (b _)⟩
  pull g f t := ActiveCat.Hom.ext (a.pull g f.underlying t)
  image f t := ActiveCat.Hom.ext (a.image f.underlying t)
  zero f := ActiveCat.Hom.ext (a.zero f.underlying)
  one f g e := ActiveCat.Hom.ext (a.one f.underlying g.underlying (congrArg ActiveCat.Hom.underlying e))

end

variable {B D : Topology.Prismᵒᵖ → Type}
  [∀ p, SmallCategory (B p)] [∀ p, SmallCategory (D p)]
  {s : IndexedCat B} {t : IndexedCat D}

/-- Fiberwise homotopy contraction on arrows. -/
structure FiberHomotopy (c : s.Change t (𝟭 _)) where
  surj (p) {x y : B p} : Surjective ((c.fiberMap p).map (X := x) (Y := y))
  homotopy {p} {x y : B p} (f : x ⟶ y) (l : p.unop ⟶ interval) : x ⟶ y
  pull {p q} (g : p ⟶ q) {x y : B p} (f : x ⟶ y) (l) :
    (s.act g).map (homotopy f l) = homotopy ((s.act g).map f) (g.unop ≫ l)
  image {p} {x y : B p} (f : x ⟶ y) (l) :
    (c.fiberMap p).map (homotopy f l) = (c.fiberMap p).map f
  zero {p} {x y : B p} (f : x ⟶ y) : homotopy f (const _ 0) = f
  one {p} {x y : B p} (f g : x ⟶ y) :
    (c.fiberMap p).map f = (c.fiberMap p).map g →
    homotopy f (const _ 1) = homotopy g (const _ 1)

open Grothendieck

def Grothendieck.IsCanonicalLift {x y : Grothendieck s} (g : x ⟶ y) :=
  ∃ h, g.fiber = eqToHom h

lemma Grothendieck.isCanonicalLift_rays_map (y : Grothendieck s) {p q} (g : p ⟶ q) :
    IsCanonicalLift (((prismAction s).rays y).map g) := by
  change IsCanonicalLift ((prismAction s).action.map (CategoryTheory.Prod.mkHom (𝟙 y) g))
  rw [prismAction_map]
  unfold IsCanonicalLift
  simp [Grothendieck.square, eqToHom_map]

  exact (congrArg (fun F => F.obj y.fiber)
    (s.comp_act (fst _ p.unop).op (prodMap (𝟙 _) g.unop).op)).symm

namespace FiberHomotopy
variable {c : s.Change t (𝟭 _)} (a : FiberHomotopy c)
  {x y z : Grothendieck s}

include a in
lemma full : c.totalMap.Full := by
  constructor
  rintro x y ⟨f, g⟩
  obtain ⟨w, e⟩ := a.surj y.base (eqToHom (c.agree f x.fiber).symm ≫ g)
  refine ⟨⟨f, w⟩, Grothendieck.ext rfl ?_⟩
  simp [e]

def totalHomotopy (f : x ⟶ y) (l : y.base.unop ⟶ interval) : x ⟶ y :=
  ⟨f.base, a.homotopy f.fiber l⟩

lemma totalHomotopy_image (f : x ⟶ y) (l) :
    c.totalMap.map (a.totalHomotopy f l) = c.totalMap.map f := by
  refine Grothendieck.ext rfl ?_
  simp [totalHomotopy, a.image]

lemma totalHomotopy_zero (f : x ⟶ y) : a.totalHomotopy f (const _ 0) = f :=
  Grothendieck.ext rfl (by simp [totalHomotopy, a.zero])

lemma totalHomotopy_one (f g : x ⟶ y) (e : c.totalMap.map f = c.totalMap.map g) :
    a.totalHomotopy f (const _ 1) = a.totalHomotopy g (const _ 1) := by
  obtain ⟨f, p⟩ := f
  obtain ⟨g, q⟩ := g
  have eg : f = g := congrArg Grothendieck.Hom.base e
  subst g
  have ep := Grothendieck.fiber_of_eq e
  simp at ep
  refine Grothendieck.ext rfl ?_
  simp only [totalHomotopy, eqToHom_refl]
  rw [Category.id_comp]
  exact a.one p q ((cancel_epi _).mp ep)

lemma cast_homotopy {p} {x x' y y' : B p} (hx : x' = x) (hy : y = y')
    (f : x ⟶ y) (l) :
    a.homotopy (eqToHom hx ≫ f ≫ eqToHom hy) l = eqToHom hx ≫ a.homotopy f l ≫ eqToHom hy := by
  subst x' y'
  simp

lemma totalHomotopy_isCanonicalLift (f : x ⟶ y) (g : y ⟶ z) (h : IsCanonicalLift g) (l) :
    a.totalHomotopy f l ≫ g = a.totalHomotopy (f ≫ g) (g.base.unop ≫ l) := by
  obtain ⟨_, e⟩ := h
  exact Grothendieck.ext rfl (by simp [totalHomotopy, e, a.pull, a.cast_homotopy])

def fiberContraction (x y : Grothendieck s) :
    FiberContraction ((prismAction s).compareWeight c.totalMap x y) where
  surj _ := a.full.map_surjective
  homotopy f l := a.totalHomotopy f (snd _ _ ≫ l)
  pull g f _ := a.totalHomotopy_isCanonicalLift f _ (isCanonicalLift_rays_map y g) _
  image f _ := a.totalHomotopy_image f _
  zero f := a.totalHomotopy_zero f
  one f g := a.totalHomotopy_one f g

include a

lemma fullyFaithfulWeights : (prismAction s).WeightFF c.totalMap :=
  fun x y => (a.fiberContraction x y).resolves

lemma fullyFaithfulWeights_activeCat [∀ i, HasProjections (B i)] [∀ i, HasProjections (D i)]
    [s.StrictTransport] [t.StrictTransport]
    (h : PreservesSlots c.totalMap) :
    (splitPrismAction s).activeCat.WeightFF h.toPreservesCuts.activeCat :=
  fun x y => (FiberContraction.activeCat h (a.fiberContraction x.underlying y.underlying)).resolves

end FiberHomotopy

end

end OAI.CategoryTheory.DG

/-! `TermContraction` test gives full faithfulness on weights. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

open SubstitutionSystem Function InputOrder Grothendieck

section
variable {C D : Type} [SubstitutionSystem.{0} C] [SubstitutionSystem.{0} D] {v : C → D}

lemma SubstitutionMap.raw_surj (r : SubstitutionMap v) (h : Surjective v) :
    Surjective r.raw.obj := by
  rintro ⟨n, x⟩
  choose y hy using fun i => h (x i)
  exact ⟨⟨n, y⟩, congrArg (TermContext.mk n) (funext hy)⟩

lemma SubstitutionMap.raw_full (r : SubstitutionMap v)
    (h : ∀ x c, Surjective fun t : Term x c => r.term t) :
    r.raw.Full := by
  constructor
  intro x y f
  choose t ht using fun i : y.Pos => h x (y.color i) (f.term i)
  refine ⟨⟨t, ?_⟩, TermContext.Hom.ext (funext ht)⟩
  simp_rw [← r.support, ht]
  exact f.apart

lemma SubstitutionMap.PreservesOrder.sees [InputOrder C] [InputOrder D] {r : SubstitutionMap v}
    (h : r.PreservesOrder)
    {x y : TermContext C} {f : x ⟶ y} (a : Ordered (r.raw.map f)) : Ordered f where
  localOrder i := by
    rw [← h (f.term i)]
    exact a.localOrder i
  across {i j} e := by
    rw [← r.support (f.term i), ← r.support (f.term j)]
    exact a.across e

end

variable {C D : Topology.Prismᵒᵖ → Type}
  [∀ p, SubstitutionSystem.{0} (C p)] [∀ p, SubstitutionSystem.{0} (D p)] [IndexedSubstitution C]
    [IndexedSubstitution D]
  {d : IndexedSubstitution.Map C D (𝟭 _)}

namespace TermContraction
variable (a : TermContraction d)
include a

lemma used_homotopy {p} {x : TermContext (C p)} {c} (t : Term x c) (l) :
    used (a.homotopy t l) = used t := by
  rw [← (d.map p).support, a.image, (d.map p).support]

def fiberHomotopy : FiberHomotopy d.change where
  surj p := ((d.map p).raw_full (a.terms p)).map_surjective
  homotopy f l := ⟨fun i => a.homotopy (f.term i) l, by simpa [a.used_homotopy] using f.apart⟩
  pull g _ _ f l := TermContext.Hom.ext (funext fun i => a.pull g (f.term i) l)
  image f l := TermContext.Hom.ext (funext fun i => a.image (f.term i) l)
  zero f := TermContext.Hom.ext (funext fun i => a.zero (f.term i))
  one f g e := TermContext.Hom.ext (funext fun i =>
    a.one (f.term i) (g.term i) (congrArg (fun t => t.term i) e))

lemma surj : Surjective d.totalMap.obj := by
  rintro ⟨p, y⟩
  obtain ⟨x, rfl⟩ := (d.map p).raw_surj (a.colors p) y
  exact ⟨⟨p, x⟩, rfl⟩

lemma fullyFaithfulWeights : (prismAction (IndexedSubstitution.indexedCat C)).WeightFF d.totalMap :=
  a.fiberHomotopy.fullyFaithfulWeights

lemma fullyFaithfulWeights_activeCat :
    (splitPrismAction (IndexedSubstitution.indexedCat C)).activeCat.WeightFF
      d.strictOnSlots.preservesSlots.toPreservesCuts.activeCat :=
  a.fiberHomotopy.fullyFaithfulWeights_activeCat d.strictOnSlots.preservesSlots

variable [∀ p, InputOrder (C p)] [∀ p, InputOrder (D p)] [OrderPreservingFamily C]
  [OrderPreservingFamily D]
  (k : ∀ p, (d.map p).PreservesOrder)
open ProjectionSubcategory

def fiberHomotopy_ordered : FiberHomotopy (d.orderedChange k) where
  surj p := by
    intro x y g
    obtain ⟨f, hf⟩ := a.fiberHomotopy.surj p g.hom
    exact ⟨⟨f, SubstitutionMap.PreservesOrder.sees (k p) (hf.symm ▸ g.permit)⟩, Mor.ext hf⟩
  homotopy {p} _ _ f l := ⟨a.fiberHomotopy.homotopy f.hom l, SubstitutionMap.PreservesOrder.sees (k p) (by
    change Ordered ((d.change.fiberMap p).map _)
    rw [a.fiberHomotopy.image]
    exact (SubstitutionMap.PreservesOrder.maps (k p)).arrow f.permit)⟩
  pull g _ _ f l := Mor.ext (a.fiberHomotopy.pull g f.hom l)
  image f l := Mor.ext (a.fiberHomotopy.image f.hom l)
  zero f := Mor.ext (a.fiberHomotopy.zero f.hom)
  one f g e := Mor.ext (a.fiberHomotopy.one f.hom g.hom (congrArg Mor.hom e))

lemma surj_ordered : Surjective (d.orderedTotalMap k).obj := by
  rintro ⟨p, ⟨y, _⟩⟩
  obtain ⟨x, rfl⟩ := (d.map p).raw_surj (a.colors p) y
  exact ⟨⟨p, ⟨x, trivial⟩⟩, rfl⟩

lemma fullyFaithfulWeights_ordered :
    (prismAction (preservesOrderedContexts C).restriction).WeightFF (d.orderedTotalMap k) :=
  (a.fiberHomotopy_ordered k).fullyFaithfulWeights

lemma fullyFaithfulWeights_ordered_activeCat :
    (splitPrismAction (preservesOrderedContexts C).restriction).activeCat.WeightFF
      (d.orderedStrictOnSlots k).preservesSlots.toPreservesCuts.activeCat :=
  (a.fiberHomotopy_ordered k).fullyFaithfulWeights_activeCat
    (d.orderedStrictOnSlots k).preservesSlots

end TermContraction

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

open Grothendieck OAI.Topology.Prism Function
namespace ConstantIndex
variable (J : Type) [SmallCategory J]

lemma surj : Surjective (drop Topology.Prismᵒᵖ J).obj :=
  fun x => ⟨⟨Opposite.op unit, x⟩, rfl⟩

abbrev base := indexedCat Topology.Prismᵒᵖ

lemma commutes :
    (prismAction (base J)).Commutes (PrismAction.trivialAction J) (drop Topology.Prismᵒᵖ J) :=
  ⟨Iso.refl _, fun _ _ => comp_id _⟩

variable {J} {x y : Grothendieck (base J)}

lemma ext {f g : x ⟶ y} (b : f.base = g.base) (e : f.fiber = g.fiber) :
    f = g :=
  Grothendieck.ext b (e.trans (Category.id_comp g.fiber).symm)

private def center (p q : Topology.Prismᵒᵖ) : q.unop ⟶ p.unop :=
  const _ (point _)

def fiberContraction (x y : Grothendieck (base J)) :
    FiberContraction ((prismAction (base J)).compareWeight (drop Topology.Prismᵒᵖ J) x y) where
  surj _ g := ⟨⟨(center ..).op, g⟩, rfl⟩
  homotopy f s := ⟨(interpolationMap f.base.unop (center ..) (snd _ _ ≫ s)).op, f.fiber⟩
  pull _ _ _ := rfl
  image _ _ := rfl
  zero _ := ConstantIndex.ext (Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => interpolation_zero ..)) rfl
  one _ _ e := ConstantIndex.ext (Quiver.Hom.unop_inj
    (Topology.Prism.ext fun _ => (interpolation_one ..).trans (interpolation_one ..).symm)) e

variable (J)

lemma fullyFaithfulWeights : (prismAction (base J)).WeightFF (drop Topology.Prismᵒᵖ J) :=
  fun x y => (fiberContraction x y).resolves

lemma fullyFaithfulWeights_activeCat [HasProjections J] :
    (splitPrismAction (base J)).activeCat.WeightFF (strictOnSlots Topology.Prismᵒᵖ
        J).preservesSlots.toPreservesCuts.activeCat :=
  fun _ _ => (FiberContraction.activeCat (strictOnSlots Topology.Prismᵒᵖ J).preservesSlots
      (fiberContraction _ _)).resolves

end ConstantIndex

end

end OAI.CategoryTheory.DG
