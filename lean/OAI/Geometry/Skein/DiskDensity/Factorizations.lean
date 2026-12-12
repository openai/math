import OAI.Geometry.Skein.DiskDensity.NerveCriterion
import OAI.Geometry.Skein.DiskDensity.Resolution
import OAI.Geometry.Skein.SpatialAlgebra.OpenImageFactorization
import OAI.Topology.PrismDescent.Products
import OAI.Topology.PrismDescent.Refinement

/-!
Layouts and their refinements present the category of disk factorizations of a marked operation.
-/

/-! ## Vertical test for disk density -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

open _root_.CategoryTheory.Functor OAI.Topology.PrismDescent

variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

variable {p q : Topology.Prismᵒᵖ}

/-- Vertical arrows. -/
abbrev ActiveMap (a b : slotContext h Y p) :=
  {g : a ⟶ b // Active g}

abbrev ActiveMap.envelopeMap {a b : slotContext h Y p} (f : ActiveMap a b) :
    assembled a ⟶ assembled b :=
  ⟨⟨𝟙 p, f.val⟩, f.prop⟩

lemma ActiveMap.envelopeMap_inj {a b : slotContext h Y p} {f g : ActiveMap a b}
    (e : f.envelopeMap = g.envelopeMap) : f = g :=
  Subtype.ext (eq_of_heq (Grothendieck.Hom.mk.inj (congrArg ActiveCat.Hom.underlying e)).2)

lemma activeMap_of {a b : slotContext h Y p} (f : assembled a ⟶ assembled b)
    (hf : f.underlying.base = 𝟙 p) : ∃ g : ActiveMap a b, g.envelopeMap = f := by
  obtain ⟨⟨r, g⟩, hg⟩ := f
  change r = _ at hf
  subst r
  exact ⟨⟨g, hg⟩, rfl⟩

abbrev ActiveMap.andThen {a b c : slotContext h Y p}
    (f : ActiveMap a b) (g : ActiveMap b c) : ActiveMap a c :=
  ⟨f.val ≫ g.val, f.prop.comp g.prop⟩

lemma envelopeMap_comp {a b c : slotContext h Y p} (f : ActiveMap a b) (g : ActiveMap b c) :
    f.envelopeMap ≫ g.envelopeMap = (f.andThen g).envelopeMap :=
  ActiveCat.Hom.ext (((Grothendieck.fiberInclusion (contextDiagram h Y) p).map_comp f.val
        g.val).symm)

variable (d : D → I) (x : PointContext h Y) (b : StageEnvelope h)

abbrev mapSlotContext (y : slotContext h (Y ∘ d) p) : slotContext h Y p :=
  imageContext d (assembled y)

abbrev across {y z : slotContext h (Y ∘ d) p} (f : ActiveMap y z) :
    ActiveMap (mapSlotContext d y) (mapSlotContext d z) :=
  ⟨_, ((mapEnvelope h Y d).map f.envelopeMap).active⟩

lemma envelopeMap_across {y z : slotContext h (Y ∘ d) p} (f : ActiveMap y z) :
    (across d f).envelopeMap = (mapEnvelope h Y d).map f.envelopeMap :=
  rfl

structure Factorization (p : Topology.Prismᵒᵖ) where
  source : slotContext h (Y ∘ d) p
  factor : ActiveMap (mapSlotContext d source) (pulledContext x p)
  inputMap : b ⟶ (contextProjection _ _).obj (assembled source)

variable {d x b}

abbrev Factorization.place (c : Factorization d x b p) : KanIndex d x :=
  ⟨assembled c.source, c.factor.val, c.factor.prop⟩

abbrev Factorization.liftObject (c : Factorization d x b p) : LiftedElements d x b :=
  (samples d x b).elementsMk c.place c.inputMap

abbrev asFactorization (a : LiftedElements d x b) : Factorization d x b a.1.grade :=
  ⟨a.1.edge.underlying.fiber, ⟨a.1.mapToContext, a.1.packed⟩, a.2⟩

namespace Factorization

abbrev composite (a : Factorization d x b p) :
    b ⟶ (contextProjection h Y).obj ((sectionAt x).obj p) :=
  a.inputMap ≫ (contextProjection _ _).map a.factor.envelopeMap

structure Refinement (a c : Factorization d x b p) where
  middle : ActiveMap a.source c.source
  bind : (across d middle).andThen c.factor = a.factor
  fit : a.inputMap ≫ (contextProjection _ _).map middle.envelopeMap = c.inputMap

variable {a c : Factorization d x b p}

lemma bind_iff (m : ActiveMap a.source c.source) :
    (across d m).andThen c.factor = a.factor ↔
      (mapEnvelope h Y d).map m.envelopeMap ≫ c.place.structureMap =
        a.place.structureMap ≫ (sectionAt x).map m.envelopeMap.underlying.base := by
  erw [← envelopeMap_across, envelopeMap_comp, CategoryTheory.Functor.map_id, comp_id]
  exact ⟨congrArg ActiveMap.envelopeMap, ActiveMap.envelopeMap_inj⟩

abbrev Refinement.hom (s : Refinement a c) : a.liftObject ⟶ c.liftObject :=
  ⟨⟨s.middle.envelopeMap, (bind_iff s.middle).mp s.bind⟩, s.fit⟩

lemma refinement_of (f : a.liftObject ⟶ c.liftObject) (hf : f.hom.leg.underlying.base = 𝟙 p) :
    ∃ s : Refinement a c, s.hom = f := by
  obtain ⟨⟨f, h⟩, j⟩ := f
  obtain ⟨g, rfl⟩ := activeMap_of f hf
  exact ⟨⟨g, (bind_iff g).mpr h, j⟩, rfl⟩

abbrev lift (a : Factorization d x b p) (r : p ⟶ q) : Factorization d x b q :=
  asFactorization ((samples d x b).elementsMk (a.place.baseChange r) (a.inputMap ≫
    (contextProjection _ _).map (pullbackStep (assembled a.source) r)))

abbrev lift_envelopeMap (a : Factorization d x b p) (r : p ⟶ q) :
    a.liftObject ⟶ (a.lift r).liftObject :=
  ⟨a.place.cocartesianLift r, rfl⟩

lemma composite_lift (a : Factorization d x b p) (r : p ⟶ q) :
    a.composite ≫ (contextProjection h Y).map ((sectionAt x).map r) = (a.lift r).composite :=
  ((forgetLift d x b).map (a.lift_envelopeMap r)).map_val

lemma factor_lift (a : Factorization d x b p) (r : p ⟶ q) :
    (a.lift r).factor.val = ((contextDiagram h Y).act r).map a.factor.val := by

  let s := contextDiagram h Y
  suffices e : (Grothendieck.fiberInclusion s q).map (a.lift r).factor.val =
      (Grothendieck.fiberInclusion s q).map (((contextDiagram h Y).act r).map a.factor.val) by
    exact eq_of_heq (Grothendieck.Hom.mk.inj e).2
  refine (Grothendieck.lift_cocart s r (mapSlotContext d a.source)).ext ?_ rfl
  erw [← Grothendieck.lift_nat s r a.factor.val]
  exact congrArg ActiveCat.Hom.underlying (a.place.cocartesianLift r).law

end Factorization

namespace Factorization

lemma lift_refinement {a : Factorization d x b p} {c : Factorization d x b q}
    (f : a.liftObject ⟶ c.liftObject)
    (r : p ⟶ q) (hr : f.hom.leg.underlying.base = r) :
    ∃ s : Refinement (a.lift r) c,
      a.lift_envelopeMap r ≫ s.hom = f := by
  obtain ⟨v, he, hv⟩ := (KanIndex.cocart_cocartesianLift a.place r).exists_lift
    f.hom (𝟙 q) ((comp_id _).trans hr.symm)
  let g : (a.lift r).liftObject ⟶ c.liftObject :=
    ⟨v, by
      change (samples d x b).map v
        ((samples d x b).map (a.place.cocartesianLift r) a.liftObject.2) = _
      rw [← CategoryTheory.Functor.map_comp_apply, he]
      exact f.map_val⟩
  obtain ⟨s, h⟩ := refinement_of g hv
  exact ⟨s, by rw [h]; exact CategoryTheory.Functor.Elements.Hom.ext he⟩

end Factorization

variable (d x b)

structure ModelsFactorizations (F : LabelSystem (observed x b)) where
  draw {p : Topology.Prismᵒᵖ} (a : Factorization d x b p) : F.Label p.unop
  depicts {p : Topology.Prismᵒᵖ} (a : Factorization d x b p) : F.over.app p (draw a) = a.composite
  lift {p q : Topology.Prismᵒᵖ} (a : Factorization d x b p) (r : p ⟶ q) :
    F.labels.map r (draw a) = draw (a.lift r)
  refinement {p : Topology.Prismᵒᵖ} (a c : Factorization d x b p) :
    Nonempty (a.Refinement c) ↔ F.rel (draw a) (draw c)
  thin {p : Topology.Prismᵒᵖ} (a c : Factorization d x b p) : Subsingleton (a.Refinement c)
  cast {p : Topology.Prismᵒᵖ} (y : F.Label p.unop) :
    ∃ a : Factorization d x b p, F.rel y (draw a) ∧ F.rel (draw a) y

variable {d x b}

namespace ModelsFactorizations

variable {F : LabelSystem (observed x b)} (hF : ModelsFactorizations d x b F)

def screen : LiftedElements d x b ⥤ F.Total where
  obj a := ⟨_, hF.draw (asFactorization a)⟩
  map {a c} f := ⟨f.hom.leg.underlying.base.unop, by
    erw [hF.lift (asFactorization a)]
    obtain ⟨s, _⟩ :=
      Factorization.lift_refinement (a := asFactorization a) (c := asFactorization c) f _ rfl
    exact (hF.refinement _ _).mp ⟨s⟩⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

lemma injective (a : Factorization d x b p) (c : Factorization d x b q)
    (f g : a.liftObject ⟶ c.liftObject) (e : hF.screen.map f = hF.screen.map g) : f = g := by
  have e : f.hom.leg.underlying.base = g.hom.leg.underlying.base :=
    congrArg (fun m => m.val.op) e
  obtain ⟨s, hs⟩ := Factorization.lift_refinement f _ e
  obtain ⟨t, ht⟩ := Factorization.lift_refinement g _ rfl
  obtain rfl : s = t := (hF.thin _ _).elim s t
  exact hs.symm.trans ht

lemma surjective (a : Factorization d x b p) (c : Factorization d x b q) :
    Function.Surjective (hF.screen.map (X := a.liftObject) (Y := c.liftObject)) := by
  rintro ⟨r, h⟩
  erw [hF.lift a r.op] at h
  obtain ⟨s⟩ := (hF.refinement _ c).mpr h
  exact ⟨a.lift_envelopeMap r.op ≫ s.hom, Subtype.ext (id_comp r)⟩

lemma equivalence : hF.screen.IsEquivalence where
  faithful := ⟨fun {a c _ _} => hF.injective (asFactorization a) (asFactorization c) _ _⟩
  full := ⟨fun {a c} => hF.surjective (asFactorization a) (asFactorization c)⟩
  essSurj := ⟨by
    rintro ⟨P, y⟩
    obtain ⟨a, ha, hb⟩ := hF.cast (p := Opposite.op P) y
    exact ⟨a.liftObject, ⟨{
      hom := ⟨𝟙 _, by erw [op_id, F.labels.map_id_apply]; exact hb⟩
      inv := ⟨𝟙 _, by erw [op_id, F.labels.map_id_apply]; exact ha⟩
      hom_inv_id := Subtype.ext rfl
      inv_hom_id := Subtype.ext rfl
    }⟩⟩⟩

def exhibits : hF.screen ⋙ F.proj ⟶ forgetLift d x b where
  app a := ⟨𝟙 _, by erw [(observed x b).map_id_apply]; exact hF.depicts (asFactorization a)⟩
  naturality _ _ f := CategoryTheory.Functor.Elements.Hom.ext rfl

include hF in
theorem we (h : DiscreteHocolimEquiv (Y := observed x b) base F.aug) :
    WeakEq (nerveMap (forgetLift d x b)) := by
  have := hF.equivalence
  apply SimplicialHomotopy.sat
  rw [← ho_nerveMap hF.exhibits]
  exact (WeakEq.comp (weakEq_nerveMap_equivalence hF.screen) (F.matches_iff.mp h)).isIso

end ModelsFactorizations

end

end OAI.Geometry.Skein.DiskDensity

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder
open _root_.CategoryTheory Functor Opposite
open OAI.Topology.PrismDescent OAI.CategoryTheory.DG

section

variable {ι : Type} {hue : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
  {P Q : Topology.Prism}
  {D : Type} {s : Slots hue ι} {e : Cylinder.Boundary hue Y} {X : D →
      Manifold.Collars.OrientedManifold 2}

variable (s e X)

def placementPresentation : LabelSystem (placementFamilies s e) :=
  (Admissibility.strict s e X).file.post {
    app := fun _ => ↾LayoutFlag.placementFamily
    naturality := fun _ _ _ => rfl
  }

theorem placementPresentation_resolving [Descent] [Finite ι] (C : SlotContractions s)
    (stock : CoversDisks X) :
    (placementPresentation s e X).Resolving := by
  let j : flagsOfFamilies s e X ⟶ (placementPresentation s e X).flags :=
    (Admissibility.strict s e X).listLabels
  have : IsIso j := (Admissibility.strict s e X).iso_listLabels
  have eq : DiskDensity.augment s e X = j ≫ (placementPresentation s e X).aug := rfl
  unfold LabelSystem.Resolving
  rw [← DiscreteHocolimEquiv.pre_iff (Resolves.iso j), ← eq]
  exact resolution s e X C stock

end

variable {ι κ D : Type} {hue : PhaseMode} {P Q : Topology.Prism}
  {s : Slots hue ι} {Y : κ → Manifold.Collars.OrientedManifold 2} {X : D →
      Manifold.Collars.OrientedManifold 2}

structure InputPartition (ι κ : Type) where
  used (j : κ) : Set ι
  cover (i : ι) : ∃ j, i ∈ used j
  disjointInputs {j j' : κ} {i : ι} : i ∈ used j → i ∈ used j' → j = j'

abbrev Slots.on (s : Slots hue ι) (u : Set ι) : Slots hue u :=
  s.restrict Subtype.val

def SlotContractions.on (C : SlotContractions s) (u : Set ι) : SlotContractions (s.on u) :=
  fun i => C i

structure OperationFamily (s : Slots hue ι) (P : Topology.Prism)
    (e : ∀ j, P → Cylinder.Boundary hue (Y j)) where
  inputPartition : DiskDensity.InputPartition ι κ
  placementFamily (j : κ) : DiskDensity.PlacementFamily (s.on (inputPartition.used j)) P (e j)

variable {e : ∀ j, P → Cylinder.Boundary hue (Y j)}

namespace OperationFamily

variable (x : OperationFamily s P e)

abbrev used := x.inputPartition.used

def pull (u : Q ⟶ P) : OperationFamily s Q (fun j p => e j (u p)) :=
  ⟨x.inputPartition, fun j => (x.placementFamily j).pull u⟩

def Grids (a : ∀ j, Layout P X (Y j)) := ∀ j, StrictlyCompatible (a j) (x.placementFamily j)

end OperationFamily

section

variable (s) (E : ∀ j, Cylinder.Boundary hue (Y j))

def operationFamilies : Plots where
  obj P := OperationFamily s P.unop (fun j _ => E j)
  map u := ↾fun x => x.pull u.unop
  map_id _ := rfl
  map_comp _ _ := rfl

def draw :
    diagramSum (fun p : DiskDensity.InputPartition ι κ => diagramProduct
        (fun j => placementFamilies (s.on (p.used j)) (E j))) ⟶
      operationFamilies s E where
  app _ := ↾fun x => ⟨x.1, x.2⟩
  naturality _ _ _ := rfl

lemma draw_iso : IsIso (draw s E) :=
  ⟨⟨{
    app := fun _ => ↾fun x => ⟨x.inputPartition, x.placementFamily⟩
    naturality := fun _ _ _ => rfl
  }, rfl, rfl⟩⟩

def familyPresentation (X : D → Manifold.Collars.OrientedManifold 2) :
    LabelSystem (operationFamilies s E) :=
  (LabelSystem.sum (fun p : DiskDensity.InputPartition ι κ =>
    LabelSystem.pi (fun j => placementPresentation (s.on (p.used j)) (E j) X))).post (draw s E)

theorem familyPresentation_resolving [Descent] [Finite ι] [Finite κ]
    (C : SlotContractions s) (stock : CoversDisks X) :
    (familyPresentation s E X).Resolving := by
  have := draw_iso s E
  exact (LabelSystem.resolving_post (Resolves.iso (draw s E)) _).mpr <|
    LabelSystem.Resolving.sum _ fun _ => LabelSystem.Resolving.pi _ fun _ =>
      placementPresentation_resolving _ _ X (C.on _) stock

end

abbrev FamilyLabel (s : Slots hue ι) (E : ∀ j, Cylinder.Boundary hue (Y j))
    (X : D → Manifold.Collars.OrientedManifold 2)
    (P : Topology.Prism) := (familyPresentation s E X).Label P

namespace FamilyLabel

variable {E : ∀ j, Cylinder.Boundary hue (Y j)} (x : FamilyLabel s E X P)

abbrev operationFamily : OperationFamily s P (fun j _ => E j) :=
  (familyPresentation s E X).over.app _ x

def grid (j : κ) : Layout P X (Y j) := (x.2 j).grid 0

lemma grids : x.operationFamily.Grids x.grid := fun j => (x.2 j).uses 0

def mk (x : OperationFamily s P (fun j _ => E j)) (a : ∀ j, Layout P X (Y j))
    (h : x.Grids a) : FamilyLabel s E X P :=
  ⟨x.inputPartition, fun j => LayoutFlag.one trivial (h j)⟩

abbrev pull (u : Q ⟶ P) : FamilyLabel s E X Q :=
  (familyPresentation s E X).labels.map u.op x

lemma rel (y : FamilyLabel s E X P) :
    (familyPresentation s E X).rel x y ↔ x.operationFamily = y.operationFamily ∧ ∀ j, x.grid j ≤
      y.grid j := by
  refine ⟨fun h => ⟨(familyPresentation s E X).same h, ?_⟩, ?_⟩
  · cases h with
    | mk h => exact fun j => (h j).2
  · rcases x with ⟨p, x⟩
    rcases y with ⟨q, y⟩
    rintro ⟨h, k⟩
    change OperationFamily.mk p (fun j => (x j).placementFamily) = OperationFamily.mk q
      (fun j => (y j).placementFamily) at h
    have hp : p = q := congrArg OperationFamily.inputPartition h
    subst q
    apply LabelSystem.SumRel.mk
    intro j
    exact ⟨congrFun (eq_of_heq (OperationFamily.mk.inj h).2) j, k j⟩

end FamilyLabel

end

end OAI.Geometry.Skein.DiskDensity

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle Cylinder SpatialAlgebra

variable {D I : Type}

open Set Function
variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {p q : Topology.Prismᵒᵖ}

namespace slotContext
variable (x : slotContext h Y p)

abbrev indices := x.obj.Pos

abbrev loc (i : x.indices) := (x.obj.color i).i

abbrev inputSurfaces := Y ∘ x.loc

abbrev boundaryPrisms (i : x.indices) : BoundaryPrism h (x.inputSurfaces i) p.unop :=
  (x.obj.color i).x

abbrev showAt := (contextProjection h Y).obj (assembled x)

end slotContext

abbrev boundary (x : PointContext h Y) (i : x.indices) :=
  (x.boundaryPrisms i).get Topology.Prism.unit.point

abbrev pulledStage (x : PointContext h Y) (p : Topology.Prismᵒᵖ) :=
  (pulledContext x p).showAt

structure MarkedInputs (h : PhaseMode) where
  n : ℕ
  sig : Fin n → Background h diskCylinder
  label (i : Fin n) : DecoratedTangle (sig i)

namespace MarkedInputs
variable (s : MarkedInputs h)

abbrev input := diskInputs s.sig

abbrev marks : ObjectTuple s.input.underlying :=
  fun i => ⟨fun _ => s.label i, .const (s.label i)⟩

abbrev slots : Slots h (Fin s.n) :=
  ⟨fun _ => diskCylinder, s.sig, s.label⟩

end MarkedInputs

variable {s : MarkedInputs h} {x : PointContext h Y}

abbrev operationMap (s : MarkedInputs h) (x : PointContext h Y) (p : Topology.Prismᵒᵖ) :=
  s.input ⟶ pulledStage x p

abbrev familyOfOperations (s : MarkedInputs h) (x : PointContext h Y) (p : Topology.Prismᵒᵖ) :=
  DiskDensity.OperationFamily s.slots p.unop (fun j _ => boundary x j)

def extractOperations (f : operationMap s x p) : familyOfOperations s x p where
  inputPartition := ⟨fun i => (Index.operations f.underlying i).used,
    (Index.active_iff _).mp f.active, fun h h' => Index.disjointUses f.underlying h h'⟩
  placementFamily i := ⟨(Index.operations f.underlying i).operationFamily.op, (Index.operations f.underlying i).operationFamily.pp⟩

def interpretOperations (a : familyOfOperations s x p) : operationMap s x p where
  underlying := Index.event (pointArrow p).unop
    (fun i => ⟨a.used i, plainOperationFamily (a.placementFamily i).op (a.placementFamily i).plotwiseRegular⟩) (fun _ _ _ => a.inputPartition.disjointInputs)
  active := (Index.active_iff _).mpr a.inputPartition.cover

lemma extractOperations_interpretOperations (a : familyOfOperations s x p) :
    extractOperations (interpretOperations a) = a := rfl

lemma interpretOperations_extractOperations (f : operationMap s x p) :
    interpretOperations (extractOperations f) = f := by
  obtain ⟨⟨r, f⟩, hf⟩ := f
  obtain rfl := pointArrow_unique r
  rfl

lemma extractOperations_injective : Injective (extractOperations : operationMap s x p → _) :=
  LeftInverse.injective interpretOperations_extractOperations

lemma back_step (x : PointContext h Y) (r : p ⟶ q) :
    ((contextProjection h Y).map ((sectionAt x).map r)).underlying =
      Index.step (pulledStage x p).underlying r.unop := by
  refine Index.ext rfl fun i => ?_
  exact Composition.operation_var (pulledContext x q).boundaryPrisms i

lemma interpretOperations_natural (a : familyOfOperations s x p) (r : p ⟶ q) :
    interpretOperations (a.pull r.unop) = interpretOperations a ≫ (contextProjection h Y).map
      ((sectionAt x).map r) := by
  refine ActiveCat.Hom.ext ?_
  change _ = (interpretOperations a).underlying ≫ ((contextProjection h Y).map
      ((sectionAt x).map r)).underlying
  rw [back_step]
  exact Index.ext rfl fun i => (Index.operations_comp_step (interpretOperations a).underlying r.unop
      i).symm

lemma extractOperations_natural (f : operationMap s x p) (r : p ⟶ q) :
    extractOperations (f ≫ (contextProjection h Y).map ((sectionAt x).map r)) =
      (extractOperations f).pull r.unop := by
  rw [← extractOperations_interpretOperations ((extractOperations f).pull r.unop),
      interpretOperations_natural,
    interpretOperations_extractOperations]

def operationEquiv (s : MarkedInputs h) (x : PointContext h Y) :
    operationFamilies s.slots (boundary x) ≅ observed x s.input where
  hom := {
    app := fun _ => ↾interpretOperations
    naturality := fun _ _ r => ConcreteCategory.hom_ext _ _ fun a => interpretOperations_natural a r
  }
  inv := {
    app := fun _ => ↾extractOperations
    naturality := fun _ _ r => ConcreteCategory.hom_ext _ _ fun f => extractOperations_natural f r
  }
  hom_inv_id := rfl
  inv_hom_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ interpretOperations_extractOperations)

lemma placementFamily_field (f : operationMap s x p) (i : x.indices) (t) :
    ((extractOperations f).placementFamily i).slotRegion t = bandIncl ''
      (Index.operations f.underlying i).supportRegion t := by
  ext z
  constructor
  · rintro ⟨i, v, rfl⟩
    exact ⟨_, mem_iUnion.mpr ⟨i, v, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, v, rfl⟩ := mem_iUnion.mp hy
    exact ⟨i, v, rfl⟩

open OAI.Topology.PrismDescent

variable (s x) (X : D → Manifold.Collars.OrientedManifold 2)

def factorizationPresentation : LabelSystem (observed x s.input) :=
  (familyPresentation s.slots (boundary x) X).post (operationEquiv s x).hom

lemma factorizationPresentation_resolves [Descent] (sq : SlotContractions s.slots)
    (stock : CoversDisks X) :
    (factorizationPresentation s x X).Resolving :=
  (LabelSystem.resolving_post (Resolves.iso (operationEquiv s x).hom) _).mpr
    (familyPresentation_resolving _ _ sq stock)

end

end OAI.Geometry.Skein.DiskDensity
