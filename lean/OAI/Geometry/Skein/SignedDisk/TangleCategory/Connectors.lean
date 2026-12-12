import OAI.Geometry.Skein.SignedDisk.TangleCategory.Interchange

/-!
Boundary connectors carry the naturality comparisons between grids and triples of placements.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

variable {p q r s i j k : OrderedConfig}

section

variable {T : TangleCategory.TangleOperations} {J : Juxtaposition T}
open CylinderMovie.CylinderAlgebra

lemma SidePlacement.leftPos (w : SidePlacement J p q r s i j) :
    CylinderAlgebra.leftPos w.op = Prod.map (PlaneEquiv.place w.bin.low).f id :=
  w.slots.1

lemma SidePlacement.rightPos (w : SidePlacement J p q r s i j) :
    CylinderAlgebra.rightPos w.op = Prod.map (PlaneEquiv.place w.bin.high).f id :=
  w.slots.2

variable [IntervalOperations]

lemma vert_left (p q r : OrderedConfig) (g : CylinderReparam.OrderedPair) :
    leftPos (TangleCategory.vertical p q r g) = Prod.map id g.l.bandMap :=
  (joinSpec ..).placeL

lemma vert_right (p q r : OrderedConfig) (g : CylinderReparam.OrderedPair) :
    rightPos (TangleCategory.vertical p q r g) = Prod.map id g.r.bandMap :=
  (joinSpec ..).placeR

lemma Interchange.grid (W : Interchange J p q r i j k) (g : CylinderReparam.OrderedPair) :
    Grid (TangleCategory.vertical p q r g) (TangleCategory.vertical i j k g) W.across.op
      W.top.op W.bot.op (TangleCategory.vertical _ _ _ g) := by
  constructor
  · rw [vert_left, vert_left, SidePlacement.leftPos, SidePlacement.leftPos]; rfl
  · rw [vert_right, vert_right, SidePlacement.leftPos, SidePlacement.leftPos]; rfl
  · rw [vert_left, vert_left, SidePlacement.rightPos, SidePlacement.rightPos]; rfl
  · rw [vert_right, vert_right, SidePlacement.rightPos, SidePlacement.rightPos]; rfl
  · intro x y u v
    exact congrArg TanglePresentation.unframed (W.meet (.flex g)
      (.ofUnframed x) (.ofUnframed y) (.ofUnframed u) (.ofUnframed v))

end

variable [HasMovieOperations]

namespace DiskModel

variable (E : DiskModel)
attribute [local instance] laws

section
variable {x y z w : TanglePresentation p q}

lemma ordinaryMap_homogeneous {a : E.Hom x y} (h : E.categories.HomogeneousAtZero a) :
    ∃ t, CategoryTheory.BigradedDG.Morita.Homogeneous (0, t) (E.ordinaryMap a) := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, E.ordinaryMap_graded h⟩

variable [E.RespectsLayouts]

lemma reducedMap_homogeneous {a : E.Hom x y} (h : E.categories.HomogeneousAtZero a) :
    HomogeneousInDegreeZero (E.reducedMap a) := RespectsLayouts.centered h

def geometricIso (h : x = y) : E.Pairing x y := by
  cases h; exact PairedCategories.GeometricIso.refl _ _

lemma c_geometricIso (h : x = y) :
    E.ordinaryMap (E.forward (E.geometricIso h)) = E.ordinary.eqArrow
      (congrArg TanglePresentation.unframed h) := by
  cases h; exact E.C_one x

lemma p_geometricIso (h : x = y) :
    E.reducedMap (E.forward (E.geometricIso h)) = (TanglePresentation.align h).val := by
  cases h; exact E.P_one x

lemma compare_isos (l : x = z) (r : y = w) {a : E.Hom x y} {b : E.Hom z w}
    (c : E.ordinary.Agrees (E.ordinaryMap a) (E.ordinaryMap b))
    (p : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (TanglePresentation.align l)
        (TanglePresentation.align r) (E.reducedMap a) (E.reducedMap b)) :
    E.Commutes (E.geometricIso l) (E.geometricIso r) a b := by
  apply E.commutes
  · rw [c_geometricIso, c_geometricIso]; exact c.square ..
  · rw [p_geometricIso, p_geometricIso]; exact p

end

variable [E.RespectsLayouts] [IntervalOperations]

variable (W : Interchange E.cubes.juxtaposition p q r i j k)
  {x x' : TanglePresentation p q} {y y' : TanglePresentation q r} {u u' : TanglePresentation i j}
    {v v' : TanglePresentation j k}
  (a : E.Hom x x') (b : E.Hom y y') (c : E.Hom u u') (d : E.Hom v v')

lemma braid_natural (easy : E.categories.HomogeneousAtZero b ∨ E.categories.HomogeneousAtZero c) :
    E.Commutes (E.geometricIso (W.meet E.stackPlacement x y u v))
      (E.geometricIso (W.meet E.stackPlacement x' y' u' v'))
      (E.sideMaps W.across (E.stackMaps a b) (E.stackMaps c d))
      (E.stackMaps (E.sideMaps W.top a c) (E.sideMaps W.bot b d)) := by
  apply E.compare_isos
  · simp only [c_sideMaps, c_stackMaps]
    exact E.ordinary.grid (W.grid .half) (E.ordinaryMap a) (E.ordinaryMap b) (E.ordinaryMap c)
      (E.ordinaryMap d)
      (easy.imp (E.ordinaryMap_homogeneous (a := b)) (E.ordinaryMap_homogeneous (a := c)))
  · rw [W.braid_align, W.braid_align]
    have l := (sideMaps_square W.l W.rgt
      (RespectsLayouts.x_square a b) (RespectsLayouts.x_square c d)).trans
        (RespectsLayouts.y_square W.across _ _)
    have r := (stackMaps_square
      (RespectsLayouts.y_square W.top a c) (RespectsLayouts.y_square W.bot b d)).trans
        (RespectsLayouts.x_square _ _)
    have mid :=
      crossXY_square W.l W.m W.rgt (E.reducedMap a) (E.reducedMap b) (E.reducedMap c)
        (E.reducedMap d)
      (easy.imp (E.reducedMap_homogeneous (a := b)) (E.reducedMap_homogeneous (a := c)))
    exact l.symm.trans (mid.trans r)

end DiskModel

namespace PairedCategories.MorphismFamily
variable {E : DiskModel} {I : Type}

abbrev sourceModel (a : E.categories.MorphismFamily I p q) : TanglePresentation p q := .ofWay a.src

abbrev targetModel (a : E.categories.MorphismFamily I p q) : TanglePresentation p q := .ofWay a.dst

abbrev arrow (a : E.categories.MorphismFamily I p q) (t : I) :
    E.Hom a.sourceModel a.targetModel := a.arrows t

end PairedCategories.MorphismFamily

namespace DiskModel

attribute [local instance] laws
variable (E : DiskModel) [E.RespectsLayouts] [IntervalOperations] {I : Type}

lemma grid (e : SignedDisk.OrderedPair) (a : E.categories.MorphismFamily I p q)
    (b : E.categories.MorphismFamily I i j)
    (c : E.categories.MorphismFamily I q r) (d : E.categories.MorphismFamily I j k)
    (easy : E.categories.DegreeZeroFamily b ∨ E.categories.DegreeZeroFamily c) :
    E.categories.EquivalentFamilies
      (E.categories.stackFamily (E.categories.sideFamily e a b) (E.categories.sideFamily e c d))
      (E.categories.sideFamily e (E.categories.stackFamily a c) (E.categories.stackFamily b d)) :=
  .symm ⟨_, _, fun t =>
    E.braid_natural ⟨e⟩ (a.arrow t) (c.arrow t) (b.arrow t) (d.arrow t)
      (easy.symm.imp (fun h => h t) (fun h => h t))⟩

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! Naturality in an aligned triple. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam

variable {p q r s i j k : OrderedConfig}

namespace PlaneEquiv

lemma place_comp (a b : DiskPlacement) :
    (place a).f ∘ (place b).f = (place (a.comp b)).f := by
  funext x; apply diskChart.inj
  change plateCoords ((place a).f _) = plateCoords ((place (a.comp b)).f x)
  rw [plateCoords_place, plateCoords_place, plateCoords_place]
  exact (PlanarRescaling.comp_at ..).symm

abbrev slot (a : DiskPlacement) := Prod.map (place a).f (@id openBand.X)

lemma slot_comp (a b : DiskPlacement) :
    slot a ∘ slot b = slot (a.comp b) :=
  funext fun _ => Prod.ext (congrFun (place_comp a b) _) rfl

end PlaneEquiv

lemma TriplePlacement.trio {T : TangleCategory.TangleOperations} {J : Juxtaposition T}
    (K : TriplePlacement J p q r s i j) :
    CylinderAlgebra.ComposableTriple K.first.op K.second.op K.last.op K.next.op := by
  constructor
  · rw [SidePlacement.leftPos, SidePlacement.leftPos, SidePlacement.leftPos]
    exact (PlaneEquiv.slot_comp _ _).trans (congrArg PlaneEquiv.slot K.align.first)
  · rw [SidePlacement.leftPos, SidePlacement.rightPos, SidePlacement.rightPos,
        SidePlacement.leftPos]
    exact (PlaneEquiv.slot_comp _ _).trans
      ((congrArg PlaneEquiv.slot K.align.middle).trans (PlaneEquiv.slot_comp _ _).symm)
  · rw [SidePlacement.rightPos, SidePlacement.rightPos, SidePlacement.rightPos]
    exact (congrArg PlaneEquiv.slot K.align.last).trans (PlaneEquiv.slot_comp _ _).symm
  · intro x y z
    exact congrArg TanglePresentation.unframed (K.meet (.ofUnframed x) (.ofUnframed y)
        (.ofUnframed z))

namespace DiskModel
variable [HasMovieOperations] (E : DiskModel)
attribute [local instance] laws
variable [E.RespectsLayouts]

lemma triplePlacement_natural (K : TriplePlacement E.cubes.juxtaposition p q r s i j)
    {x x' : TanglePresentation p q} {y y' : TanglePresentation r s} {z z' : TanglePresentation i j}
    (a : E.Hom x x') (b : E.Hom y y') (c : E.Hom z z') :
    E.Commutes (E.geometricIso (K.meet x y z))
      (E.geometricIso (K.meet x' y' z'))
      (E.sideMaps K.second (E.sideMaps K.first a b) c)
      (E.sideMaps K.last a (E.sideMaps K.next b c)) := by
  apply E.compare_isos
  · simp only [c_sideMaps]
    exact E.ordinary.composableTriple K.trio (E.ordinaryMap a) (E.ordinaryMap b) (E.ordinaryMap c)
  · rw [K.align_eq_associator, K.align_eq_associator]
    have l := (sideMaps_square K.second.lo K.second.hi
      (RespectsLayouts.y_square K.first a b) (.refl (E.reducedMap c))).trans
        (RespectsLayouts.y_square K.second _ _)
    have r := (sideMaps_square K.last.lo K.last.hi
      (.refl (E.reducedMap a)) (RespectsLayouts.y_square K.next b c)).trans
        (RespectsLayouts.y_square K.last _ _)
    exact l.symm.trans
      ((yAssoc_square K.lo K.hi (E.reducedMap a) (E.reducedMap b) (E.reducedMap c)).trans r)

end DiskModel

namespace PairedCategories

variable {D : PairedCategories} (A : D.Connectors) {I : Type}

abbrev Connectors.fixed (a : D.MorphismFamily I p q) (l : row p = row i) (r : row q = row j) :
    D.MorphismFamily I i j :=
  (A.raw I).atFeet a l r

lemma EquivalentFamilies.fix [D.Laws] {a b : D.MorphismFamily I p q} (h : D.EquivalentFamilies a b)
    (l : row p = row i) (r : row q = row j) :
    D.EquivalentFamilies (A.fixed a l r) (A.fixed b l r) :=
  (EquivalentFamilies.refl _).mapFamily (h.mapFamily (.refl _) (.stack ..)) (.stack ..)

lemma EquivalentFamilies.compare [D.Laws] {a b : D.MorphismFamily I p q}
    (h : D.EquivalentFamilies a b) :
    A.Compare a b :=
  ⟨p, q, rfl, rfl, rfl, rfl, h.fix A rfl rfl⟩

namespace Connectors

variable {m n : OrderedConfig} (w : SidePlacement D.cubes.juxtaposition p q r s i j)
  (a : D.MorphismFamily I p q) (b : D.MorphismFamily I r s) (c : D.MorphismFamily I m n)

lemma left :
    A.Compare (D.mapFamily w.move a b) c ↔ A.Compare (D.sideFamily w.axis a b) c := by
  induction w using SidePlacement.usual_cases; rfl

lemma right :
    A.Compare c (D.mapFamily w.move a b) ↔ A.Compare c (D.sideFamily w.axis a b) := by
  induction w using SidePlacement.usual_cases; rfl

end Connectors
end PairedCategories

namespace DiskModel

attribute [local instance] laws
variable [HasMovieOperations] (E : DiskModel) [E.RespectsLayouts]
variable {I : Type} (A : E.categories.Connectors)
    (a : E.categories.MorphismFamily I p q) (b : E.categories.MorphismFamily I r s)
      (c : E.categories.MorphismFamily I i j)

lemma triplePlacement_compare (K : TriplePlacement E.cubes.juxtaposition p q r s i j) :
    A.Compare
      (E.categories.sideFamily K.outerLeft (E.categories.sideFamily K.innerLeft a b) c)
      (E.categories.sideFamily K.outerRight a (E.categories.sideFamily K.innerRight b c)) :=
  (A.right K.last _ _ _).mp <| PairedCategories.EquivalentFamilies.compare A
    ⟨_, _, fun t => E.triplePlacement_natural K (a.arrow t) (b.arrow t) (c.arrow t)⟩

lemma y_assoc :
    ∃ e f g h, A.Compare
      (E.categories.sideFamily e (E.categories.sideFamily f a b) c)
      (E.categories.sideFamily g a (E.categories.sideFamily h b c)) :=
  ⟨_, _, _, _, E.triplePlacement_compare A a b c (.thirds ..)⟩

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam
variable [HasMovieOperations] {p q r s i j : OrderedConfig}

section
omit [HasMovieOperations]
open PairedCategories

lemma orderedDiagram_row (p : OrderedConfig) : p.orderedDiagram.row = row p := rfl

lemma row_onto : Surjective PairedCategories.row := by
  intro a
  obtain ⟨s, rfl⟩ := Boundary.row_onto a
  obtain ⟨p, rfl⟩ := orderedDiagram_surjective s
  exact ⟨p, rfl⟩

def connector (h : row p = row q) : TanglePresentation p q :=
  .ofBasedTangle (MovieMap.connector h)

lemma connector_adapter (h : row p = row q) :
    BoundaryConnector (TangleCategory.connector h).basedTangle :=
  connector_good h

lemma adapter_of {u v a b : MovieMap.Boundary} {X : BasedTangle u v} {Y : BasedTangle a b}
    (e : X.field = Y.field) (h : BoundaryConnector Y) : BoundaryConnector X := by
  cases BasedTangle.identityMapL e; cases BasedTangle.identityMapR e; cases BasedTangle.ext e; exact h

end

namespace DiskModel

variable (E : DiskModel)
open PairedCategories

def connectors : E.categories.Connectors where
  onto := row_onto
  any := axisEquiv .mid
  connector h := (TangleCategory.connector h).way

variable [E.HasTraces]

lemma connector_assocPath {h : row p = row q} (x : TanglePresentation p q)
    (a : BoundaryConnector x.basedTangle) :
    Nonempty (E.Pairing x (TangleCategory.connector h)) :=
  E.paired_of_linked _ _ (a.isotopic (connector_adapter _))

lemma ad_x [IntervalOperations] (f : row p = row q) (g : row q = row r) :
    Nonempty (E.categories.GeometricIso
      (E.categories.stack (E.connectors.connector f) (E.connectors.connector g)) (E.connectors.connector (f.trans g))) :=
  E.connector_assocPath (E.stack (TangleCategory.connector f) (TangleCategory.connector g))
    ((connector_adapter f).stack (connector_adapter g) .mid)

lemma ad_y (e : SignedDisk.OrderedPair) (f : row p = row q) (g : row r = row s) :
    Nonempty (E.categories.GeometricIso
      ((Composition.beside (J := E.cubes.juxtaposition) e p q r s).act (E.connectors.connector f)
          (E.connectors.connector g))
      (E.connectors.connector (p := E.categories.cat e p r) (q := E.categories.cat e q s)
        (by rw [row_cat,row_cat,f,g]))) :=
  let w := SidePlacement.usual E.cubes.juxtaposition e p q r s
  E.connector_assocPath (w.join (TangleCategory.connector f) (TangleCategory.connector g))
    (adapter_of (w.based_join ..) ((connector_adapter f).join (connector_adapter g) _))

lemma ad_unit (p : OrderedConfig) :
    Nonempty (E.categories.GeometricIso (E.connectors.connector (p := p) (q := p) rfl)
        (E.unitTangle p).way) :=
  E.paired_of_linked (TangleCategory.connector (p := p) (q := p) rfl) (E.unitTangle p)
    (.of_eq (connector_self _))

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam
variable [HasMovieOperations] {p q r s i j : OrderedConfig}

namespace DiskModel

variable (E : DiskModel)
open PairedCategories
variable [E.categories.Laws] {T : E.categories.StackCoherence} (S : E.categories.LayoutModel T)
variable {u v : MovieMap.Boundary}

def tangleClass {I : Type} (x : TanglePresentation p q) : (S.operations I).Class :=
  S.classOf (E.categories.passive I x.way)

lemma hasRepresentative (I : Type) (X : BasedTangle u v) :
    ∃ c : (S.operations I).Class, ∀ (p q : OrderedConfig) (x : TanglePresentation p q),
      X.field = x.basedTangle.field → c = E.tangleClass S x := by
  obtain ⟨a, rfl⟩ := orderedDiagram_surjective u
  obtain ⟨b, rfl⟩ := orderedDiagram_surjective v
  refine ⟨E.tangleClass S (.ofBasedTangle X), ?_⟩
  intro p q x h
  cases orderedDiagram_injective (BasedTangle.identityMapL h)
  cases orderedDiagram_injective (BasedTangle.identityMapR h)
  cases show TanglePresentation.ofBasedTangle X = x from TanglePresentation.basedTangle_injective (BasedTangle.ext h)
  rfl

def classOfRepresentative (I : Type) (X : BasedTangle u v) : (S.operations I).Class :=
  (E.hasRepresentative S I X).choose

lemma classOfRepresentative_as (I : Type) (X : BasedTangle u v) (x : TanglePresentation p q)
    (h : X.field = x.basedTangle.field) :
    E.classOfRepresentative S I X = E.tangleClass S x :=
  (E.hasRepresentative S I X).choose_spec p q x h

lemma classOfRepresentative_tangle (I : Type) (X : TangleWithEnds p q) :
    E.classOfRepresentative S I X = E.tangleClass S (.ofBasedTangle X) :=
      E.classOfRepresentative_as S I X _ rfl

def connectorComparison [E.HasTraces] [IntervalOperations] (A : S.connectors = E.connectors)
    (I : Type) :
    placementModel.Comparison (S.operations I) where
  imageClass := E.classOfRepresentative S I
  source {u v} X := by
    obtain ⟨p, rfl⟩ := orderedDiagram_surjective u
    obtain ⟨q, rfl⟩ := orderedDiagram_surjective v
    rw [classOfRepresentative_tangle]; rfl
  target {u v} X := by
    obtain ⟨p, rfl⟩ := orderedDiagram_surjective u
    obtain ⟨q, rfl⟩ := orderedDiagram_surjective v
    rw [classOfRepresentative_tangle]; rfl
  hasElementaryRep {u v X} _ := by
    obtain ⟨p, rfl⟩ := orderedDiagram_surjective u
    obtain ⟨q, rfl⟩ := orderedDiagram_surjective v
    rw [classOfRepresentative_tangle]; exact S.classOf_pass (E.categories.degreeZeroFamily_passive _ _)
  rel {u v X Y} h := by
    obtain ⟨p, rfl⟩ := orderedDiagram_surjective u
    obtain ⟨q, rfl⟩ := orderedDiagram_surjective v
    rw [classOfRepresentative_tangle, classOfRepresentative_tangle]
    exact S.classOf_eq.mpr <|
      (E.paired_of_linked (.ofBasedTangle X) (.ofBasedTangle Y) h).some.equivalentFamilies_passive I
  identityOfEq {u v} f := by
    obtain ⟨p, rfl⟩ := orderedDiagram_surjective u
    obtain ⟨q, rfl⟩ := orderedDiagram_surjective v
    refine (E.classOfRepresentative_as S I _ (TangleCategory.connector (p := p) (q := q) f)
        rfl).trans ?_
    have h := S.classOf_ad I (p := p) (q := q) f
    rw [A] at h
    exact h
  stack {u v a} X Y := by
    obtain ⟨p, rfl⟩ := orderedDiagram_surjective u
    obtain ⟨q, rfl⟩ := orderedDiagram_surjective v
    obtain ⟨r, rfl⟩ := orderedDiagram_surjective a
    refine (E.classOfRepresentative_as S I _ (E.stack (.ofBasedTangle X) (.ofBasedTangle Y))
        rfl).trans ?_
    rw [classOfRepresentative_tangle, classOfRepresentative_tangle]
    exact S.classOf_object_x I (TanglePresentation.ofBasedTangle X).way
      (TanglePresentation.ofBasedTangle Y).way
  beside {u v a b} X Y := by
    obtain ⟨p, rfl⟩ := orderedDiagram_surjective u
    obtain ⟨q, rfl⟩ := orderedDiagram_surjective v
    obtain ⟨r, rfl⟩ := orderedDiagram_surjective a
    obtain ⟨s, rfl⟩ := orderedDiagram_surjective b
    let w := SidePlacement.usual E.cubes.juxtaposition S.connectors.any p q r s
    refine ⟨w.bin, (E.classOfRepresentative_as S I _ (w.join (.ofBasedTangle X) (.ofBasedTangle Y))
      (w.based_join ..).symm).trans ?_⟩
    rw [classOfRepresentative_tangle, classOfRepresentative_tangle]
    exact S.classOf_object_y I S.connectors.any (TanglePresentation.ofBasedTangle X).way
      (TanglePresentation.ofBasedTangle Y).way

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
