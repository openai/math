import OAI.Geometry.Skein.SignedDisk.TangleCategory.MovingEnds

/-!
Repositioning a tangle next to an empty factor compares disjoint juxtaposition with unary placement.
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

namespace Motion

variable {p q r s i j : OrderedConfig}

abbrev UnaryOp (p q i j : OrderedConfig) :=
  Unary (unframedBoundary p q).signature (unframedBoundary i j).signature

structure ActingPlacement (p q : OrderedConfig) where
  front : OrderedConfig
  rear : OrderedConfig
  diskPlacement : DiskPlacement
  action : UnaryOp p q front rear
  moviePresentationObj : TanglePresentation p q → TanglePresentation front rear
  head (x) : (moviePresentationObj x).unframed = applyUnary action x.unframed
  slot : (action.placements ()).f = PlaneEquiv.slot diskPlacement
  view (x) : (moviePresentationObj x).basedTangle.field = (x.basedTangle.place diskPlacement).field

namespace ActingPlacement

def showTanglePresentation (Z : ActingPlacement p q) (x : TanglePresentation p q) :
    TanglePresentation Z.front Z.rear :=
  { Z.moviePresentationObj x with
    unframed := applyUnary Z.action x.unframed
    unframed_eq := by rw [← Z.head]; exact (Z.moviePresentationObj x).unframed_eq }

lemma slot_one (x : boxInterior.X) : PlaneEquiv.slot .one x = x :=
  Prod.ext (diskChart.inj ((PlaneEquiv.plateCoords_place .one _).trans (PlanarRescaling.one_at _)))
    rfl

def home (p q : OrderedConfig) : ActingPlacement p q where
  front := p
  rear := q
  diskPlacement := .one
  action := selfOp _
  moviePresentationObj := id
  head _ := rfl
  slot := funext slot_one |>.symm
  view x := x.basedTangle.place_one.symm

def raised (T : TangleCategory.TangleOperations) (p : OrderedConfig) (u : DiskPlacement) : OrderedConfig :=
  ⟨_, (ordered_of_extendEnds_eq (extendEnds_send T p u)).some⟩

def unaryOpOfPlacement (S : TangleCategory.UnaryPlacement (BoundarySite p q) (BoundarySite i j)) : UnaryOp p q i j :=
  unphasedInsertion (fun _ => S.s)
    (fun _ _ h => (h (Subsingleton.elim ..)).elim)
    (fun a => S.obj (a ()))
    (fun _ _ => S.inner _)
    (fun _ _ => (S.outside ..).mono
      (compl_subset_compl.mpr (subset_iUnion _ ())))

def ofUnaryPlacement (S : TangleCategory.UnaryPlacement (BoundarySite p q) (BoundarySite i j)) (u : DiskPlacement)
    (slot : S.s.f = PlaneEquiv.slot u) (bare : S.bare)
    (front : i.orderedDiagram = p.orderedDiagram.place u) (rear : j.orderedDiagram =
        q.orderedDiagram.place u) :
    ActingPlacement p q where
  front := i
  rear := j
  diskPlacement := u
  action := unaryOpOfPlacement S
  moviePresentationObj x :=
    { unframed := applyUnary (unaryOpOfPlacement S) x.unframed
      way := S.obj x.way
      basedTangle := tangleEquiv (S.obj x.way)
      unframed_eq := congrArg S.obj x.unframed_eq
      based_eq := rfl }
  head _ := rfl
  slot := slot
  view x := by
    apply tangleEquiv_of_crop front rear
    have h : PushforwardFrame S.s.f x.way.w (S.obj x.way).w :=
      ⟨S.inner _, bare _⟩
    rw [← x.based_eq]
    exact h.unique (slot.symm ▸ pushforwardFrame_way x.way u) S.s.preservesOrientation.regular

def localRescaling (T : TangleCategory.TangleOperations) (p q : OrderedConfig) (u : DiskPlacement) :
    ActingPlacement p q :=
  ofUnaryPlacement (i := raised T p u) (j := raised T q u)
    (T.over (PlaneEquiv.place u) p.config q.config) u
    (T.over_eq _ _ _).1 (T.over_eq _ _ _).2
    (MovieMap.Boundary.ext (extendEnds_send T p u)) (MovieMap.Boundary.ext (extendEnds_send T q u))

end ActingPlacement

abbrev blank : TanglePresentation .nil .nil := TangleCategory.connector rfl

lemma blank_zero : blank.basedTangle.field = 0 := by
  change (MovieMap.connector (p := OrderedConfig.nil.orderedDiagram)
      (q := OrderedConfig.nil.orderedDiagram) rfl).field = _
  rw [connector_self, orderedDiagram_nil]; rfl

lemma placed_zero {u v : MovieMap.Boundary} (x : BasedTangle u v) (h : x.field = 0)
    (a : DiskPlacement) :
    (x.place a).field = 0 := by
  change a.strand x.field = _
  rw [h]; rfl

lemma blank_placed (a : DiskPlacement) : (blank.basedTangle.place a).field = 0 :=
  placed_zero _ blank_zero a

namespace ActingPlacement

variable {T : TangleCategory.TangleOperations} {J : Juxtaposition T}

def west (w : SidePlacement J .nil .nil p q i j) : ActingPlacement p q where
  front := i
  rear := j
  diskPlacement := w.bin.high
  action := slotR w.op blank.unframed
  moviePresentationObj x := w.join blank x
  head _ := rfl
  slot := w.slots.2
  view x := by
    rw [w.based_join]
    change (blank.basedTangle.place w.bin.low).field + (x.basedTangle.place w.bin.high).field = _
    rw [blank_placed, zero_add]

def east (w : SidePlacement J p q .nil .nil i j) : ActingPlacement p q where
  front := i
  rear := j
  diskPlacement := w.bin.low
  action := slotL w.op blank.unframed
  moviePresentationObj x := w.join x blank
  head _ := rfl
  slot := w.slots.1
  view x := by
    rw [w.based_join]
    change (x.basedTangle.place w.bin.low).field + (blank.basedTangle.place w.bin.high).field = _
    rw [blank_placed, add_zero]

lemma same_front (Z : ActingPlacement p q) (x : TanglePresentation p q) :
    PairedCategories.row Z.front = PairedCategories.row p := by
  rw [← orderedDiagram_row, BasedTangle.identityMapL (Z.view x)]
  exact BasedTangle.placeRow ..

lemma same_rear (Z : ActingPlacement p q) (x : TanglePresentation p q) :
    PairedCategories.row Z.rear = PairedCategories.row q := by
  rw [← orderedDiagram_row, BasedTangle.identityMapR (Z.view x)]
  exact BasedTangle.placeRow ..

lemma blank_left (Z : ActingPlacement p q) (x : TanglePresentation p q) (a : DiskPlacement) :
    Juxtaposed (blank.basedTangle.toTangle.place a.toPlanarRescaling)
      (x.basedTangle.toTangle.place Z.diskPlacement.toPlanarRescaling)
      (Z.showTanglePresentation x).basedTangle.toTangle := by
  have h : (blank.basedTangle.toTangle.place a.toPlanarRescaling).field = 0 := blank_placed a
  constructor
  · intro _ hx
    rw [h] at hx
    exact (hx rfl).elim
  · rw [h, zero_add]; exact Z.view x

lemma blank_right (Z : ActingPlacement p q) (x : TanglePresentation p q) (a : DiskPlacement) :
    Juxtaposed (x.basedTangle.toTangle.place Z.diskPlacement.toPlanarRescaling)
      (blank.basedTangle.toTangle.place a.toPlanarRescaling)
      (Z.showTanglePresentation x).basedTangle.toTangle := by
  have h := blank_placed a
  constructor
  · intro _ _ _ hx
    exact (hx (congrFun h _)).elim
  · erw [h, add_zero]; exact Z.view x

abbrev ActTangleFamily (Z : PathTime → ActingPlacement p q) (x : TanglePresentation p q) :=
  fun t => (Z t).showTanglePresentation x

lemma isSmoothFamily (Z : PathTime → ActingPlacement p q)
    (hz : IsDiskFamily (fun t => (Z t).diskPlacement))
    (x : TanglePresentation p q) : IsSmoothFamily (ActTangleFamily Z x) := by
  unfold IsSmoothFamily BasedTangle.curve
  change MovieMap.TangleFamily (fun t => ((Z (parametrize t)).moviePresentationObj
        x).basedTangle.field)
  simp only [view]
  exact x.basedTangle.curve_const.place hz

lemma isOpFamilyF (Z : PathTime → ActingPlacement p q)
    (hz : IsDiskFamily (fun t => (Z t).diskPlacement))
    (x : TanglePresentation p q) : isOpFamily (fun t => (Z t).action) :=
  isOpFamily_unary_of_wide _
    (of_planeEquiv hz (fun t => (Z t).slot))
    (x := fun _ => x.unframed) (.const _) (isSmoothFamily Z hz x).wide

def pathToIdentity (T : TangleCategory.TangleOperations) (Z : ActingPlacement p q) : PathTime → ActingPlacement p q
  | .lo => Z
  | .hi => home p q
  | .along t => localRescaling T p q (Z.diskPlacement.blend .one t)

lemma pathToIdentity_smooth (T : TangleCategory.TangleOperations) (Z : ActingPlacement p q) :
    IsDiskFamily (fun t => (pathToIdentity T Z t).diskPlacement) := by
  have eye (t) : (pathToIdentity T Z t).diskPlacement = Z.diskPlacement.blend .one t.pos := by
    cases t
    · exact (Z.diskPlacement.blend_left _).symm
    · exact (Z.diskPlacement.blend_right _).symm
    · rfl
  unfold IsDiskFamily
  simp only [Function.comp_def, eye, parametrize_pos]
  exact Z.diskPlacement.blend_plot _

end ActingPlacement
end Motion

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Lee.Diagram (OrientedBoundary)

open ResolutionCube MovieMap OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D L R : OrientedBoundary}

private lemma lead {x x' : Tangle A B} {y y' : Tangle C D} {z : Tangle L R}
    (h : Juxtaposed x' y' z) (k : Juxtaposed x y z)
    {a : TransportIso .special x x'} {b : TransportIso .special y y'}
    {l : x' = x} {r : y' = y}
    (hx : a.trans (align _ l) = identityIso _)
    (hy : b.trans (align _ r) = identityIso _) :
    (sideIsos h.left h.right a b).trans (h.baseChange _) = k.baseChange .special := by
  subst x' y'
  rw [align_self] at hx hy
  erw [trans_refl] at hx hy
  rw [hx, hy, sideIsos_identityIso]
  exact refl_trans _

lemma sideIso_one {x : Tangle A B} {y : Tangle C D} {z : Tangle L R}
    (h : Juxtaposed (x.place .one) (y.place .one) z) (k : Juxtaposed x y z) :
    sideIso h = k.baseChange .special :=
  lead _ _ (BaseChange.place_one ..) (BaseChange.place_one ..)

private lemma descend {S : CategoryTheory.BigradedDG.Morita.BundledCategory}
    {X Y X' Y' X'' Y'' : S.Obj}
    {a : S.Iso X X'} {b : S.Iso Y Y'}
    {c : S.Iso X' X''} {d : S.Iso Y' Y''}
    {f : S.cohomology X Y} {g : S.cohomology X' Y'} {k : S.cohomology X'' Y''}
    (u : Square a b f g)
    (v : Square (a.trans c) (b.trans d) f k) : Square c d g k := by
  have w := u.symm.trans v
  rwa [symm_trans_trans, symm_trans_trans] at w

lemma join_empty_left {e : Tangle A A} (l : A = nil) (he : e.field = 0) {x y : Tangle C D}
    (h : Juxtaposed (e.place .one) (x.place .one) x)
    (k : Juxtaposed (e.place .one) (y.place .one) y)
    (a : Motion.CubeHom x y) : JoinSquare h k (Motion.identityMap e) a a := by
  subst A
  cases show e = Tangle.empty from Tangle.ext he
  unfold JoinSquare
  rw [sideIso_one h (juxtaposed_left x), sideIso_one k (juxtaposed_left y)]
  refine descend (sideMaps_square h.left h.right
    (.one (BaseChange.strand .special Ends.empty)) (.refl a)) ?_
  erw [BaseChange.empty_left, BaseChange.empty_left]
  exact yLeft_square a

lemma join_empty_right {e : Tangle A A} (l : A = nil) (he : e.field = 0) {x y : Tangle C D}
    (h : Juxtaposed (x.place .one) (e.place .one) x)
    (k : Juxtaposed (y.place .one) (e.place .one) y)
    (a : Motion.CubeHom x y) : JoinSquare h k a (Motion.identityMap e) a := by
  subst A
  cases show e = Tangle.empty from Tangle.ext he
  unfold JoinSquare
  rw [sideIso_one h (juxtaposed_right x), sideIso_one k (juxtaposed_right y)]
  refine descend (sideMaps_square h.left h.right
    (.refl a) (.one (BaseChange.strand .special Ends.empty))) ?_
  erw [BaseChange.empty_right, BaseChange.empty_right]
  exact yRight_square a

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.Motion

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

namespace Motion

open ActingPlacement

lemma empty_boundary : OrderedConfig.nil.orderedDiagram.boundary = nil :=
  congrArg Boundary.boundary orderedDiagram_nil

def contractToId (u : DiskPlacement) : PathTime → DiskPlacement
  | .lo => u
  | .hi => .one
  | .along t => u.blend .one t

lemma contractToId_isTangleFamily (u : DiskPlacement) : IsDiskFamily (contractToId u) := by
  have eye (t) : contractToId u t = u.blend .one t.pos := by
    cases t
    · exact (u.blend_left _).symm
    · exact (u.blend_right _).symm
    · rfl
  unfold IsDiskFamily
  simp only [Function.comp_def, eye, parametrize_pos]
  exact u.blend_plot _

variable [HasMovieOperations] (E : DiskModel) [E.RespectsLayouts]
variable {p q i j : OrderedConfig} {x y : TanglePresentation p q}

omit [E.RespectsLayouts] in
private lemma ends_at_id (Z : ActingPlacement p q) (a : E.Hom x y)
    (T : TangleCategory.TangleOperations) :
    TransportSquare E.ordinary
      (fun t => (ActTangleFamily (pathToIdentity T Z) x t).unframed)
      (fun t => (ActTangleFamily (pathToIdentity T Z) y t).unframed)
      (E.ordinary.send Z.action (E.ordinaryMap a)) (E.ordinaryMap a) := by
  have u := TransportSquare.send (TransportSquare.const E.ordinary (E.ordinaryMap a))
    (fun t => (pathToIdentity T Z t).action)
    (isOpFamilyF _ (pathToIdentity_smooth T Z) x) (.const _) (.const _)
  erw [E.ordinary.self] at u
  exact u

lemma transportAlong_left (w : SidePlacement E.cubes.juxtaposition .nil .nil p q i j)
    (a : E.Hom x y) :
    TransportAlong E
      (ActTangleFamily (pathToIdentity E.placements.toTangleOperations (west w)) x)
      (ActTangleFamily (pathToIdentity E.placements.toTangleOperations (west w)) y)
      (E.sideMaps w (E.one blank) a) a where
  rings := by
    erw [E.c_sideMaps, E.C_one, E.ordinary.one_send₂]
    exact ends_at_id E (west w) a E.placements.toTangleOperations
  natural_withFixedEnds {A B} l r := by
    let z := pathToIdentity E.placements.toTangleOperations (west w)
    let u := contractToId w.bin.low
    intro f g jf jg
    refine NaturalAlong.join (u := fun t => (u t).toPlanarRescaling)
      (v := fun t => (z t).diskPlacement.toPlanarRescaling)
      (contractToId_isTangleFamily w.bin.low) (pathToIdentity_smooth _ _)
      (fun t => split_fixEnds ((z t).blank_left x (u t)) (l t) (r t))
      (fun t => split_fixEnds ((z t).blank_left y (u t)) (l t) (r t))
      (E.reducedMap (E.one blank)) (E.reducedMap a)
      (join_recode (DiskModel.RespectsLayouts.y_square w (E.one blank) a) _ _)
      (join_recode (h := (z .hi).blank_left x (u .hi))
        (h' := (z .hi).blank_left y (u .hi)) (c := E.reducedMap a) ?_ _ _) jf jg
    rw [E.P_one]
    exact join_empty_left empty_boundary blank_zero _ _ (E.reducedMap a)

lemma transportAlong_right (w : SidePlacement E.cubes.juxtaposition p q .nil .nil i j)
    (a : E.Hom x y) :
    TransportAlong E
      (ActTangleFamily (pathToIdentity E.placements.toTangleOperations (east w)) x)
      (ActTangleFamily (pathToIdentity E.placements.toTangleOperations (east w)) y)
      (E.sideMaps w a (E.one blank)) a where
  rings := by
    erw [E.c_sideMaps, E.C_one, E.ordinary.send₂_one]
    exact ends_at_id E (east w) a E.placements.toTangleOperations
  natural_withFixedEnds {A B} l r := by
    let z := pathToIdentity E.placements.toTangleOperations (east w)
    let u := contractToId w.bin.high
    intro f g jf jg
    refine NaturalAlong.join (u := fun t => (z t).diskPlacement.toPlanarRescaling)
      (v := fun t => (u t).toPlanarRescaling)
      (pathToIdentity_smooth _ _) (contractToId_isTangleFamily w.bin.high)
      (fun t => split_fixEnds ((z t).blank_right x (u t)) (l t) (r t))
      (fun t => split_fixEnds ((z t).blank_right y (u t)) (l t) (r t))
      (E.reducedMap a) (E.reducedMap (E.one blank))
      (join_recode (DiskModel.RespectsLayouts.y_square w a (E.one blank)) _ _)
      (join_recode (h := (z .hi).blank_right x (u .hi))
        (h' := (z .hi).blank_right y (u .hi)) (c := E.reducedMap a) ?_ _ _) jf jg
    rw [E.P_one]
    exact join_empty_right empty_boundary blank_zero _ _ (E.reducedMap a)

end Motion

namespace DiskModel

open Motion Motion.ActingPlacement

variable [HasMovieOperations] (E : DiskModel) [E.RespectsLayouts] [E.HasTraces] [IntervalOperations]
  {I : Type} {p q : OrderedConfig}

lemma y_left (e : SignedDisk.OrderedPair) (a : E.categories.MorphismFamily I p q) :
    E.connectors.Compare (E.categories.sideFamily e (E.categories.passive I
          (E.connectors.connector (p := .nil) (q := .nil) rfl)) a) a :=
  let w := SidePlacement.usual E.cubes.juxtaposition e .nil .nil p q
  let z := pathToIdentity E.placements.toTangleOperations (ActingPlacement.west w)
  Motion.compare E
    (fun t => ((z t).same_front a.sourceModel).trans ((z .lo).same_front a.sourceModel).symm)
    (fun t => ((z t).same_rear a.sourceModel).trans ((z .lo).same_rear a.sourceModel).symm)
    (isSmoothFamily z (pathToIdentity_smooth _ _) a.sourceModel)
    (isSmoothFamily z (pathToIdentity_smooth _ _) a.targetModel)
    (fun i => E.sideMaps w (E.one Motion.blank) (a.arrow i)) a.arrow
    (fun i => transportAlong_left E w (a.arrow i))

lemma y_right (e : SignedDisk.OrderedPair) (a : E.categories.MorphismFamily I p q) :
    E.connectors.Compare (E.categories.sideFamily e a (E.categories.passive I
          (E.connectors.connector (p := .nil) (q := .nil) rfl))) a :=
  let w := SidePlacement.usual E.cubes.juxtaposition e p q .nil .nil
  let z := pathToIdentity E.placements.toTangleOperations (ActingPlacement.east w)
  Motion.compare E
    (fun t => ((z t).same_front a.sourceModel).trans ((z .lo).same_front a.sourceModel).symm)
    (fun t => ((z t).same_rear a.sourceModel).trans ((z .lo).same_rear a.sourceModel).symm)
    (isSmoothFamily z (pathToIdentity_smooth _ _) a.sourceModel)
    (isSmoothFamily z (pathToIdentity_smooth _ _) a.targetModel)
    _ a.arrow (fun i => transportAlong_right E w (a.arrow i))

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
