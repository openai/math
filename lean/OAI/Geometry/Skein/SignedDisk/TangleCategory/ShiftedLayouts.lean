import OAI.Geometry.Skein.SignedDisk.TangleCategory.Coherence
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Interchange

/-!
The comparison for framed objects respects the unit, associator and interchange isomorphisms.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

open ResolutionCube

namespace DiskModel

variable (E : DiskModel) {x y z : TanglePresentation p q}

abbrev framedComplex (x : TanglePresentation p q) :
    WebComplexes .special (MovieMap.boundaryDegree p.orderedDiagram.boundary)
      (MovieMap.boundaryDegree q.orderedDiagram.boundary) :=
  TangleCategory.framedComplex E.cubes x.way

def cubeHom (a : E.Hom x y) : HomologyMap (E.framedComplex x) (E.framedComplex y) :=
  toCubeHom E.cubes _ _ a.2

def shiftMap (x : TanglePresentation p q) : HomologyMap x.reducedComplex (E.framedComplex x) :=
  E.framing.presentationShift x

lemma cubeHom_graded {a : E.Hom x y} {d} (h : E.categories.HasDegree d a) :
    CategoryTheory.BigradedDG.Morita.Homogeneous d (E.cubeHom a) :=
  (toCubeHom_gr _ _).mpr h.2

lemma shiftMap_cubeHom (a : E.Hom x y) :
    E.cubeHom a ⋄ E.shiftMap x = E.shiftMap y ⋄ E.reducedMap a :=
  (E.framing.readout_sig x y a.2).symm

lemma shiftMap_inv (x : TanglePresentation p q) :
    CategoryTheory.BigradedDG.Morita.IsInvertible (E.shiftMap x) :=
  E.framing.presentationShift_inv x

lemma shiftMap_centered (x : TanglePresentation p q) : HomogeneousInDegreeZero (E.shiftMap x) :=
  E.framing.presentationShift_centered x

lemma shiftMap_right (x : TanglePresentation p q)
    {u : WebComplexes .special (MovieMap.boundaryDegree p.orderedDiagram.boundary)
        (MovieMap.boundaryDegree q.orderedDiagram.boundary)}
    (a b : HomologyMap (E.framedComplex x) u) :
    a ⋄ E.shiftMap x = b ⋄ E.shiftMap x ↔ a = b :=
  E.framing.presentationShift_right x a b

omit [HasMovieOperations] in
private lemma centered_transport {I : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {x x' y y' : I}
    {i : A.cohomHom x x'} {j : A.cohomHom y y'} {a : A.cohomHom x y} {b : A.cohomHom x' y'}
    (hi : HomogeneousInDegreeZero i) (hj : HomogeneousInDegreeZero j)
      (inv : CategoryTheory.BigradedDG.Morita.IsInvertible j)
    (eqn : b ⋄ i = j ⋄ a) (hb : HomogeneousInDegreeZero b) : HomogeneousInDegreeZero a := by
  obtain ⟨k, hb⟩ := hb
  obtain ⟨l, hi⟩ := hi
  obtain ⟨m, hj⟩ := hj
  obtain ⟨_, h⟩ := inv
  refine ⟨-m+(k+l), ?_⟩
  rw [← CategoryTheory.BigradedDG.Morita.id_cohomComp a, ← h.2,
      CategoryTheory.BigradedDG.Morita.cohomComp_assoc, ← eqn]
  rw [show ((0, -m+(k+l)) : Degree) = -(0, m) + ((0, k) + (0, l)) by ext <;> simp]
  exact (inverse_gr h hj).mul (hb.mul hi)

lemma P_centered {a : E.Hom x y} (h : E.categories.HomogeneousAtZero a) :
    HomogeneousInDegreeZero (E.reducedMap a) := by
  obtain ⟨_, h⟩ := h
  exact centered_transport (E.shiftMap_centered x) (E.shiftMap_centered y) (E.shiftMap_inv y)
    (E.shiftMap_cubeHom a) ⟨_, E.cubeHom_graded (a := a) h⟩

lemma identification_square (a : E.Hom x y) {v : HomologyIso x.reducedComplex y.reducedComplex}
    {w : HomologyIso (E.framedComplex x) (E.framedComplex y)}
    (h : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square v w (E.shiftMap x) (E.shiftMap y))
    (p : E.reducedMap a = v.val) :
    E.cubeHom a = w.val := by
  rw [← E.shiftMap_right x, shiftMap_cubeHom, p, h.eqn]

lemma cube {a : E.Hom x y}
    {u v u' v' : WebComplexes .special (MovieMap.boundaryDegree p.orderedDiagram.boundary)
        (MovieMap.boundaryDegree q.orderedDiagram.boundary)}
    {l : HomologyIso u x.reducedComplex} {r : HomologyIso v y.reducedComplex}
    {l' : HomologyIso u' (E.framedComplex x)} {r' : HomologyIso v' (E.framedComplex y)}
    {f : HomologyMap u v} {f' : HomologyMap u' v'}
    {i : HomologyMap u u'} {j : HomologyMap v v'}
    (left : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square l l' i (E.shiftMap x))
    (right : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square r r' j (E.shiftMap y))
    (base : f' ⋄ i = j ⋄ f)
    (mint : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square l' r' f' (E.cubeHom a)) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square l r f (E.reducedMap a) := by
  have cancel {f g : HomologyMap u y.reducedComplex} (h : E.shiftMap y ⋄ f = E.shiftMap y ⋄ g) :
      f = g := (E.framing.presentationShift_left y _ _).mp h
  apply cancel
  rw [← CategoryTheory.BigradedDG.Morita.cohomComp_assoc, ← right.eqn,
      CategoryTheory.BigradedDG.Morita.cohomComp_assoc, ← base,
      ← CategoryTheory.BigradedDG.Morita.cohomComp_assoc, mint.eqn,
      CategoryTheory.BigradedDG.Morita.cohomComp_assoc, left.eqn, ← CategoryTheory.BigradedDG.Morita.cohomComp_assoc, shiftMap_cubeHom, CategoryTheory.BigradedDG.Morita.cohomComp_assoc]

lemma shiftMap_hX {u v : TanglePresentation q r} (a : E.Hom x y) (b : E.Hom u v) :
    MovieMap.stackMaps (E.cubeHom a) (E.cubeHom b) ⋄ MovieMap.stackMaps (E.shiftMap x)
      (E.shiftMap u) =
      MovieMap.stackMaps (E.shiftMap y) (E.shiftMap v) ⋄ MovieMap.stackMaps (E.reducedMap a)
        (E.reducedMap b) := by
  rw [← stackMaps_mul _ _ _ _ (.inr (E.shiftMap_centered x)), shiftMap_cubeHom, shiftMap_cubeHom,
    stackMaps_mul _ _ _ _ (.inl (E.shiftMap_centered v))]

lemma shiftMap_hY {u v : TanglePresentation r s} (w : SidePlacement E.cubes.juxtaposition p q r s i
      j)
    (a : E.Hom x y) (b : E.Hom u v) :
    MovieMap.sideMaps w.lo w.hi (E.cubeHom a) (E.cubeHom b) ⋄ MovieMap.sideMaps w.lo w.hi
      (E.shiftMap x) (E.shiftMap u) =
      MovieMap.sideMaps w.lo w.hi (E.shiftMap y) (E.shiftMap v) ⋄ MovieMap.sideMaps w.lo w.hi
        (E.reducedMap a) (E.reducedMap b) := by
  rw [← sideMaps_mul _ _ _ _ _ _ (.inr (E.shiftMap_centered x)), shiftMap_cubeHom, shiftMap_cubeHom,
    sideMaps_mul _ _ _ _ _ _ (.inl (E.shiftMap_centered v))]

lemma shiftMap_way (a : DiskTangle p q) :
    E.shiftMap (.ofWay a) = E.framing.shiftClass a := E.framing.presentationShift_ofWay a

omit [HasMovieOperations] in
lemma reducedTangle_inv {p q : MovieMap.Boundary} {s t : BasedTangle p q} (h : s = t) :
    (reducedTangleEq h).inv = (reducedTangleEq h.symm).val := by cases h; rfl

lemma shiftMap_eq (x : TanglePresentation p q) :
    E.shiftMap x = E.framing.shiftClass x.way ⋄ (reducedTangleEq x.based_eq.symm).val := by
  rw [shiftMap, FramingComparison.presentationShift, reducedTangle_inv]
  rfl

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

open ResolutionCube

namespace DiskModel
variable (E : DiskModel) {x y z : TanglePresentation p q}

section
attribute [local irreducible] DFunLike.coe CategoryTheory.BigradedDG.Morita.IndexedCategory.mul

class RespectsSide (E : DiskModel) : Prop where
  layoutComparison : ∃ M : LayoutComparison E.cubes, M.toFramingComparison = E.framing

/-- V-unit (turn in Hall notation). -/
def unitLayout (p : OrderedConfig) :
    HomologyIso (unitComplex .special (MovieMap.boundaryDegree p.orderedDiagram.boundary))
      (E.framedComplex (E.unitTangle p)) :=
  unitComparison E.cubes p

lemma shiftMap_unit (p : OrderedConfig) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (E.unitIso p) (E.unitLayout p)
      (identityMap _) (E.shiftMap (E.unitTangle p)) := by
  rw [CategoryTheory.BigradedDG.Morita.CohomologyIso.Square, shiftMap_eq]
  erw [CategoryTheory.BigradedDG.Morita.cohomComp_assoc]
  exact (CategoryTheory.BigradedDG.Morita.cohomComp_id _).trans (E.framing.unit_layoutIso p)

end

omit [HasMovieOperations] in
private lemma twisted {I : Type} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {a b c d : I}
    (f : CategoryTheory.BigradedDG.Morita.CohomologyIso A a b)
      (g : CategoryTheory.BigradedDG.Morita.CohomologyIso A c d) (h : A.cohomHom a c) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square f g h (g.val ⋄ h ⋄ f.inv) :=
  f.transportHom_square g h

section
attribute [local irreducible] DFunLike.coe CategoryTheory.BigradedDG.Morita.IndexedCategory.mul
omit [HasMovieOperations] in
lemma layoutIso_square {K : BallOperations} {T : TangleCategory.TangleOperations} (V : TangleAction K T webSector)
    (m : Composition V.juxtaposition p q r s i j)
    {a a' : DiskTangle p q} {b b' : DiskTangle r s}
    (f : HomologyMap (framedObject V a) (framedObject V a')) (g : HomologyMap (framedObject V b)
        (framedObject V b')) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (layoutIso V m a b) (layoutIso V m a' b')
      (CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.mapCohomology₂ (orient m) f g)
        (layoutMap V m f g) := by
  rw [layoutMap_eq]
  exact twisted ..

end

section
variable [IntervalOperations]

def stackLayout (x : TanglePresentation p q) (u : TanglePresentation q r) :
    HomologyIso (ResolutionCube.stack (E.framedComplex x) (E.framedComplex u))
      (E.framedComplex (E.stack x u)) :=
  layoutIso E.cubes (.stack ..) x.way u.way

lemma cubeHom_x {u v : TanglePresentation q r} (a : E.Hom x y) (b : E.Hom u v) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (E.stackLayout x u) (E.stackLayout y v)
      (MovieMap.stackMaps (E.cubeHom a) (E.cubeHom b)) (E.cubeHom (E.stackMaps a b)) :=
  layoutIso_square E.cubes (.stack ..) (a := x.way) (a' := y.way)
    (b := u.way) (b' := v.way) (E.cubeHom a) (E.cubeHom b)

attribute [local irreducible] DFunLike.coe CategoryTheory.BigradedDG.Morita.IndexedCategory.mul

lemma shiftMap_x (x : TanglePresentation p q) (u : TanglePresentation q r) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (E.stackPlacement.placementHomologyIso x u)
      (E.stackLayout x u)
      (MovieMap.stackMaps (E.shiftMap x) (E.shiftMap u)) (E.shiftMap (E.stack x u)) := by
  induction x using TanglePresentation.viaWay; induction u using TanglePresentation.viaWay
  rw [CategoryTheory.BigradedDG.Morita.CohomologyIso.Square, shiftMap_way, shiftMap_way,
      shiftMap_eq]
  erw [CategoryTheory.BigradedDG.Morita.cohomComp_assoc]
  exact E.framing.x_layoutIso _ _

end

section
variable {u v : TanglePresentation r s} (e : SignedDisk.OrderedPair)

abbrev path (E : DiskModel) (e : SignedDisk.OrderedPair) (p q r s : OrderedConfig) :=
  SidePlacement.usual E.cubes.juxtaposition e p q r s

local notation "w" => E.path e p q r s

def sideLayout (x : TanglePresentation p q) (u : TanglePresentation r s) :
    HomologyIso (ResolutionCube.juxtapose (w).lo (w).hi (E.framedComplex x) (E.framedComplex u))
      (E.framedComplex ((w).join x u)) :=
  layoutIso E.cubes (.beside e ..) x.way u.way

lemma cubeHom_y (a : E.Hom x y) (b : E.Hom u v) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (E.sideLayout e x u) (E.sideLayout e y v)
      (MovieMap.sideMaps (w).lo (w).hi (E.cubeHom a) (E.cubeHom b))
        (E.cubeHom (E.sideMaps w a b)) :=
  layoutIso_square E.cubes (.beside e ..) (a := x.way) (a' := y.way)
    (b := u.way) (b' := v.way) (E.cubeHom a) (E.cubeHom b)

attribute [local irreducible] DFunLike.coe CategoryTheory.BigradedDG.Morita.IndexedCategory.mul

lemma shiftMap_path (x : TanglePresentation p q) (u : TanglePresentation r s) :
    E.shiftMap ((w).join x u) = E.framing.shiftClass ((w).join x u).way := by
  rw [shiftMap_eq]
  exact CategoryTheory.BigradedDG.Morita.cohomComp_id _

lemma shiftMap_y [E.RespectsSide] (x : TanglePresentation p q) (u : TanglePresentation r s) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square ((w).placementHomologyIso x u) (E.sideLayout e x u)
      (MovieMap.sideMaps (w).lo (w).hi (E.shiftMap x) (E.shiftMap u))
        (E.shiftMap ((w).join x u)) := by
  induction x using TanglePresentation.viaWay; induction u using TanglePresentation.viaWay
  obtain ⟨M, h⟩ := RespectsSide.layoutComparison (E := E)
  rw [CategoryTheory.BigradedDG.Morita.CohomologyIso.Square, shiftMap_path, shiftMap_way,
      shiftMap_way, ←h]
  exact M.beside ..

end

lemma stackIso [E.RespectsSide] : E.RespectsLayouts where
  x_square a b :=
    E.cube (E.shiftMap_x ..) (E.shiftMap_x ..) (E.shiftMap_hX a b) (E.cubeHom_x a b)
  y_square w a b := by
    induction w using SidePlacement.usual_cases
    rename_i e
    exact E.cube (E.shiftMap_y ..) (E.shiftMap_y ..)
      (E.shiftMap_hY (E.path e ..) a b) (E.cubeHom_y _ a b)
  centered := E.P_centered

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

open ResolutionCube

namespace DiskModel
variable (E : DiskModel) {x y z : TanglePresentation p q}

attribute [local instance] laws

def cubeHomAlign {x y : TanglePresentation p q} (h : x = y) :
    HomologyIso (E.framedComplex x) (E.framedComplex y) :=
  h ▸ identityIso _

lemma align_square {x y : TanglePresentation p q} (h : x = y) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (TanglePresentation.align h)
      (E.cubeHomAlign h) (E.shiftMap x) (E.shiftMap y) := by
  cases h; exact .refl _

lemma recover {v : HomologyIso x.reducedComplex y.reducedComplex}
    {w w' : HomologyIso (E.framedComplex x) (E.framedComplex y)}
    (h : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square v w (E.shiftMap x) (E.shiftMap y))
    (k : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square v w' (E.shiftMap x) (E.shiftMap y)) :
    w = w' :=
  CategoryTheory.BigradedDG.Morita.CohomologyIso.unique ((E.shiftMap_right ..).mp
      (h.eqn.trans k.eqn.symm))

variable [IntervalOperations]

def cubeHomL (x : TanglePresentation p q) :
    HomologyIso (ResolutionCube.stack (unitComplex .special _) (E.framedComplex x))
      (E.framedComplex (E.stack (E.unitTangle p) x)) :=
  (stackIsos (E.unitLayout p) (identityIso _)).trans (E.stackLayout _ _)

def cubeHomR (x : TanglePresentation p q) :
    HomologyIso (ResolutionCube.stack (E.framedComplex x) (unitComplex .special _))
      (E.framedComplex (E.stack x (E.unitTangle q))) :=
  (stackIsos (identityIso _) (E.unitLayout q)).trans (E.stackLayout _ _)

def cubeHomLL (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    HomologyIso (ResolutionCube.stack (ResolutionCube.stack (E.framedComplex x) (E.framedComplex y))
        (E.framedComplex z)) (E.framedComplex (E.stack (E.stack x y) z)) :=
  (stackIsos (E.stackLayout _ _) (identityIso _)).trans (E.stackLayout _ _)

def cubeHomRR (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    HomologyIso (ResolutionCube.stack (E.framedComplex x) (ResolutionCube.stack (E.framedComplex y)
          (E.framedComplex z))) (E.framedComplex (E.stack x (E.stack y z))) :=
  (stackIsos (identityIso _) (E.stackLayout _ _)).trans (E.stackLayout _ _)

def framedLeftUnit (x : TanglePresentation p q) :
    HomologyIso (E.framedComplex (E.stack (E.unitTangle p) x)) (E.framedComplex x) :=
  (E.cubeHomL x).symm.trans (stackLeftUnitIso _)

def framedRightUnit (x : TanglePresentation p q) :
    HomologyIso (E.framedComplex (E.stack x (E.unitTangle q))) (E.framedComplex x) :=
  (E.cubeHomR x).symm.trans (stackRightUnitIso _)

def framedAssoc (x : TanglePresentation p q) (y : TanglePresentation q r)
    (z : TanglePresentation r s) :
    HomologyIso (E.framedComplex (E.stack (E.stack x y) z)) (E.framedComplex
        (E.stack x (E.stack y z))) :=
  (E.cubeHomLL x y z).symm.trans ((stackAssocIso _ _ _).trans (E.cubeHomRR x y z))

section

variable [E.HasTraces]

lemma cubeHom_leftUnitPath (x : TanglePresentation p q) :
    E.cubeHom (E.forward (E.leftUnitPath x)) = (E.framedLeftUnit x).val :=
  E.identification_square _ (((stackMaps_square (E.shiftMap_unit p) (.refl (E.shiftMap x))).trans
    (E.shiftMap_x _ _)).symm.trans (xLeft_square (E.shiftMap x))) (E.p_leftUnitPath x)

lemma cubeHom_rightUnitPath (x : TanglePresentation p q) :
    E.cubeHom (E.forward (E.rightUnitPath x)) = (E.framedRightUnit x).val :=
  E.identification_square _ (((stackMaps_square (.refl (E.shiftMap x)) (E.shiftMap_unit q)).trans
    (E.shiftMap_x _ _)).symm.trans (xRight_square (E.shiftMap x))) (E.p_rightUnitPath x)

lemma cubeHom_assocPath [E.RespectsLayouts] (x : TanglePresentation p q)
    (y : TanglePresentation q r) (z : TanglePresentation r s) :
    E.cubeHom (E.forward (E.assocPath x y z)) = (E.framedAssoc x y z).val := by
  have l := (stackMaps_square (E.shiftMap_x x y) (.refl (E.shiftMap z))).trans (E.shiftMap_x _ _)
  have r := (stackMaps_square (.refl (E.shiftMap x)) (E.shiftMap_x y z)).trans (E.shiftMap_x _ _)
  exact E.identification_square _ (l.symm.trans ((xAssoc_square ..).trans r)) (E.p_assocPath x y z)

end

variable {k : OrderedConfig} (W : Interchange E.cubes.juxtaposition p q r i j k)
  (x : TanglePresentation p q) (y : TanglePresentation q r) (u : TanglePresentation i j)
    (v : TanglePresentation j k)

def cubeHomWeft :
    HomologyIso (ResolutionCube.juxtapose W.l W.rgt (ResolutionCube.stack (E.framedComplex x)
          (E.framedComplex y)) (ResolutionCube.stack (E.framedComplex u) (E.framedComplex v)))
      (E.framedComplex (W.sideOfStacks E.stackPlacement x y u v)) :=
  (sideIsos W.l W.rgt (E.stackLayout x y) (E.stackLayout u v)).trans (E.sideLayout W.axis _ _)

def cubeHomWarp :
    HomologyIso (ResolutionCube.stack (ResolutionCube.juxtapose W.l W.m (E.framedComplex x)
          (E.framedComplex u)) (ResolutionCube.juxtapose W.m W.rgt (E.framedComplex y)
          (E.framedComplex v)))
      (E.framedComplex (W.stackOfSides E.stackPlacement x y u v)) :=
  (stackIsos (E.sideLayout W.axis x u) (E.sideLayout W.axis y v)).trans (E.stackLayout _ _)

lemma cubeHomCross [E.RespectsSide] :
    E.cubeHomAlign (W.meet E.stackPlacement x y u v) =
    (E.cubeHomWeft W x y u v).symm.trans
      ((interchangeIso W.l W.m W.rgt _ _ _ _).trans (E.cubeHomWarp W x y u v)) := by
  apply E.recover (E.align_square _)
  rw [W.braid_align]
  have l :=
    (sideMaps_square W.l W.rgt (E.shiftMap_x x y) (E.shiftMap_x u v)).trans
      (E.shiftMap_y W.axis _ _)
  have r :=
    (stackMaps_square (E.shiftMap_y W.axis x u) (E.shiftMap_y W.axis y v)).trans (E.shiftMap_x _ _)
  exact l.symm.trans ((crossXY_square _ _ _ _ _ _ _ (.inl (E.shiftMap_centered y))).trans r)

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
