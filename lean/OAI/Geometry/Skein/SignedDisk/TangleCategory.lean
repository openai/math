import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors
import OAI.Geometry.Skein.CylinderMovie.GradedAlgebra
import OAI.Geometry.Skein.SignedDisk.Generators.Cones
import OAI.Geometry.Skein.SignedDisk.Generators.MovieSpan
import OAI.Geometry.Skein.SignedDisk.TangleCategory.RescaledMovies
import OAI.Geometry.Skein.SignedDisk.TangleCategory.ShiftedLayouts
import OAI.Geometry.Skein.SignedDisk.TangleCategory.SnakeRelations
import OAI.Geometry.Skein.SignedDisk.Writhe

/-!
Shifting by the framing index realizes the two tangle categories with compatible products, cups and
caps.
-/

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open BallGerm CylinderMovie

attribute [local instance] isotopyAndCompression ballRealization hasMovieOperations

def tanglePlacements : TangleCategory.Placements Khovanov.SignedOperations.ballOperations :=
  Cylinder.movieRealization.placements Cylinder.labels_compatible.refl Cylinder.cylinderOperations

def Placement.cylinderComparison :
    BareComparison Cylinder.movieRealization cylinderCategory tanglePlacements :=
  Cylinder.movieRealization.bareComparison Cylinder.labels_compatible.refl
    Cylinder.cylinderOperations

end

end OAI.Geometry.Skein.SignedDisk

/-! Assign objects by shifting for framing. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk Skein.TangleCategory Skein

open OAI.Algebra.BigradedComplex ResolutionCube

variable {p q r s i j : OrderedConfig} {K : BallOperations} {T : TangleOperations}

abbrev framingShift (a : DiskTangle p q) : Degree := (0, -(tangleEquiv a).framingIndex)

structure ShiftedGenerators where
  framedObject {p q : OrderedConfig} (a : DiskTangle p q) : ZeroSector p q
  framingChange {p q : OrderedConfig} (a : DiskTangle p q) :
    (ZeroSector p q).ShiftedIso (reducedTangle (tangleEquiv a)) (framedObject a) (framingShift a)
  generates (p q : OrderedConfig) (z : ZeroSector p q) :
    Generators.GeneratedByCones framedObject z

def degreeShift {p q : OrderedConfig} : (ZeroSector p q).Shift :=
  webSector.shift p.boundaryList q.boundaryList

namespace ShiftedGenerators

variable (O : ShiftedGenerators)

def movieMap {a b : DiskTangle p q} (d : UnlabelledFilm K a b) :
    HomologyMap (O.framedObject a) (O.framedObject b) :=
  (O.framingChange b).val ⋄ (reduceMap (movieEquiv d).formalMap ⋄ (O.framingChange a).inv)

lemma movieMap_square {a b : DiskTangle p q} (d : UnlabelledFilm K a b) :
    O.movieMap d ⋄ (O.framingChange a).val =
      (O.framingChange b).val ⋄ reduceMap (movieEquiv d).formalMap := by
  unfold movieMap
  rw [CategoryTheory.BigradedDG.Morita.cohomComp_assoc,
      CategoryTheory.BigradedDG.Morita.cohomComp_assoc, (O.framingChange a).cancel.2,
      CategoryTheory.BigradedDG.Morita.cohomComp_id]

lemma movieMap_gr [FramingLaws] {a b : DiskTangle p q} (d : UnlabelledFilm K a b) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (TangleCategory.degree d.val) (O.movieMap d) := by
  have e : framingShift a = framingShift b :=
    congrArg (fun n => (0, -n)) (movieEquiv d).framingIndex_eq
  rw [show TangleCategory.degree d.val = framingShift b + ((0, (movieEquiv d).degree) + -framingShift a) by rw [degree_eq, e]; abel]
  exact (O.framingChange b).gr.mul (((movieEquiv d).mapAtBase_gr .special).mul
      (O.framingChange a).grInv)

end ShiftedGenerators

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! Bare ops and spin compatibility. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk Skein.TangleCategory Skein

open OAI.Algebra.BigradedComplex ResolutionCube

variable {p q r s i j : OrderedConfig} {K : BallOperations} {T : TangleOperations}

variable {J : Juxtaposition T}

lemma split_framingIndex [FramingLaws] {A B C D L R : OrientedBoundary} {u : MovieMap.Tangle A B}
    {v : MovieMap.Tangle C D}
    {z : MovieMap.Tangle L R} (s : Juxtaposed u v z) (h : u.HasBlackboardEnds)
      (k : v.HasBlackboardEnds) :
    z.framingIndex = u.framingIndex + v.framingIndex := by
  induction s using Juxtaposed.reduce with | step d => exact h.framingIndex_pair k d

abbrev unitTangle (T : TangleOperations) (p : OrderedConfig) : DiskTangle p p := T.unit p.config

lemma unitTangle_eq (T : TangleOperations) (p : OrderedConfig) :
    p.orderedDiagram.strand = tangleEquiv (unitTangle T p) := (tangleEquiv_unit T p).symm

abbrev stackTangles (J : Juxtaposition T) (a : DiskTangle p q) (b : DiskTangle q r) :
    DiskTangle p r :=
  (Composition.stack (J := J) p q r).act a b

lemma stackTangles_eq (J : Juxtaposition T) (a : DiskTangle p q) (b : DiskTangle q r) :
    (tangleEquiv a).stack (tangleEquiv b) AdjacentIntervals.mid = tangleEquiv
      (stackTangles J a b) :=
  (tangleEquiv_stack T a b).symm

lemma unitTangle_framingShift [FramingLaws] (T : TangleOperations) (p : OrderedConfig) :
    framingShift (unitTangle T p) = 0 := by
  rw [framingShift, ← unitTangle_eq]
  refine Prod.ext rfl ?_
  exact neg_eq_zero.mpr (p.orderedDiagram.ends.framingIndex_strand
      p.orderedDiagram.hasBlackboardEnds)

lemma framingShift_act [FramingLaws] (m : SignedDisk.Composition J p q r s i j) (a : DiskTangle p q)
    (b : DiskTangle r s) :
    framingShift (m.act a b) = framingShift a + framingShift b := by
  have spin :
      (tangleEquiv (m.act a b)).framingIndex = (tangleEquiv a).framingIndex +
        (tangleEquiv b).framingIndex := by
    cases m with
    | stack =>
      rw [← stackTangles_eq]
      exact (tangleEquiv a).hasBlackboardEnds.framingIndex_stack (tangleEquiv b).hasBlackboardEnds
        ((tangleEquiv a).rhs.trans (tangleEquiv b).lhs.symm) _
    | beside e =>
      exact (split_framingIndex (cat_split J e a b) ((tangleEquiv a).hasBlackboardEnds.place _)
          ((tangleEquiv b).hasBlackboardEnds.place _)).trans
        (congrArg₂ (· + ·) ((tangleEquiv a).hasBlackboardEnds.framingIndex_place _) ((tangleEquiv b).hasBlackboardEnds.framingIndex_place _))
  unfold framingShift
  rw [spin, neg_add]
  rfl

def reducedTangleUnitTangle (T : TangleOperations) (p : OrderedConfig) :
    HomologyIso (unitComplex .special (TangleCategory.boundaryDegree p))
      (reducedTangle (tangleEquiv (unitTangle T p))) :=
  (reducedTangleLine p.orderedDiagram).trans (reducedTangleEq (unitTangle_eq T p))

def reducedTangleLayoutIso (m : SignedDisk.Composition J p q r s i j) (a : DiskTangle p q)
    (b : DiskTangle r s) :
    HomologyIso ((TangleCategory.orient m).obj (reducedTangle (tangleEquiv a),
          reducedTangle (tangleEquiv b))) (reducedTangle (tangleEquiv (m.act a b))) :=
  by cases m with
  | stack => exact (reducedTangleStack (tangleEquiv a) (tangleEquiv b) AdjacentIntervals.mid).trans (reducedTangleEq (stackTangles_eq J a b))
  | beside e => exact reducedTangleCat J e a b

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk Skein.TangleCategory Skein

open OAI.Algebra.BigradedComplex ResolutionCube

variable {p q r s i j : OrderedConfig} {K : BallOperations} {T : TangleOperations}

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor

section

variable {A B C : CategoryTheory.BigradedDG.Morita.BundledCategory} (F : A.tensorProduct B ⥤₀ C)
  {x x' : A} {y y' : B} {z z' : C} {d e w : Degree}

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.toQuasiFunctor
  CategoryTheory.BigradedDG.Morita.IndexedCategory.identity

def mapShiftedIso₂
    (p : A.ShiftedIso x x' d)
    (q : B.ShiftedIso y y' e) :
    C.ShiftedIso (F.obj (x, y)) (F.obj (x', y')) (d+e) :=
  (q.map (F.toQuasiFunctor.right x)).trans (p.map (F.toQuasiFunctor.left y'))

lemma mapShiftedIso₂_val (p : A.ShiftedIso x x' d) (q : B.ShiftedIso y y' e) :
    (mapShiftedIso₂ F p q).val = mapCohomology₂ F p.val q.val :=
  (F.toQuasiFunctor.pair p.val q.val).trans
    (CategoryTheory.BigradedDG.Morita.toQuasiFunctor_cohomology F _ _ _)

def reindexShift (r : C.ShiftedIso z z' w) (h : w = d) :
    C.ShiftedIso z z' d :=
  ⟨r.val, r.inv, h ▸ r.gr, h ▸ r.grInv, r.cancel⟩

variable (b : C.Iso (F.obj (x, y)) z) (p : A.ShiftedIso x x' d)
  (q : B.ShiftedIso y y' e) (r : C.ShiftedIso z z' w) (h : w = d+e)

def shiftedLayout : C.Iso (F.obj (x', y')) z' :=
  (reindexShift ((mapShiftedIso₂ F p q).symm.trans (b.change.trans r)) (by rw [h]; abel)).iso

lemma shiftedLayout_val :
    (shiftedLayout F b p q r h).val ⋄ mapCohomology₂ F p.val q.val = r.val ⋄ b.val := by
  rw [← mapShiftedIso₂_val]
  change ((r.val ⋄ b.val) ⋄ (mapShiftedIso₂ F p q).inv) ⋄ _ = _
  rw [CategoryTheory.BigradedDG.Morita.cohomComp_assoc, (mapShiftedIso₂ F p q).cancel.2,
      CategoryTheory.BigradedDG.Morita.cohomComp_id]

end

namespace ShiftedGenerators

variable (O : ShiftedGenerators) [FramingLaws]

def unitIso (T : TangleOperations) (p : OrderedConfig) :
    HomologyIso (unitComplex .special (TangleCategory.boundaryDegree p))
      (O.framedObject (unitTangle T p)) :=
  (reducedTangleUnitTangle T p).trans (reindexShift (O.framingChange (unitTangle T p))
      (unitTangle_framingShift T p)).iso

variable {J : Juxtaposition T} (m : SignedDisk.Composition J p q r s i j) (a : DiskTangle p q)
  (b : DiskTangle r s)

def layoutIso :
    HomologyIso ((TangleCategory.orient m).obj (O.framedObject a, O.framedObject b))
      (O.framedObject (m.act a b)) :=
  shiftedLayout (TangleCategory.orient m) (reducedTangleLayoutIso m a b) (O.framingChange a)
    (O.framingChange b)
    (O.framingChange (m.act a b)) (framingShift_act m a b)

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.IndexedCategory.mul

lemma layoutIso_val :
    (O.layoutIso m a b).val ⋄ mapCohomology₂ (TangleCategory.orient m) (O.framingChange a).val
      (O.framingChange b).val =
      (O.framingChange (m.act a b)).val ⋄ (reducedTangleLayoutIso m a b).val :=
  shiftedLayout_val (TangleCategory.orient m) (reducedTangleLayoutIso m a b) (O.framingChange a)
    (O.framingChange b)
    (O.framingChange (m.act a b)) (framingShift_act m a b)

end ShiftedGenerators

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk Skein.TangleCategory Skein

open OAI.Algebra.BigradedComplex ResolutionCube

variable {p q r s i j : OrderedConfig} {K : BallOperations} {T : TangleOperations}

namespace ShiftedGenerators

variable (O : ShiftedGenerators) [FramingLaws] (K : BallOperations) (J : Juxtaposition T)

def plain : TangleAction K T webSector where
  juxtaposition := J
  obj := O.framedObject
  gen p q := Generators.GeneratedByCones.generates (O.generates p q)
  eval := O.movieMap
  loc := O.movieMap_gr
  unit := O.unitIso T
  chainIso m a b := (layoutIsoEquiv m _ _ _).symm (O.layoutIso m a b)

attribute [local irreducible] DFunLike.coe TangleCategory.orient

lemma plain_layoutIso (m : SignedDisk.Composition J p q r s i j) (a : DiskTangle p q)
    (b : DiskTangle r s) :
    TangleCategory.layoutIso (O.plain K J) m a b = O.layoutIso m a b :=
  (layoutIsoEquiv m _ _ _).apply_symm_apply (O.layoutIso m a b)

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.IndexedCategory.mul

lemma plain_layoutIso_val (m : SignedDisk.Composition J p q r s i j) (a : DiskTangle p q)
    (b : DiskTangle r s) :
    (TangleCategory.layoutIso (O.plain K J) m a b).val ⋄
      CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.mapCohomology₂
      (TangleCategory.orient m) (O.framingChange a).val (O.framingChange b).val =
      (O.framingChange (m.act a b)).val ⋄ (reducedTangleLayoutIso m a b).val := by
  rw [O.plain_layoutIso]
  exact O.layoutIso_val m a b

end ShiftedGenerators

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk Skein.TangleCategory Skein

open OAI.Algebra.BigradedComplex ResolutionCube

variable {p q r s i j : OrderedConfig} {K : BallOperations} {T : TangleOperations}

namespace ShiftedGenerators

variable (O : ShiftedGenerators) [FramingLaws] (K : BallOperations) (J : Juxtaposition T)

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.crossProduct
  CategoryTheory.BigradedDG.Morita.CohomologyMap.ofMap CategoryTheory.TwistedComplex.twisted
  CategoryTheory.BigradedDG.Morita.IndexedCategory.mul CategoryTheory.TwistedComplex.extendFunctor₂
  ShiftedGenerators.layoutIso reducedTangleStack reducedTangleCat

def framingComparison : FramingComparison (O.plain K J) where
  shiftMap a := (O.framingChange a).val
  inv_shiftMap a := ⟨_, (O.framingChange a).cancel⟩
  gr_shiftMap a := (O.framingChange a).gr
  moviePresentation d := O.movieMap_square d
  generates := O.generates
  stackObj := stackTangles_eq J
  stack a b := by
    as_aux_lemma => exact O.layoutIso_val (J := J) (.stack _ _ _) a b
  unitObj := unitTangle_eq T
  unit _ := rfl

def layoutComparison : LayoutComparison (O.plain K J) where
  toFramingComparison := O.framingComparison K J
  beside e a b := O.plain_layoutIso_val K J (.beside e _ _ _ _) a b

end ShiftedGenerators

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

namespace TangleCategory

open MovieMap SignedDisk Skein.TangleCategory Skein

def shiftedGenerators : ShiftedGenerators where
  framedObject a := degreeShift.obj (framingShift a) (reducedTangle (tangleEquiv a))
  framingChange a := degreeShift.iso _ _
  generates p q z := by
    let A := Classical.choice (Generators.generators p.orderedDiagram q.orderedDiagram)
    apply (A.gen_special z).bind
    intro i
    change Generators.GeneratedByCones _ (reducedTangle (A.tangle i))
    obtain ⟨a, h⟩ := (tangleEquiv (p := p) (q := q)).surjective (A.tangle i)
    rw [← h]
    exact .shift (.start a) (degreeShift.iso (framingShift a) (reducedTangle (tangleEquiv a))).symm

end TangleCategory

open _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory BallGerm CylinderMovie
attribute [local instance] Writhe.framingLaws

def tangleCategories :
    DiagramComparison Khovanov.SignedOperations.ballOperations tanglePlacements.toTangleOperations
      movieMaps :=
  (shiftedGenerators.framingComparison Khovanov.SignedOperations.ballOperations
      (layouts tanglePlacements.toTangleOperations)).categories

def markedRealization : LayoutComparison tangleCategories.tangleAction :=
  shiftedGenerators.layoutComparison Khovanov.SignedOperations.ballOperations
    (layouts tanglePlacements.toTangleOperations)

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam
variable [HasMovieOperations] {p q r s i j : OrderedConfig}

namespace DiskModel

variable (E : DiskModel)

lemma hasTraces [BallGerm.IsotopyAndCompression] : E.HasTraces where
  movieEquiv _ _ := hasTraceFamilies ..
  free j := degree_trace _ j

variable [IntervalOperations]

def cupDegree (x : TanglePresentation p q) := (CylinderMovie.degree (E.cupMovie x)).2

lemma degree_cup (x : TanglePresentation p q) :
    CylinderMovie.degree (E.cupMovie x) = (0, E.cupDegree x) :=
  Prod.ext (degree_z (E.cupMovie x)) rfl

variable [BallGerm.IsotopyAndCompression]

omit [IntervalOperations] [BallGerm.IsotopyAndCompression] in
private lemma degree_reseat {x y x' y' : boundaryTangles p q}
    (m : CylinderMovie.Movie E.coefficients x y)
    (e : x = x') (f : y = y') :
    CylinderMovie.degree (CupCap.castEndpoints m e f) = CylinderMovie.degree m := rfl

lemma degree_cap (x : TanglePresentation p q) :
    CylinderMovie.degree (E.capMovie x) = (0, -E.cupDegree x) := by
  have h := Isotopic.degree (CupCap.snakeIsotopies.zig_rescale E.coefficients x.unframed .thirds)
  unfold CupCap.zig at h
  rw [degree_splice, degree_trace, degree_reseat, degree_reseat] at h
  unfold concatPathClass at h
  rw [degree_pair, degree_pair, degree_idle, zero_add, add_zero] at h
  rw [eq_neg_of_add_eq_zero_left h, E.degree_cup x]
  simp

omit [BallGerm.IsotopyAndCompression] in
lemma cup_graded (x : TanglePresentation p q) :
    E.categories.HasDegree (0, E.cupDegree x) (E.cup x) :=
  E.degree_cup x ▸ E.ofUnmarkedMovie_graded _ _ (E.cupMovie x) rfl

lemma cap_graded (x : TanglePresentation p q) :
    E.categories.HasDegree (0, -E.cupDegree x) (E.cap x) :=
  E.degree_cap x ▸ E.ofUnmarkedMovie_graded _ _ (E.capMovie x) rfl

variable [E.HasTraces] [E.RespectsLayouts]
attribute [local instance] laws

def duality : E.categories.Duality E.stackCoherence where
  rev a := (reflected (.ofWay a)).way
  turn a := E.cupDegree (.ofWay a)
  cup a := E.cup (.ofWay a)
  cap a := E.cap (.ofWay a)
  cup_hasDegree a := E.cup_graded (.ofWay a)
  cap_hasDegree a := E.cap_graded (.ofWay a)
  cup_representedByMovie a :=
    E.ofUnmarkedMovie_representedByMovie _ _ (E.cupMovie (.ofWay a)) rfl
  cap_representedByMovie a :=
    E.ofUnmarkedMovie_representedByMovie _ _ (E.capMovie (.ofWay a)) rfl
  triangle a := by
    have h := E.zig (.ofWay a)
    rw [stackCoherence_assocPath, stackCoherence_right, stackCoherence_left] at h
    exact h
  triangle_rev a := by
    have h := E.zag (.ofWay a)
    rw [stackCoherence_assocPath, stackCoherence_left, stackCoherence_right] at h
    exact h

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory.DiskModel

noncomputable section

open BallGerm CylinderMovie
attribute [local instance] isotopyAndCompression ballRealization hasMovieOperations

def model : DiskModel where
  coefficients := Khovanov.SignedOperations.ballOperations
  cylinders := cylinderCategory
  placements := tanglePlacements
  movieModel := Cylinder.movieRealization
  cylinderIso := Placement.cylinderComparison
  cubes := tangleCategories.tangleAction
  framing := markedRealization.toFramingComparison

lemma model_respectsSide : model.RespectsSide :=
  ⟨⟨markedRealization, rfl⟩⟩

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory.DiskModel
