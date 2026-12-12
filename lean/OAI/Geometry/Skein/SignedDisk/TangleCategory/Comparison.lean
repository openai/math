import OAI.Geometry.Skein.CylinderMovie.FrameMonodromy
import OAI.Geometry.Skein.CylinderMovie.TraceSquares
import OAI.Geometry.Skein.SignedDisk.MovieMap.Reframing
import OAI.Geometry.Skein.SignedDisk.TangleCategory.FramingComparison
import OAI.Geometry.Skein.SignedDisk.TangleCategory.PairedArrows
import OAI.Geometry.Skein.SignedDisk.TangleCategory.SkeinProjection

/-!
The skein and diagram projections assign compatible maps to paths and placements of tangle
representatives.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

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

structure DiskModel [HasMovieOperations] where
  coefficients : BallOperations
  cylinders : TangleCategory.FilmComposition coefficients
  placements : Placements coefficients
  movieModel : CylinderModels coefficients
  cylinderIso : BareComparison movieModel cylinders placements
  cubes : TangleAction coefficients placements.toTangleOperations webSector
  framing : FramingComparison cubes

namespace DiskModel

variable (E : DiskModel) {x y z : TanglePresentation p q}

abbrev categories : PairedCategories :=
  ⟨E.coefficients, webSector, E.cylinders, E.placements, E.cubes⟩

abbrev ordinary : CylinderAlgebra .bare := E.movieModel.obj .bare

abbrev ordinaryIso := E.movieModel.skeinPresentation .bare

abbrev Hom (x y : TanglePresentation p q) := E.categories.HomPair x.way y.way

abbrev Pairing (x y : TanglePresentation p q) := E.categories.GeometricIso x.way y.way

def one (x : TanglePresentation p q) : E.Hom x x := E.categories.one _

def mul (a : E.Hom y z) (b : E.Hom x y) : E.Hom x z :=
  E.categories.comp a b

def ofMovie (d : MoviePresentation E.coefficients x y) : E.Hom x y :=
  E.categories.ofClearMovie d.clearFilm

def ordinaryMap (a : E.Hom x y) : E.ordinary.Hom x.unframed y.unframed :=
  Count.read E.cylinderIso x y a.1

def reducedMap (a : E.Hom x y) :
    HomologyMap (x.basedTangle.value .special) (y.basedTangle.value .special) :=
  E.framing.readout x y a.2

lemma joint {a b : E.Hom x y}
    (c : E.ordinaryMap a = E.ordinaryMap b) (p : E.reducedMap a = E.reducedMap b) :
    a = b :=
  Prod.ext ((Count.read E.cylinderIso x y).injective c)
    (E.framing.readout_injective x y p)

lemma C_one (x : TanglePresentation p q) :
    E.ordinaryMap (E.one x) = E.ordinary.one x.unframed :=
  Count.read_id E.cylinderIso x

lemma P_one (x : TanglePresentation p q) :
    E.reducedMap (E.one x) = identityMap _ :=
  E.framing.readout_one x

lemma C_mul (a : E.Hom y z) (b : E.Hom x y) :
    E.ordinaryMap (E.mul a b) = E.ordinaryMap a ⋄ E.ordinaryMap b :=
  Count.read_comp E.cylinderIso x y z a.1 b.1

lemma P_mul (a : E.Hom y z) (b : E.Hom x y) :
    E.reducedMap (E.mul a b) = E.reducedMap a ⋄ E.reducedMap b :=
  E.framing.readout_mul x y z a.2 b.2

lemma ordinaryMap_graded {a : E.Hom x y} {d} (h : E.categories.HasDegree d a) :
    CategoryTheory.BigradedDG.Morita.Homogeneous d (E.ordinaryMap a) :=
  (Count.homogeneous_iff_read E.cylinderIso d x y a.1).mp h.1

lemma C_run (d : MoviePresentation E.coefficients x y) :
    E.ordinaryMap (E.ofMovie d) = E.ordinaryIso.movieClass d.movie :=
  (Count.read_moviePresentation E.cylinderIso d).1

lemma P_run (d : MoviePresentation E.coefficients x y) :
    E.reducedMap (E.ofMovie d) = d.basedMovie.mapAtBase .special :=
  E.framing.readout_moviePresentation d

lemma ofMovie_graded (d : MoviePresentation E.coefficients x y) :
    E.categories.HasDegree (CylinderMovie.degree d.movie) (E.ofMovie d) := by
  rw [← (Count.read_moviePresentation E.cylinderIso d).2]
  exact E.categories.hasDegree_ofClearMovie d.clearFilm

lemma representedByMovie_run (d : MoviePresentation E.coefficients x y) :
    E.categories.RepresentedByMovie (E.ofMovie d) :=
  E.categories.representedByMovie_ofClearMovie d.clearFilm

lemma of_representedByMovie {a : E.Hom x y} (h : E.categories.RepresentedByMovie a) :
    ∃ d : MoviePresentation E.coefficients x y, E.ofMovie d = a := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨d, rfl⟩ := MoviePresentation.of_clear ‹_›
  exact ⟨d, rfl⟩

lemma run_idle (x : TanglePresentation p q) :
    E.ofMovie (.idle E.coefficients x) = E.one x := by
  apply E.joint
  · rw [C_run, C_one]; exact E.ordinaryIso.idle _
  · rw [P_run, P_one]; exact Tangle.mapAtBase_still _ _

lemma run_splice (a : MoviePresentation E.coefficients y z)
    (d : MoviePresentation E.coefficients x y) :
    E.ofMovie (a.splice d) = E.mul (E.ofMovie a) (E.ofMovie d) := by
  apply E.joint
  · rw [C_run, C_mul, C_run, C_run]; exact E.ordinaryIso.splice ..
  · rw [P_run, P_mul, P_run, P_run]
    exact Movie.mapAtBase_cat _ d.basedMovie.toMovie a.basedMovie.toMovie _

lemma run_motion (a d : MoviePresentation E.coefficients x y)
    (h : BallGerm.Motion .bare (ambientWeight (unframedBoundary p q).signature) a.movie.val
        d.movie.val) :
    E.ofMovie a = E.ofMovie d := by
  apply E.joint
  · rw [C_run, C_run]
    exact E.ordinaryIso.respectsRelations.motion h
  · rw [P_run, P_run]
    exact (a.deform d h).mapAtBase _

def forward (h : E.Pairing x y) : E.Hom x y := h.val

def inverse (h : E.Pairing x y) : E.Hom y x := h.inv

abbrev unitTangle := strand E.placements.toTangleOperations

abbrev stackPlacement [IntervalOperations] := StackPlacement.half E.placements.toTangleOperations

abbrev stack [IntervalOperations] (x : TanglePresentation p q) (y : TanglePresentation q r) :=
  E.stackPlacement.stack x y

section stack
variable [IntervalOperations]

def stackMaps {u v : TanglePresentation q r} (a : E.Hom x y) (b : E.Hom u v) :
    E.Hom (E.stack x u) (E.stack y v) :=
  E.categories.stackMaps a b

lemma c_stackMaps {u v : TanglePresentation q r} (a : E.Hom x y) (b : E.Hom u v) :
    E.ordinaryMap (E.stackMaps a b) =
      E.ordinary.send₂ (TangleCategory.vertical p q r .half) (E.ordinaryMap a) (E.ordinaryMap b) :=
  Count.read_stack (J := E.cubes.juxtaposition) E.cylinderIso _ _ _ _ a.1 b.1

end stack

section
variable {u v : TanglePresentation r s} (w : SidePlacement E.cubes.juxtaposition p q r s i j)

def sideMaps (a : E.Hom x y) (b : E.Hom u v) :
    E.Hom (w.join x u) (w.join y v) :=
  E.categories.act w.move a b

lemma c_sideMaps (a : E.Hom x y) (b : E.Hom u v) :
    E.ordinaryMap (E.sideMaps w a b) =
      E.ordinary.send₂ w.op (E.ordinaryMap a) (E.ordinaryMap b) :=
  Count.read_join E.cylinderIso w _ _ _ _ a.1 b.1

end

namespace CubeProduct
variable (D : PairedCategories) (m : Composition D.cubes.juxtaposition p q r s i j)
  {a b c : DiskTangle p q} {u v w : DiskTangle r s}
omit [HasMovieOperations]

lemma one (a : DiskTangle p q) (u : DiskTangle r s) :
    D.cubes.act m (D.cubes.one a) (D.cubes.one u) = D.cubes.one _ := by
  unfold TangleAction.act TangleAction.one
  rw [h₂_one]
  rw [CategoryTheory.BigradedDG.Morita.id_cohomComp]
  exact (D.cubes.chainIso m a u).inverse_laws.1

lemma mul (x : D.cubes.h b c) (y : D.cubes.h v w)
    (f : D.cubes.h a b) (g : D.cubes.h u v)
    (even : HomogeneousInDegreeZero y ∨ HomogeneousInDegreeZero f) :
    D.cubes.act m (x ⋄ f) (y ⋄ g) =
      D.cubes.act m x y ⋄ D.cubes.act m f g := by
  unfold TangleAction.act
  rw [h₂_mul _ _ _ _ _ even]
  simp only [CategoryTheory.BigradedDG.Morita.cohomComp_assoc]
  rw [← CategoryTheory.BigradedDG.Morita.cohomComp_assoc (D.cubes.chainIso m b v).inv,
      (D.cubes.chainIso m b v).inverse_laws.2, CategoryTheory.BigradedDG.Morita.id_cohomComp]

lemma gr {x : D.cubes.h a b} {y : D.cubes.h u v} {k l}
    (h : CategoryTheory.BigradedDG.Morita.Homogeneous k x)
      (g : CategoryTheory.BigradedDG.Morita.Homogeneous l y) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (k+l) (D.cubes.act m x y) := by
  unfold TangleAction.act
  simpa only [zero_add, add_zero] using (D.cubes.chainIso m b v).degree.mul
    ((h₂_gr (m.functor _) h g).mul (D.cubes.chainIso m a u).inv_degree)

end CubeProduct

namespace SkeinProduct
variable {A B C : Site} (m : TangleCategory.BinaryPlacement A B C)
  {a b c : A.obj} {u v w : B.obj}

lemma one (a : A.obj) (u : B.obj) :
    E.placements.two m (E.cylinders.id a) (E.cylinders.id u) = E.cylinders.id _ := by
  apply E.cylinderIso.read.injective
  rw [E.cylinderIso.binary, E.cylinderIso.id, E.cylinderIso.id, E.cylinderIso.id,
    CylinderAlgebra.send₂_one, CylinderAlgebra.send_one]
  rfl

lemma mul (x : TangleCategory.Hom E.coefficients b c) (y : TangleCategory.Hom E.coefficients v w)
    (f : TangleCategory.Hom E.coefficients a b) (g : TangleCategory.Hom E.coefficients u v)
    (even : (∃ k, Homogeneous (0, k) y) ∨ ∃ k, Homogeneous (0, k) f) :
    E.placements.two m (E.cylinders.comp x f) (E.cylinders.comp y g) =
      E.cylinders.comp (E.placements.two m x y) (E.placements.two m f g) := by
  apply E.cylinderIso.read.injective
  rw [E.cylinderIso.binary, E.cylinderIso.comp, E.cylinderIso.comp, E.cylinderIso.comp,
      E.cylinderIso.binary, E.cylinderIso.binary]
  simp only [E.cylinderIso.homogeneous_iff_read] at even
  exact ((E.movieModel.obj .bare).mul_send₂ (ordinaryBinary m) (p := castAct a) (q := castAct b)
      (q' := castAct c)
    (u := castAct u) (v := castAct v) (v' := castAct w) (E.cylinderIso.read x) (E.cylinderIso.read y)
    (E.cylinderIso.read f) (E.cylinderIso.read g) even.symm).symm

lemma gr {x : TangleCategory.Hom E.coefficients a b} {y : TangleCategory.Hom E.coefficients u v}
    {k l}
    (h : Homogeneous k x) (g : Homogeneous l y) :
    Homogeneous (k+l) (E.placements.two m x y) := by
  rw [E.cylinderIso.homogeneous_iff_read] at *
  rw [E.cylinderIso.binary]
  exact E.ordinary.send₂_gr _ h g

lemma gr_one {M : Manifold.Collars.CollaredPiece 2} {p : TangleCategory.BoundaryPoints M}
    (x : TangleCategory.Tangle M p) :
    Homogeneous 0 (E.cylinders.id x) := by
  rw [E.cylinderIso.homogeneous_iff_read, E.cylinderIso.id]
  exact CategoryTheory.BigradedDG.Morita.IndexedCategory.one_degree ..

lemma gr_mul {M : Manifold.Collars.CollaredPiece 2} {p : TangleCategory.BoundaryPoints M}
    {a b c : TangleCategory.Tangle M p}
    {x : TangleCategory.Hom E.coefficients b c} {y : TangleCategory.Hom E.coefficients a b} {k l}
    (h : Homogeneous k x) (g : Homogeneous l y) :
    Homogeneous (k+l) (E.cylinders.comp x y) := by
  rw [E.cylinderIso.homogeneous_iff_read] at *
  rw [E.cylinderIso.comp]
  exact h.mul g

end SkeinProduct

lemma representedByMovie_one (x : TanglePresentation p q) :
    E.categories.RepresentedByMovie (E.one x) := by
  rw [← E.run_idle x]
  exact E.representedByMovie_run _

lemma representedByMovie_mul {a : E.Hom y z} {b : E.Hom x y}
    (ha : E.categories.RepresentedByMovie a) (hb : E.categories.RepresentedByMovie b) :
    E.categories.RepresentedByMovie (E.mul a b) := by
  obtain ⟨_, rfl⟩ := E.of_representedByMovie ha
  obtain ⟨_, rfl⟩ := E.of_representedByMovie hb
  rw [← E.run_splice]
  exact E.representedByMovie_run _

lemma laws_of_moves
    (moves : ∀ {p q r s i j : OrderedConfig} (m : Composition E.categories.cubes.juxtaposition p q r
          s i j)
      {a b : DiskTangle p q} {u v : DiskTangle r s} {f : E.categories.HomPair a b}
        {g : E.categories.HomPair u v},
      E.categories.RepresentedByMovie f → E.categories.RepresentedByMovie g → E.categories.RepresentedByMovie (E.categories.act m f g)) :
    E.categories.Laws where
  one_representedByMovie a := E.representedByMovie_one (.ofWay a)
  comp_representedByMovie {_ _ a b c _ _} :=
    E.representedByMovie_mul (x := .ofWay a) (y := .ofWay b) (z := .ofWay c)
  act_representedByMovie := moves
  act_one m a u :=
    Prod.ext (SkeinProduct.one E m.actual a u) (CubeProduct.one E.categories m a u)
  act_comp {_ _ _ _ _ _} m {_ _ _ _ _ _} g k f h even := by
    apply Prod.ext
    · refine SkeinProduct.mul E m.actual g.1 k.1 f.1 h.1 ?_
      rcases even with ⟨_,h⟩ | ⟨_,h⟩
      · exact .inl ⟨_, h.1⟩
      · exact .inr ⟨_, h.1⟩
    · refine CubeProduct.mul E.categories m g.2 k.2 f.2 h.2 ?_
      rcases even with ⟨_,h⟩ | ⟨_,h⟩
      · exact .inl ⟨_, h.2⟩
      · exact .inr ⟨_, h.2⟩
  one_hasDegree a := ⟨SkeinProduct.gr_one E a, CategoryTheory.BigradedDG.Morita.IndexedCategory.one_degree ..⟩
  comp_hasDegree h g := ⟨SkeinProduct.gr_mul E h.1 g.1, h.2.mul g.2⟩
  act_hasDegree {_ _ _ _ _ _} m {_ _ _ _ _ _ _ _} h g := ⟨SkeinProduct.gr E m.actual h.1 g.1, CubeProduct.gr E.categories m h.2 g.2⟩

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

open MovieMap SignedDisk Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam
variable [HasMovieOperations] {p q r s i j : OrderedConfig}

namespace DiskModel

variable (E : DiskModel) {x y z : TanglePresentation p q}

/-- Reading the geometric path. -/
def pathMap (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) : E.Hom x y :=
  E.ofMovie (.track _ x y j)

lemma c_pathMap (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    E.ordinaryMap (E.pathMap x y j) = E.ordinary.trace j := by
  rw [pathMap, C_run]
  exact (E.ordinaryIso.trace_flattened j.flattenEnds j.flattenEnds_constantNearEnds).trans
    (E.ordinary.flattenEnds j)

lemma p_pathMap (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    E.reducedMap (E.pathMap x y j) =
      ((walk x y j).isotopy.transportAtBase .special).val := by
  rw [pathMap, P_run, Isotopy.transportAtBase_val]
  rfl

lemma pathMap_const (x : TanglePresentation p q) :
    E.pathMap x x (.constant _) = E.one x := by
  rw [pathMap, moviePresentation_stationary, run_idle]
  intro; rfl

/-- Geometric inputs for tracing. -/
class HasTraces (E : DiskModel) : Prop where
  movieEquiv (p q : OrderedConfig) : HasTraceFamilies E.coefficients (unframedBoundary p q).signature
  free {p q : OrderedConfig} {x y : boundaryTangles p q}
    (j : ObjectPath x y) : CylinderMovie.degree (j.trace E.coefficients) = 0

variable [E.HasTraces]

lemma pathMap_degree_zero (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    E.categories.HasDegree 0 (E.pathMap x y j) := by
  rw [← HasTraces.free (E := E) j]
  exact E.ofMovie_graded (.track _ x y j)

lemma pathMap_square {w : TanglePresentation p q} {a : ObjectPath x.unframed y.unframed}
    {b : ObjectPath y.unframed w.unframed}
    {c : ObjectPath x.unframed z.unframed} {d : ObjectPath z.unframed w.unframed}
    (h : Square a b c d) :
    E.mul (E.pathMap y w b) (E.pathMap x y a) =
      E.mul (E.pathMap z w d) (E.pathMap x z c) := by
  unfold pathMap
  rw [← run_splice, ← run_splice]
  exact E.run_motion _ _ (h.motion (HasTraces.movieEquiv p q))

def pathModel (p q : OrderedConfig) : PathAction (unframedBoundary p q) where
  Hom x y := E.Hom (.ofUnframed x) (.ofUnframed y)
  id x := E.one (.ofUnframed x)
  mul := E.mul
  left := E.categories.one_comp
  right := E.categories.comp_one
  assoc := E.categories.comp_assoc
  transport {x y} := E.pathMap (.ofUnframed x) (.ofUnframed y)
  constant x := E.pathMap_const (.ofUnframed x)
  square {x y z w} := E.pathMap_square (x := .ofUnframed x) (y := .ofUnframed y) (z := .ofUnframed z) (w := .ofUnframed w)

/-- Change from `TanglePresentation` arrows to `PathAction` arrows. -/
def transportPair (x y : TanglePresentation p q) :
    E.Hom x y ≃ (E.pathModel p q).Hom x.unframed y.unframed :=
  Equiv.cast (congrArg₂ E.categories.HomPair x.unframed_eq.symm y.unframed_eq.symm)

lemma transportPair_one (x : TanglePresentation p q) :
    E.transportPair x x (E.one x) = (E.pathModel p q).id x.unframed := by
  induction x using TanglePresentation.viaUnframed; rfl

lemma transportPair_mul (a : E.Hom y z) (b : E.Hom x y) :
    E.transportPair x z (E.mul a b) =
      (E.pathModel p q).mul (E.transportPair y z a) (E.transportPair x y b) := by
  induction x using TanglePresentation.viaUnframed
  induction y using TanglePresentation.viaUnframed
  induction z using TanglePresentation.viaUnframed
  rfl

lemma transportPair_pathMap (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    E.transportPair x y (E.pathMap x y j) = (E.pathModel p q).transport j := by
  induction x using TanglePresentation.viaUnframed
  induction y using TanglePresentation.viaUnframed
  rfl

def pathIso (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    E.Pairing x y where
  val := E.pathMap x y j
  inv := E.pathMap y x j.reverse
  val_inv := by
    change E.mul _ _ = E.one y
    apply (E.transportPair y y).injective
    rw [transportPair_mul, transportPair_one, transportPair_pathMap, transportPair_pathMap]
    exact (E.pathModel p q).uncancels j
  inv_val := by
    change E.mul _ _ = E.one x
    apply (E.transportPair x x).injective
    rw [transportPair_mul, transportPair_one, transportPair_pathMap, transportPair_pathMap]
    exact (E.pathModel p q).cancels j
  hasDegree := E.pathMap_degree_zero ..
  hasDegreeInv := E.pathMap_degree_zero ..
  representedByMovie := E.representedByMovie_run (.track _ x y j)
  representedByMovieInv := E.representedByMovie_run (.track _ y x j.reverse)

lemma forward_pathIso (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    E.forward (E.pathIso x y j) = E.pathMap x y j := rfl

lemma inverse_pathIso (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    E.inverse (E.pathIso x y j) = E.pathMap y x j.reverse := rfl

lemma paired_of_linked (x y : TanglePresentation p q) (h : Isotopic x.basedTangle y.basedTangle) :
    Nonempty (E.Pairing x y) :=
  ⟨E.pathIso x y ((nonempty_objectPath_iff_isotopic x y).mpr h).some⟩

lemma geometricIso_of_linked {a b : DiskTangle p q} (h : Isotopic (tangleEquiv a) (tangleEquiv b)) :
    Nonempty (E.categories.GeometricIso a b) :=
  E.paired_of_linked (.ofWay a) (.ofWay b) h

/-- Naturality criterion. -/
abbrev Commutes {w : TanglePresentation p q} (hx : E.Pairing x z) (hy : E.Pairing y w)
    (a : E.Hom x y) (b : E.Hom z w) : Prop :=
  PairedCategories.Square hx hy a b

omit [E.HasTraces] in
lemma commutes {w : TanglePresentation p q} {hx : E.Pairing x z} {hy : E.Pairing y w}
    {a : E.Hom x y} {b : E.Hom z w}
    (c : E.ordinaryMap (E.forward hy) ⋄ E.ordinaryMap a = E.ordinaryMap b ⋄ E.ordinaryMap
        (E.forward hx))
    (p : E.reducedMap (E.forward hy) ⋄ E.reducedMap a = E.reducedMap b ⋄ E.reducedMap
        (E.forward hx)) :
    E.Commutes hx hy a b := by
  show E.mul (E.forward hy) a = E.mul b (E.forward hx)
  exact E.joint (by rw [C_mul, C_mul];exact c) (by rw [P_mul, P_mul];exact p)

omit [E.HasTraces] in
def trans [E.categories.Laws] (a : E.Pairing x y) (b : E.Pairing y z) :
    E.Pairing x z := a.trans b

omit [E.HasTraces] in
lemma forward_trans [E.categories.Laws] (a : E.Pairing x y) (b : E.Pairing y z) :
    E.forward (E.trans a b) = E.mul (E.forward b) (E.forward a) :=
  rfl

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

open MovieMap SignedDisk Skein.TangleCategory
open FramedFamily hiding ModelSpace
open CylinderMovie PhasedTangle

open OAI.Algebra.BigradedComplex CylinderReparam
open ResolutionCube
variable {p q r s i j : OrderedConfig}

abbrev TanglePresentation.reducedComplex (x : TanglePresentation p q) :=
  x.basedTangle.value .special

variable {T : TangleOperations} {J : Juxtaposition T}
namespace SidePlacement

variable (w : SidePlacement J p q r s i j)

include w
lemma lo :
    MovieMap.boundaryDegree i.orderedDiagram.boundary = MovieMap.boundaryDegree p.orderedDiagram.boundary +
      MovieMap.boundaryDegree r.orderedDiagram.boundary := by
  rw [← w.west]
  exact gd

lemma hi :
    MovieMap.boundaryDegree j.orderedDiagram.boundary = MovieMap.boundaryDegree q.orderedDiagram.boundary +
      MovieMap.boundaryDegree s.orderedDiagram.boundary := by
  rw [← w.east]
  exact gd

lemma split (x : TanglePresentation p q) (y : TanglePresentation r s) :
    Juxtaposed
      (x.basedTangle.toTangle.place w.bin.low.toPlanarRescaling)
      (y.basedTangle.toTangle.place w.bin.high.toPlanarRescaling)
      (w.join x y).basedTangle.toTangle :=
  ⟨x.basedTangle.separates y.basedTangle w.bin, w.based_join x y⟩

omit w

def placementHomologyIso (x : TanglePresentation p q) (y : TanglePresentation r s) :
    HomologyIso (ResolutionCube.juxtapose w.lo w.hi x.reducedComplex y.reducedComplex)
      (w.join x y).reducedComplex :=
  (sideIsos w.lo w.hi
    (BaseChange.place _ x.basedTangle.toTangle w.bin.low.toPlanarRescaling)
    (BaseChange.place _ y.basedTangle.toTangle w.bin.high.toPlanarRescaling)).trans ((w.split x y).baseChange _)

end SidePlacement

def StackPlacement.placementHomologyIso [IntervalOperations] {g : CylinderReparam.OrderedPair}
    (b : StackPlacement g)
    (x : TanglePresentation p q) (y : TanglePresentation q r) :
    HomologyIso (ResolutionCube.stack x.reducedComplex y.reducedComplex) (b.stack x y).reducedComplex :=
  BaseChange.stack _ x.basedTangle.toTangle y.basedTangle.toTangle
    (x.basedTangle.rhs.trans y.basedTangle.lhs.symm) b.tray

variable [HasMovieOperations]

namespace DiskModel

variable (E : DiskModel) {x y z : TanglePresentation p q}

class RespectsLayouts (E : DiskModel) : Prop where
  x_square [IntervalOperations] {p q r : OrderedConfig} {x y : TanglePresentation p q} {u v : TanglePresentation q r}
      (a : E.Hom x y) (b : E.Hom u v) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (E.stackPlacement.placementHomologyIso x u) (E.stackPlacement.placementHomologyIso y v)
      (MovieMap.stackMaps (E.reducedMap a) (E.reducedMap b)) (E.reducedMap (E.stackMaps a b))
  y_square {p q r s i j : OrderedConfig} {x y : TanglePresentation p q} {u v : TanglePresentation r s}
      (w : SidePlacement E.cubes.juxtaposition p q r s i j)
      (a : E.Hom x y) (b : E.Hom u v) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (w.placementHomologyIso x u) (w.placementHomologyIso y v)
      (MovieMap.sideMaps w.lo w.hi (E.reducedMap a) (E.reducedMap b)) (E.reducedMap (E.sideMaps w a b))
  centered {p q : OrderedConfig} {x y : TanglePresentation p q} {a : E.Hom x y} :
    E.categories.HomogeneousAtZero a → HomogeneousInDegreeZero (E.reducedMap a)

section stack
variable [IntervalOperations] {u v : TanglePresentation q r}
variable (a : MoviePresentation E.coefficients x y) (d : MoviePresentation E.coefficients u v)

lemma P_run_stack {g : CylinderReparam.OrderedPair} (b : StackPlacement g) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (b.placementHomologyIso x u) (b.placementHomologyIso y v)
      (MovieMap.stackMaps (E.reducedMap (E.ofMovie a)) (E.reducedMap (E.ofMovie d)))
      (E.reducedMap (E.ofMovie (a.stack d b))) := by
  rw [P_run, P_run, P_run]
  exact a.basedMovie.toMovie.mapAtBase_stack _ d.basedMovie.toMovie
    (a.basedMovie.rhs.trans d.basedMovie.lhs.symm) b.tray

lemma C_run_stack {g : CylinderReparam.OrderedPair} (b : StackPlacement g) :
    E.ordinaryMap (E.ofMovie (a.stack d b)) =
      E.ordinary.send₂ (TangleCategory.vertical p q r g) (E.ordinaryMap (E.ofMovie a))
        (E.ordinaryMap (E.ofMovie d)) := by
  rw [C_run, C_run, C_run]
  exact E.ordinaryIso.pair (TangleCategory.vertical p q r g) a.movie d.movie

variable [E.RespectsLayouts]

lemma run_stack :
    E.ofMovie (a.stack d E.stackPlacement) = E.stackMaps (E.ofMovie a) (E.ofMovie d) := by
  apply E.joint
  · rw [C_run_stack, c_stackMaps]
  · exact (E.P_run_stack a d _).unique (RespectsLayouts.x_square ..)

lemma representedByMovie_stackMaps {a : E.Hom x y} {b : E.Hom u v}
    (ha : E.categories.RepresentedByMovie a) (hb : E.categories.RepresentedByMovie b) :
    E.categories.RepresentedByMovie (E.stackMaps a b) := by
  obtain ⟨_, rfl⟩ := E.of_representedByMovie ha
  obtain ⟨_, rfl⟩ := E.of_representedByMovie hb
  rw [← E.run_stack]
  exact E.representedByMovie_run _

end stack

section join
variable {u v : TanglePresentation r s} (w : SidePlacement E.cubes.juxtaposition p q r s i j)
variable (a : MoviePresentation E.coefficients x y) (d : MoviePresentation E.coefficients u v)

lemma P_run_join :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (w.placementHomologyIso x u) (w.placementHomologyIso y v)
      (MovieMap.sideMaps w.lo w.hi (E.reducedMap (E.ofMovie a)) (E.reducedMap (E.ofMovie d)))
      (E.reducedMap (E.ofMovie (a.join d w))) := by
  rw [P_run, P_run, P_run]
  have h := sideMaps_square w.lo w.hi
    (a.basedMovie.mapAtBase_place .special w.bin.low.toPlanarRescaling)
    (d.basedMovie.mapAtBase_place .special w.bin.high.toPlanarRescaling)
  exact h.trans ((w.split x u).mapAtBase _ (w.split y v) _ _
    (a.join d w).basedMovie.toMovie
    (Movie.lower.separatedAtEachTime (a.basedMovie.separates d.basedMovie w.bin)) rfl)

lemma C_run_join :
    E.ordinaryMap (E.ofMovie (a.join d w)) =
      E.ordinary.send₂ w.op (E.ordinaryMap (E.ofMovie a)) (E.ordinaryMap (E.ofMovie d)) := by
  rw [C_run, C_run, C_run]
  exact E.ordinaryIso.pair w.op a.movie d.movie

variable [E.RespectsLayouts]

lemma run_join :
    E.ofMovie (a.join d w) = E.sideMaps w (E.ofMovie a) (E.ofMovie d) := by
  apply E.joint
  · rw [C_run_join, c_sideMaps]
  · exact (E.P_run_join w a d).unique (RespectsLayouts.y_square ..)

lemma representedByMovie_sideMaps {a : E.Hom x y} {b : E.Hom u v}
    (ha : E.categories.RepresentedByMovie a) (hb : E.categories.RepresentedByMovie b) :
    E.categories.RepresentedByMovie (E.sideMaps w a b) := by
  obtain ⟨_, rfl⟩ := E.of_representedByMovie ha
  obtain ⟨_, rfl⟩ := E.of_representedByMovie hb
  rw [← E.run_join]
  exact E.representedByMovie_run _

end join

variable [E.RespectsLayouts]

lemma laws : E.categories.Laws := by
  apply E.laws_of_moves
  intro p q r s i j m a b u v f g hf hg
  cases m with
  | stack =>
    let := intervalActions
    exact E.representedByMovie_stackMaps (x := .ofWay a) (y := .ofWay b)
      (u := .ofWay u) (v := .ofWay v) hf hg
  | beside e =>
    exact E.representedByMovie_sideMaps (x := .ofWay a) (y := .ofWay b)
      (u := .ofWay u) (v := .ofWay v)
      (.usual _ e ..) hf hg

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Filter CylinderMovie
open Projection
open Manifold.Gluing Manifold.Cutting
open MovieMap SignedDisk Skein.TangleCategory PhasedTangle CylinderReparam OAI.Algebra.BigradedComplex
open WeightedTangle.DiskComposition
variable {p q r s : OrderedConfig}

variable {x y : TanglePresentation p q}

/-- Positive-determinant change of framing. -/
private def EquivalentFrames (x y : TanglePresentation p q) : Prop :=
  ReframedTangle x.basedTangle.toTangle y.basedTangle.toTangle

private def frameIso (h : EquivalentFrames x y) : HomologyIso x.reducedComplex y.reducedComplex :=
  ReframedTangle.isoAtBase .special h

private lemma frameIso_refl (x : TanglePresentation p q) :
    frameIso (ReframedTangle.refl x.basedTangle.toTangle : EquivalentFrames x x) =
    identityIso x.reducedComplex := ReframedTangle.isoAtBase_refl .special _

lemma tanglePresentation_mask {x y : TanglePresentation p q}
    (h : EquivalentFramings x.unframed y.unframed) :
    ReframedTangle x.basedTangle.toTangle y.basedTangle.toTangle := by
  rw [← x.rods_unframed, ← y.rods_unframed]
  show EquivalentFields (tangleChart.extend x.unframed.flat.field.frame)
    (tangleChart.extend y.unframed.flat.field.frame)
  intro z
  by_cases m : z ∈ range tangleChart.map
  · obtain ⟨w, rfl⟩ := m
    rw [CoordinateChart.extend_eq, CoordinateChart.extend_eq]
    obtain ⟨L, p, e⟩ := h w
    refine ⟨(TangleCategory.planeEquiv.toLinearEquiv : _ →ₗ[ℝ] _) ∘ₗ L ∘ₗ
        (TangleCategory.planeEquiv.toLinearEquiv.symm : _ →ₗ[ℝ] _), ?_, fun v => ?_⟩
    · rwa [LinearMap.det_conj]
    obtain ⟨t, rfl⟩ := tangleChart.tangentEquiv.surjective v
    rw [transportConormal_eq, transportConormal_eq, e]
    change _ = TangleCategory.planeEquiv (L (TangleCategory.planeEquiv.symm
          (TangleCategory.planeEquiv _)))
    rw [TangleCategory.planeEquiv.symm_apply_apply]
  rw [CoordinateChart.extend_off _ _ m, CoordinateChart.extend_off _ _ m]
  exact .refl _

lemma masked_motion {A B} {u v : MovieMap.Tangle A B}
    (τ : WebSector.Base) (j : MovieMap.Isotopy u v) (h : ReframedTangle u v)
    (g : ∀ t, ReframedTangle u (j.step t)) :
    j.transportAtBase τ = h.isoAtBase τ := by
  have e := (ReframedMovie.isotopy_iff (Isotopy.const u) j).mpr
    fun t => by rw [Isotopy.step_const]; exact g t
  have i := (ReframedMovie.transportAtBase τ (m := Isotopy.const u) (n := j) e).eqn
  rw [Isotopy.transportAtBase_const, ReframedTangle.isoAtBase_refl,
      CategoryTheory.BigradedDG.Morita.CohomologyIso.refl_trans,
      CategoryTheory.BigradedDG.Morita.CohomologyIso.refl_trans] at i
  exact i.symm

namespace DiskModel

variable [HasMovieOperations] {E : DiskModel}
variable (M : TangleComparison E.cylinders E.placements E.cubes)
variable {x y z x' y' : TanglePresentation p q}

private def Coherent (a : E.Hom x y) : Prop :=
  M.equiv a.1 = a.2

private lemma detect {a b : E.Hom x y} (i : Coherent M a) (j : Coherent M b)
    (h : E.reducedMap a = E.reducedMap b) : a = b := by
  have e := E.framing.readout_injective x y h
  exact Prod.ext (M.equiv.injective (i.trans (e.trans j.symm))) e

private lemma identification_square (x y : TanglePresentation p q)
    (u : E.ordinary.Hom x.unframed y.unframed) :
    ∃ a : E.Hom x y, Coherent M a ∧ E.ordinaryMap a = u := by
  obtain ⟨v, rfl⟩ := (Count.read E.cylinderIso x y).surjective u
  exact ⟨⟨v, M.equiv v⟩, rfl, rfl⟩

private lemma one_p (x : TanglePresentation p q) : Coherent M (E.one x) := M.one _

private lemma mul_p {a : E.Hom y z} {b : E.Hom x y}
    (i : Coherent M a) (j : Coherent M b) :
    Coherent M (E.mul a b) :=
  (M.comp a.1 b.1).trans (congrArg₂ (fun u v => u ⋄ v) i j)

private lemma pathMap_p (x y : TanglePresentation p q) (j : ObjectPath x.unframed y.unframed) :
    Coherent M (E.pathMap x y j) :=
  M.clear _

private lemma path_eq_reframe (E : DiskModel) (x y : TanglePresentation p q)
    (h : EquivalentFrames x y)
    (j : ObjectPath x.unframed y.unframed) (w : RestrictsFraming j) :
    E.reducedMap (E.pathMap x y j) = (frameIso h).val := by
  rw [p_pathMap]
  refine congrArg CategoryTheory.BigradedDG.Morita.CohomologyIso.val
    (masked_motion _ _ h fun t => ?_)
  change ReframedTangle _ ((walk x y j).step t).toTangle
  rw [walk_step]
  exact tanglePresentation_mask (x := x) (y := .ofUnframed _) (w _ (smoothTime_mem t))

private lemma commutes_of_coherent
    {a : E.Hom x y} {b : E.Hom x' y'} (pa : Coherent M a) (pb : Coherent M b)
    (j : ObjectPath x.unframed x'.unframed) (k : ObjectPath y.unframed y'.unframed)
    (hj : RestrictsFraming j) (hk : RestrictsFraming k)
    {h : EquivalentFrames x x'} {g : EquivalentFrames y y'}
    (s : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (frameIso h) (frameIso g)
        (E.reducedMap a) (E.reducedMap b)) :
    E.ordinary.trace k ⋄ E.ordinaryMap a = E.ordinaryMap b ⋄ E.ordinary.trace j := by
  rw [← c_pathMap E x x', ← c_pathMap E y y', ← C_mul, ← C_mul]
  refine congrArg _ (detect M
    (mul_p M (pathMap_p M y y' k) pa)
    (mul_p M pb (pathMap_p M x x' j)) ?_)
  rw [P_mul, P_mul, path_eq_reframe _ _ _ h j hj, path_eq_reframe _ _ _ g k hk]
  exact s

private lemma commutes_reframe_refl (a : E.Hom x y) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (frameIso (ReframedTangle.refl _ :
          EquivalentFrames x x)) (frameIso (ReframedTangle.refl _ : EquivalentFrames y y))
      (E.reducedMap a) (E.reducedMap a) := by
  rw [frameIso_refl, frameIso_refl]; exact .refl _

private lemma sidePlacement (E : DiskModel) (h : EquivalentFrames x y) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (frameIso h) (frameIso h)
      (E.reducedMap (E.one x)) (E.reducedMap (E.one y)) := by
  rw [P_one, P_one]; exact .one _

variable [IntervalOperations]
variable {u v u' v' : TanglePresentation q r}

private lemma pair_p {a : E.Hom x y} {b : E.Hom u v}
    (i : Coherent M a) (j : Coherent M b) :
    Coherent M (E.stackMaps a b) :=
  (M.act (.stack p q r) a.1 b.1).trans (congrArg₂ _ i j)

private lemma joined (E : DiskModel) {x x' : TanglePresentation p q} {u u' : TanglePresentation q r}
    (h : EquivalentFrames x x') (g : EquivalentFrames u u') :
    EquivalentFrames (E.stack x u) (E.stack x' u') :=
  ReframedTangle.stack h g (x.basedTangle.rhs.trans u.basedTangle.lhs.symm)
    (x'.basedTangle.rhs.trans u'.basedTangle.lhs.symm) _

private lemma peel (E : DiskModel) (h : EquivalentFrames x x') (g : EquivalentFrames u u') :
    (E.stackPlacement.placementHomologyIso x u).symm.trans (((stackIsos (frameIso h) (frameIso g))).trans
      (E.stackPlacement.placementHomologyIso x' u')) = frameIso (E.joined h g) := by
  rw [← (E.stackPlacement.placementHomologyIso x u).cancel_left,
      CategoryTheory.BigradedDG.Morita.CohomologyIso.trans_symm_trans]
  exact (ReframedTangle.isoAtBase_stack .special h g
      (x.basedTangle.rhs.trans u.basedTangle.lhs.symm)
    (x'.basedTangle.rhs.trans u'.basedTangle.lhs.symm) E.stackPlacement.tray).symm

variable [E.RespectsLayouts]

private lemma reframe_square (h : EquivalentFrames x x') (k : EquivalentFrames y y')
    (g : EquivalentFrames u u') (l : EquivalentFrames v v')
    {a : E.Hom x y} {a' : E.Hom x' y'} {b : E.Hom u v} {b' : E.Hom u' v'}
    (i : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (frameIso h) (frameIso k)
        (E.reducedMap a) (E.reducedMap a'))
    (j : CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (frameIso g) (frameIso l)
        (E.reducedMap b) (E.reducedMap b')) :
    CategoryTheory.BigradedDG.Morita.CohomologyIso.Square (frameIso (E.joined h g))
      (frameIso (E.joined k l))
      (E.reducedMap (E.stackMaps a b)) (E.reducedMap (E.stackMaps a' b')) := by
  rw [← peel E h g, ← peel E k l]
  exact (RespectsLayouts.x_square a b).symm.trans
    ((stackMaps_square i j).trans (RespectsLayouts.x_square a' b'))

omit [E.RespectsLayouts] in
private lemma log (l : TanglePresentation p p) (r : TanglePresentation q q) (a : E.Hom x y) :
    whiskerHom E.ordinary l.unframed r.unframed (E.ordinaryMap a) =
      E.ordinaryMap (E.stackMaps (E.stackMaps (E.one l) a) (E.one r)) := by
  rw [c_stackMaps, c_stackMaps, C_one, C_one]; rfl

include M

private lemma reframe_whiskered (x y : TanglePresentation p q) (l l' : TanglePresentation p p)
    (r r' : TanglePresentation q q)
    (f : E.ordinary.Hom x.unframed y.unframed)
    (s : EquivalentFramings l.unframed l'.unframed) (t : EquivalentFramings r.unframed r'.unframed)
    (j : ObjectPath (wrap l.unframed r.unframed x.unframed)
        (wrap l'.unframed r'.unframed x.unframed))
    (k : ObjectPath (wrap l.unframed r.unframed y.unframed)
        (wrap l'.unframed r'.unframed y.unframed))
    (hj : RestrictsFraming j) (hk : RestrictsFraming k) :
    E.ordinary.trace k ⋄ whiskerHom E.ordinary l.unframed r.unframed f =
      whiskerHom E.ordinary l'.unframed r'.unframed f ⋄ E.ordinary.trace j := by
  have sl : EquivalentFrames l l' := tanglePresentation_mask s
  have tr : EquivalentFrames r r' := tanglePresentation_mask t
  obtain ⟨a, pa, rfl⟩ := identification_square M _ _ f
  rw [log, log]
  exact commutes_of_coherent M (pair_p M (pair_p M (one_p M _) pa) (one_p M _))
    (pair_p M (pair_p M (one_p M _) pa) (one_p M _)) j k hj hk
      (reframe_square _ _ tr tr
        (reframe_square sl sl _ _ (sidePlacement _ _) (commutes_reframe_refl a))
        (sidePlacement _ _))

theorem home (p q : OrderedConfig) : CompatibleWithStack E.ordinary p.config q.config := by
  intro x y l l' r r'
  exact reframe_whiskered (p := p) (q := q) M (.ofUnframed x) (.ofUnframed y)
    (.ofUnframed l) (.ofUnframed l') (.ofUnframed r) (.ofUnframed r')

end DiskModel

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
