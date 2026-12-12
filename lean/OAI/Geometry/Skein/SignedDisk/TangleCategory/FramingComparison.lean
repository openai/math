import OAI.Geometry.Skein.SignedDisk.Generators.PlanarCriterion
import OAI.Geometry.Skein.SignedDisk.MovieMap.MovingEnds
import OAI.Geometry.Skein.SignedDisk.ResolutionCube.SideFunctor
import OAI.Geometry.Skein.SignedDisk.TangleCategory.Representatives

/-!
The framed tangle and diagram projections are compared on objects, movies and both gluing
operations.
-/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open WebSector ResolutionCube OAI.Algebra.BigradedComplex

variable {K : BallOperations} {p q r : OrderedConfig} {T : TangleCategory.TangleOperations}

abbrev reducedTangle {p q : Boundary} (s : BasedTangle p q) := ResolutionCube.reduce s.formalComplex

def reducedTangleEq {p q : Boundary} {s t : BasedTangle p q} (e : s = t) :
    HomologyIso (reducedTangle s) (reducedTangle t) :=
  e ▸ identityIso _

def reducedTangleStack {p q r : Boundary} (s : BasedTangle p q) (t : BasedTangle q r)
    (u : AdjacentIntervals) :
    HomologyIso (ResolutionCube.stack (reducedTangle s) (reducedTangle t))
      (reducedTangle (s.stack t u)) :=
  (reduceStackIso s.formalComplex t.formalComplex).trans
    (reduceIso (stackLayout s.toTangle t.toTangle (s.rhs.trans t.lhs.symm) u))

def reducedTangleLine (p : Boundary) :
    HomologyIso (unitComplex .special (MovieMap.boundaryDegree p.boundary))
      (reducedTangle p.strand) :=
  (reduceUnitIso _).trans (reduceIso (strandIso p.ends))

abbrev webSector := webSectors.zero.toSector

structure FramingComparison (V : TangleAction K T webSector) where
  shiftMap {p q : OrderedConfig} (a : DiskTangle p q) :
    HomologyMap (reducedTangle (tangleEquiv a)) (V.obj a)
  inv_shiftMap {p q : OrderedConfig} (a : DiskTangle p q) : CategoryTheory.BigradedDG.Morita.IsInvertible (shiftMap a)
  gr_shiftMap {p q : OrderedConfig} (a : DiskTangle p q) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (0, -(tangleEquiv a).framingIndex) (shiftMap a)
  moviePresentation {p q : OrderedConfig} {a b : DiskTangle p q} (d : TangleCategory.UnlabelledFilm K a b) :
    V.eval d ⋄ shiftMap a = shiftMap b ⋄ reduceMap (movieEquiv d).formalMap
  generates (p q : OrderedConfig) (z : webSector.field p q) :
    Generators.GeneratedByCones V.obj z

  stackObj {p q r : OrderedConfig} (a : DiskTangle p q) (b : DiskTangle q r) :
    (tangleEquiv a).stack (tangleEquiv b) AdjacentIntervals.mid =
      tangleEquiv ((Composition.stack (J := V.juxtaposition) p q r).act a b)
  stack {p q r : OrderedConfig} (a : DiskTangle p q) (b : DiskTangle q r) :
    (V.chainIso (.stack p q r) a b).val ⋄ stackMaps (shiftMap a) (shiftMap b) =
      shiftMap ((Composition.stack (J := V.juxtaposition) p q r).act a b) ⋄ (reducedTangleEq (stackObj a b)).val ⋄ (reducedTangleStack (tangleEquiv a) (tangleEquiv b) AdjacentIntervals.mid).val
  unitObj (p : OrderedConfig) :
    p.orderedDiagram.strand = tangleEquiv (T.unit p.config : DiskTangle p p)
  unit (p : OrderedConfig) :
    (V.unit p).val =
      shiftMap (p := p) (q := p) (T.unit p.config) ⋄ (reducedTangleEq (unitObj p)).val ⋄ (reducedTangleLine p.orderedDiagram).val

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

/-! Using Green as homogeneous changes. -/

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

lemma inverse_gr {I : Type} {A : Morita.IndexedCategory I} {x y : I}
    {f : A.cohomHom x y} {g : A.cohomHom y x} (e : Morita.AreInverses f g)
    {d} (h : Morita.Homogeneous d f) : Morita.Homogeneous (-d) g := by
  apply (A.homComplex y x).coh.cx.mem_component.mpr
  have i : Injective (A.mul (i := y) f) := by
    intro u v p
    rw [← Morita.id_cohomComp u, ← Morita.id_cohomComp v, ← e.2, Morita.cohomComp_assoc,
        Morita.cohomComp_assoc, p]
  apply i
  rw [(A.homComplex y x).coh.cx.map_proj_of_shift (A.homComplex y y).coh.cx.toGrading _ d ?_,
    neg_add_cancel, e.1]
  · exact (A.homComplex y y).coh.cx.mem_component.mp (A.one_degree _)
  · intro j m hm
    rw [add_comm]
    exact h.mul hm

variable {K : BallOperations} {T : TangleCategory.TangleOperations} {V : TangleAction K T webSector}
  (G : FramingComparison V) {p q : OrderedConfig}

def FramingComparison.shift (a : DiskTangle p q) :
    (webSector.field p q).ShiftedIso (reducedTangle (tangleEquiv a)) (V.obj a)
      (0, -(tangleEquiv a).framingIndex) :=
  ⟨_, _, G.gr_shiftMap a, inverse_gr (G.inv_shiftMap a).choose_spec (G.gr_shiftMap a),
    (G.inv_shiftMap a).choose_spec⟩

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open OAI.Algebra.BigradedComplex ResolutionCube

variable {p q r s i j : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
  {J : Juxtaposition T}

/-! The field in Hall notation. -/

abbrev boundaryDegree (p : OrderedConfig) := rowModel.degree p.orderedDiagram.boundary

abbrev ZeroSector (p q : OrderedConfig) :=
  WebComplexes .special (TangleCategory.boundaryDegree p) (TangleCategory.boundaryDegree q)

lemma boundaryDegree_cat (J : Juxtaposition T) (e : OrderedPair) (p q : OrderedConfig) :
    TangleCategory.boundaryDegree (J.cat e p q) = TangleCategory.boundaryDegree p +
      TangleCategory.boundaryDegree q :=
  sum_keys ..

def orient :
    SignedDisk.Composition J p q r s i j → (ZeroSector p q).tensorProduct
      (ZeroSector r s) ⥤₀ ZeroSector i j
| .stack .. => stackFunctor .special
| .beside e p q r s => sideFunctor (boundaryDegree_cat J e p r) (boundaryDegree_cat J e q s) .special

lemma functor_eq_orient (m : SignedDisk.Composition J p q r s i j) :
    m.functor webSector = TangleCategory.orient m := by
  cases m with
  | stack => rfl
  | beside e p q r s => exact reduced_juxtaposition_eq_sideFunctor J e p q r s

def framedObject (V : TangleAction K T webSector) (a : DiskTangle p q) : ZeroSector p q := V.obj a

def unitComparison (V : TangleAction K T webSector) (p : OrderedConfig) :
    HomologyIso (unitComplex .special (TangleCategory.boundaryDegree p))
      (framedObject V (T.unit p.config : DiskTangle p p)) := V.unit p

section
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor

variable {A B C : CategoryTheory.BigradedDG.Morita.BundledCategory} {F G : A.tensorProduct B ⥤₀ C}

def layoutIsoRetag (e : F = G) (x : A) (y : B) (z : C) :
    C.Iso (F.obj (x, y)) z ≃ C.Iso (G.obj (x, y)) z :=
  e ▸ Equiv.refl _

end

variable (V : TangleAction K T webSector)

def layoutIsoEquiv (m : SignedDisk.Composition J p q r s i j)
    (x : ZeroSector p q) (y : ZeroSector r s) (z : ZeroSector i j) :
    (webSector.field i j).Iso ((m.functor webSector).obj (x, y)) z ≃
      HomologyIso ((TangleCategory.orient m).obj (x, y)) z :=
  layoutIsoRetag (functor_eq_orient m) x y z

def layoutIso (m : SignedDisk.Composition V.juxtaposition p q r s i j)
    (a : DiskTangle p q) (b : DiskTangle r s) :
    HomologyIso ((TangleCategory.orient m).obj (framedObject V a, framedObject V b))
      (framedObject V (m.act a b)) :=
  layoutIsoEquiv m _ _ _ (V.chainIso m a b)

def layoutMap (m : SignedDisk.Composition V.juxtaposition p q r s i j) {a a' : DiskTangle p q}
    {b b' : DiskTangle r s}
    (f : HomologyMap (framedObject V a) (framedObject V a')) (g : HomologyMap (framedObject V b)
        (framedObject V b')) :
    HomologyMap (framedObject V (m.act a b)) (framedObject V (m.act a' b')) :=
  V.act m f g

variable {V}

def FramingComparison.movieComparison (G : FramingComparison V) (a : DiskTangle p q) :
    (ZeroSector p q).ShiftedIso (reducedTangle (tangleEquiv a)) (framedObject V a)
      (0, -(tangleEquiv a).framingIndex) :=
  G.shift a

lemma FramingComparison.unit_layoutIso (G : FramingComparison V) (p : OrderedConfig) :
    (unitComparison V p).val =
      (G.movieComparison (T.unit p.config : DiskTangle p p)).val ⋄
        (reducedTangleEq (G.unitObj p)).val ⋄ (reducedTangleLine p.orderedDiagram).val :=
  G.unit p

abbrev juxtapose (J : Juxtaposition T) (e : OrderedPair) (a : DiskTangle p q)
    (b : DiskTangle r s) :=
  (Composition.beside (J := J) e p q r s).act a b

abbrev lowerAxial (e : OrderedPair) := (axisEquiv.symm e).low.toPlanarRescaling

abbrev upperAxial (e : OrderedPair) := (axisEquiv.symm e).high.toPlanarRescaling

lemma cat_split (J : Juxtaposition T) (e : OrderedPair) (a : DiskTangle p q) (b : DiskTangle r s) :
    Juxtaposed ((tangleEquiv a).toTangle.place (lowerAxial e))
      ((tangleEquiv b).toTangle.place (upperAxial e))
      (tangleEquiv (TangleCategory.juxtapose J e a b)).toTangle :=
  ⟨(tangleEquiv a).separates (tangleEquiv b) (axisEquiv.symm e),
    tangleEquiv_beside J e a b⟩

def reducedTangleCat (J : Juxtaposition T) (e : OrderedPair) (a : DiskTangle p q)
    (b : DiskTangle r s) :
    HomologyIso
      (ResolutionCube.juxtapose (boundaryDegree_cat J e p r) (boundaryDegree_cat J e q s)
        (reducedTangle (tangleEquiv a)) (reducedTangle (tangleEquiv b)))
      (reducedTangle (tangleEquiv (TangleCategory.juxtapose J e a b))) :=
  (sideIsos (boundaryDegree_cat J e p r) (boundaryDegree_cat J e q s)
    (BaseChange.place .special (tangleEquiv a).toTangle (lowerAxial e))
    (BaseChange.place .special (tangleEquiv b).toTangle (upperAxial e))).trans
      ((cat_split J e a b).baseChange .special)

structure LayoutComparison (V : TangleAction K T webSector) extends FramingComparison V where
  beside {p q r s : OrderedConfig} (e : OrderedPair) (a : DiskTangle p q) (b : DiskTangle r s) :
    (layoutIso V (.beside e p q r s) a b).val ⋄
      sideMaps (boundaryDegree_cat V.juxtaposition e p r) (boundaryDegree_cat V.juxtaposition e q s)
        (toFramingComparison.movieComparison a).val (toFramingComparison.movieComparison b).val =
    (toFramingComparison.movieComparison (TangleCategory.juxtapose V.juxtaposition e a b)).val ⋄
      (reducedTangleCat V.juxtaposition e a b).val

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open OAI.Algebra.BigradedComplex ResolutionCube

private def PreservesLayout {A B C : CategoryTheory.BigradedDG.Morita.BundledCategory}
    (F : A.tensorProduct B ⥤₀ C)
    {X Y : Type} (a : X → A) (b : Y → B) (c : X → Y → C)
    (badge : ∀ x y, C.Iso (F.obj (a x, b y)) (c x y))
    (op : ∀ x x' y y', A.cohomology (a x) (a x') → B.cohomology (b y) (b y') →
      C.cohomology (c x y) (c x' y')) : Prop :=
  ∀ x x' y y' f g,
    op x x' y y' f g =
      (badge x' y').val ⋄
        CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.mapCohomology₂ F f g ⋄
        (badge x y).inv

private lemma toCubeHom_retag {A B C : CategoryTheory.BigradedDG.Morita.BundledCategory}
    {F G : A.tensorProduct B ⥤₀ C}
    (e : F = G)
    {X Y : Type} {a : X → A} {b : Y → B} {c : X → Y → C}
    {u op} (h : PreservesLayout F a b c u op) :
    PreservesLayout G a b c (fun x y => layoutIsoRetag e _ _ _ (u x y)) op := by
  subst e; exact h

variable {p q r s i j : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
  (V : TangleAction K T webSector) (m : SignedDisk.Composition V.juxtaposition p q r s i j)

attribute [local irreducible] DFunLike.coe

private lemma plain_toCubeHom :
    PreservesLayout (m.functor webSector) V.obj V.obj (fun x y => V.obj (m.act x y))
      (V.chainIso m) (fun _ _ _ _ => V.act m) :=
  fun _ _ _ _ _ _ => rfl

private lemma zeroSector_toCubeHom :
    PreservesLayout (TangleCategory.orient m) (framedObject V) (framedObject V)
      (fun x y => framedObject V (m.act x y))
      (layoutIso V m) (fun _ _ _ _ => layoutMap V m) := by
  have h := toCubeHom_retag (functor_eq_orient m) (plain_toCubeHom V m)
  exact h

lemma layoutMap_eq (m : SignedDisk.Composition V.juxtaposition p q r s i j) {a a' : DiskTangle p q}
    {b b' : DiskTangle r s}
    (f : HomologyMap (framedObject V a) (framedObject V a')) (g : HomologyMap (framedObject V b)
        (framedObject V b')) :
    layoutMap V m f g =
      (layoutIso V m a' b').val ⋄
        CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.mapCohomology₂
        (TangleCategory.orient m) f g ⋄ (layoutIso V m a b).inv :=
  zeroSector_toCubeHom V m _ _ _ _ f g

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk _root_.OAI.Geometry.Skein.SignedDisk.TangleCategory Skein

open OAI.Algebra.BigradedComplex ResolutionCube

variable {p q r : OrderedConfig} {K : BallOperations} {T : TangleCategory.TangleOperations}
  {V : TangleAction K T webSector}

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.IndexedCategory.mul
  CategoryTheory.TwistedComplex.extendFunctor₂

lemma FramingComparison.x_layoutIso (G : FramingComparison V) (a : DiskTangle p q)
    (b : DiskTangle q r) :
    (layoutIso V (.stack p q r) a b).val ⋄ stackMaps (G.movieComparison a).val
      (G.movieComparison b).val =
      (G.movieComparison ((Composition.stack (J := V.juxtaposition) p q r).act a b)).val ⋄
        (reducedTangleEq (G.stackObj a b)).val ⋄ (reducedTangleStack (tangleEquiv a)
            (tangleEquiv b) AdjacentIntervals.mid).val :=
  G.stack a b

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

open ResolutionCube OAI.Algebra.BigradedComplex

variable {K : BallOperations} {p q : OrderedConfig}
variable {T : TangleCategory.TangleOperations} (V : TangleAction K T webSector)

def framedComplex (a : DiskTangle p q) :
    WebComplexes .special (boundaryDegree p)
      (boundaryDegree q) :=
  V.obj a

def reducedComplex (x : TanglePresentation p q) := reducedTangle x.basedTangle

/-- Arrow cast. -/
def toCubeHom (a b : DiskTangle p q) :
    V.h a b ≃ HomologyMap (framedComplex V a) (framedComplex V b) :=
  Equiv.refl _

lemma toCubeHom_one (a : DiskTangle p q) :
    toCubeHom V a a (V.one a) = identityMap _ := rfl

lemma toCubeHom_mul {a b c : DiskTangle p q} (f : V.h b c) (g : V.h a b) :
    toCubeHom V _ _ (f ⋄ g) = toCubeHom V _ _ f ⋄ toCubeHom V _ _ g := rfl

lemma toCubeHom_gr {d} {a b : DiskTangle p q} (f : V.h a b) :
    CategoryTheory.BigradedDG.Morita.Homogeneous d (toCubeHom V _ _ f) ↔
      CategoryTheory.BigradedDG.Morita.Homogeneous d f := .rfl

variable {V}

namespace FramingComparison

variable (g : FramingComparison V)

def shiftClass (a : DiskTangle p q) :
    HomologyMap (reducedTangle (tangleEquiv a)) (framedComplex V a) :=
  g.shiftMap a

lemma shiftClass_inv (a : DiskTangle p q) :
    CategoryTheory.BigradedDG.Morita.IsInvertible (g.shiftClass a) :=
  g.inv_shiftMap a

lemma shiftClass_gr (a : DiskTangle p q) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (0, -(tangleEquiv a).framingIndex)
      (g.shiftClass a) :=
  g.gr_shiftMap a

def presentationShift (x : TanglePresentation p q) :
    HomologyMap (reducedComplex x) (framedComplex V x.way) :=
  g.shiftClass x.way ⋄ (reducedTangleEq x.based_eq).inv

lemma presentationShift_ofWay (a : DiskTangle p q) :
    g.presentationShift (.ofWay a) = g.shiftClass a :=
  CategoryTheory.BigradedDG.Morita.cohomComp_id _

lemma presentationShift_inv (x : TanglePresentation p q) :
    CategoryTheory.BigradedDG.Morita.IsInvertible (g.presentationShift x) := by
  induction x using TanglePresentation.viaWay; rw [presentationShift_ofWay]
  exact g.shiftClass_inv _

lemma presentationShift_gr (x : TanglePresentation p q) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (0, -x.basedTangle.framingIndex)
      (g.presentationShift x) := by
  induction x using TanglePresentation.viaWay; rw [presentationShift_ofWay]
  exact g.shiftClass_gr _

lemma presentationShift_centered (x : TanglePresentation p q) :
    HomogeneousInDegreeZero (g.presentationShift x) :=
  ⟨_, g.presentationShift_gr x⟩

lemma presentationShift_left (x : TanglePresentation p q)
    {u : WebComplexes .special (boundaryDegree p)
      (boundaryDegree q)}
    (a b : HomologyMap u (reducedComplex x)) :
    g.presentationShift x ⋄ a = g.presentationShift x ⋄ b ↔ a = b := by
  obtain ⟨h, -, hh⟩ := g.presentationShift_inv x
  constructor
  · intro H
    rw [← CategoryTheory.BigradedDG.Morita.id_cohomComp a, ← hh,
        CategoryTheory.BigradedDG.Morita.cohomComp_assoc, H,
        ← CategoryTheory.BigradedDG.Morita.cohomComp_assoc, hh,
        CategoryTheory.BigradedDG.Morita.id_cohomComp]
  · exact congrArg _

lemma presentationShift_right (x : TanglePresentation p q)
    {u : WebComplexes .special (boundaryDegree p)
      (boundaryDegree q)}
    (a b : HomologyMap (framedComplex V x.way) u) :
    a ⋄ g.presentationShift x = b ⋄ g.presentationShift x ↔ a = b := by
  obtain ⟨h, hh, -⟩ := g.presentationShift_inv x
  constructor
  · intro H
    rw [← CategoryTheory.BigradedDG.Morita.cohomComp_id a, ← hh,
        ← CategoryTheory.BigradedDG.Morita.cohomComp_assoc, H,
        CategoryTheory.BigradedDG.Morita.cohomComp_assoc, hh,
        CategoryTheory.BigradedDG.Morita.cohomComp_id]
  · rintro rfl; rfl

def readout (x y : TanglePresentation p q) (a : V.h x.way y.way) :
    HomologyMap (reducedComplex x) (reducedComplex y) :=
  (g.presentationShift_inv y).choose ⋄ toCubeHom V _ _ a ⋄ g.presentationShift x

lemma readout_sig (x y : TanglePresentation p q) (a : V.h x.way y.way) :
    g.presentationShift y ⋄ g.readout x y a = toCubeHom V _ _ a ⋄ g.presentationShift x := by
  rw [readout, ← CategoryTheory.BigradedDG.Morita.cohomComp_assoc,
      (g.presentationShift_inv y).choose_spec.1, CategoryTheory.BigradedDG.Morita.id_cohomComp]

lemma readout_injective (x y : TanglePresentation p q) : Injective (g.readout x y) := by
  intro a b h
  apply (toCubeHom V _ _).injective
  rw [← g.presentationShift_right x, ← g.readout_sig, ← g.readout_sig, h]

lemma readout_one (x : TanglePresentation p q) :
    g.readout x x (V.one _) = identityMap _ := by
  rw [← g.presentationShift_left x, g.readout_sig, toCubeHom_one]
  exact (CategoryTheory.BigradedDG.Morita.id_cohomComp _).trans
    (CategoryTheory.BigradedDG.Morita.cohomComp_id _).symm

lemma readout_mul (x y z : TanglePresentation p q)
    (a : V.h y.way z.way) (b : V.h x.way y.way) :
    g.readout x z (a ⋄ b) = g.readout y z a ⋄ g.readout x y b := by
  rw [← g.presentationShift_left z, g.readout_sig, toCubeHom_mul,
      ← CategoryTheory.BigradedDG.Morita.cohomComp_assoc (g.presentationShift _),
    g.readout_sig, CategoryTheory.BigradedDG.Morita.cohomComp_assoc, CategoryTheory.BigradedDG.Morita.cohomComp_assoc, g.readout_sig]

lemma shiftClass_moviePresentation {a b : DiskTangle p q} (d : TangleCategory.UnlabelledFilm K a b) :
    toCubeHom V _ _ (V.eval d) ⋄ g.shiftClass a =
      g.shiftClass b ⋄ reduceMap (movieEquiv d).formalMap :=
  g.moviePresentation d

lemma readout_moviePresentation {x y : TanglePresentation p q} (d : MoviePresentation K x y) :
    g.readout x y (V.eval d.clearFilm) = reduceMap d.basedMovie.formalMap := by
  induction x using TanglePresentation.viaWay
  induction y using TanglePresentation.viaWay
  rename_i x y
  rw [← g.presentationShift_left _, g.readout_sig, presentationShift_ofWay, presentationShift_ofWay]
  have h := g.shiftClass_moviePresentation d.clearFilm
  rw [d.movieEquiv_clear] at h
  exact h

end FramingComparison

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
