import OAI.CategoryTheory.DG.GraphBaseChange.Transport
import OAI.Geometry.Skein.Collar.PathComparison
import OAI.Geometry.Skein.Collar.TransverseFactorization
import OAI.Geometry.Skein.CylinderMovie.FrameEnds
import OAI.Geometry.Skein.PlacementBalance

/-!
A path between the two placements in the gluing square realizes the seam slide and transports
transverse factorizations.
-/

namespace OAI.Geometry.Skein.Collar.EquivariantModel

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra CylinderMovie BallGerm
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.BarGluing
  SeamGrammar

variable {h : PhaseMode} {S : PhasePair} {R : S.Reflection}
variable {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} {σ : EnhancedSewing.Seam w Y}

variable (M : EquivariantModel R)

def transferClass {a : BoundaryColor h} (x y : MarkedObject (M.classDiagram h) a)
    (z : (R.diskAction.C a.site).cohomHom x.wire y.wire) : BundledDGHom
      ((M.classDiagram h).obj ctx⟦a⟧) :=
  .put ((M.comparisonSpan h).transferHomology x y z)

lemma transferClass_injective {a : BoundaryColor h} (x y : MarkedObject (M.classDiagram h) a) :
    Function.Injective (M.transferClass x y) :=
  BundledDGHom.put_injective.comp ((M.comparisonSpan h).transferHomology_bij x y).1

lemma transferClass_mul {a : BoundaryColor h} (x y z : MarkedObject (M.classDiagram h) a)
    (u : (R.diskAction.C a.site).cohomHom y.wire z.wire)
    (v : (R.diskAction.C a.site).cohomHom x.wire y.wire) :
    M.transferClass x z (u ⋄ v) = (M.transferClass x y v).compTotal (M.transferClass y z u) :=
  (congrArg BundledDGHom.put ((M.comparisonSpan h).transferHomology_mul ..)).trans
    (BundledDGHom.put_compTotal ..).symm

section

variable {M} (c : σ.Split) {p q : SurfacePoints h Y}

abbrev closeMarkedObject (x : MarkedObject (M.classDiagram h) (c.cutColor p p)) :
    MarkedObject (M.classDiagram h) σ.ambient :=
  x.one (c.closeOperation p)

variable (a : MarkedObject (M.classDiagram h) (intervalColor p q))
  (m : MarkedObject (M.classDiagram h) (c.cutColor q p))

abbrev east := a.two (c.insertLeft p q) m

abbrev west := a.two (c.insertRight p q) m

abbrev depart := closeMarkedObject c (east c a m)

abbrev arrive := closeMarkedObject c (west c a m)

end

variable (c : σ.Split)

abbrev spanSquare (R : S.Reflection) (c : σ.Split) (p q : SurfacePoints h Y) :=
  Morita.QuasiFunctorSquare (R.diskAction.binaryOp (c.gluing.source p q))
    (R.diskAction.binaryOp (c.gluing.target p q))
    (R.diskAction.one (c.gluing.close p)) (R.diskAction.one (c.gluing.close q))

/-- Square with canonical cell values. -/
structure Comparison where
  square (p q : SurfacePoints h Y) : spanSquare R c p q
  exact (p q : SurfacePoints h Y) : (square p q).Exact
  transfers {p q : SurfacePoints h Y} (a : MarkedObject (M.classDiagram h) (intervalColor p q)) (m : MarkedObject (M.classDiagram h) (c.cutColor q p)) :
    M.transferClass (depart c a m) (arrive c a m) ((square p q).cell (a.wire, m.wire)) =
      .one _ (depart c a m).label

variable {K : BallOperations} [HasMovieOperations] [BallRealization]
variable {r : FilmEvaluation K R.diskAction} {P : GradedEvaluation r} (ρ : EvaluatesPaths P)

omit [HasMovieOperations] [BallRealization] in
private lemma isRealizedPath {s : BoundaryColor h} (x y : MarkedObject (M.classDiagram h) s)
    (e : x.closedExpression.erase = y.closedExpression.erase) :
    ∃ j : ObjectPath (decoratedTangle x.wire) (decoratedTangle y.wire),
      IsRealizedPath x.closedExpression y.closedExpression j.curve := by
  rw [← x.wire_eq, ← y.wire_eq]
  exact ClosedExpression.isRealizedPath e

lemma exists_play_representative {s : PhasedSite h} {x y : EnhancedSewing.PhasedTangle s}
    (P : GradedEvaluation r) (z : WireMovie K x y) :
    ∃ a : PhasedFilm K x y, r.eval a = P.evaluate z ∧ (a.diagram.list = [] ↔ z.val.labeledGerms =
        []) := by
  obtain ⟨a, ha, -⟩ := (moviePresentation K x y).to_ballDiagram z
  exact ⟨a, (P.via z a ha).symm, by rw [← ha.labeledGerms, List.map_eq_nil_iff]⟩

include ρ in
lemma exists_unmarked_play_of_equal_class {s : BoundaryColor h}
    (x y : MarkedObject (M.classDiagram h) s)
    (e : x.closedExpression.erase = y.closedExpression.erase) :
    ∃ a : PhasedFilm K x.wire y.wire, a.diagram.list = [] ∧
      M.transferClass x y (r.eval a) = .one _ x.label := by
  obtain ⟨j, hj⟩ := isRealizedPath M x y e
  obtain ⟨a, w, plain⟩ := exists_play_representative P (x := x.wire) (y := y.wire) (j.trace K)
  refine ⟨a, plain.mpr (j.flattenEnds.run_spec K j.flattenEnds_constantNearEnds).pins, ?_⟩
  rw [w]
  exact (M.movieEvaluation ρ h).baton_motion x y j hj

namespace Comparison
variable {M c} (s : Comparison M c)
include ρ

lemma realizes {p q : SurfacePoints h Y}
    (a : MarkedObject (M.classDiagram h) (intervalColor p q)) (m : MarkedObject (M.classDiagram h)
        (c.cutColor q p)) :
    ∃ f : PhasedFilm K (depart c a m).wire (arrive c a m).wire,
      f.diagram.list = [] ∧ r.eval f = (s.square p q).cell (a.wire, m.wire) := by
  obtain ⟨f, hf, e⟩ := M.exists_unmarked_play_of_equal_class ρ (depart c a m) (arrive c a m)
    (c.erase_close_left_eq_right (AttachmentProfiles.sideAttachment _) (AttachmentProfiles.sideAttachment _) p q a.closedExpression m.closedExpression)
  exact ⟨f, hf, M.transferClass_injective _ _ (e.trans (s.transfers a m).symm)⟩

def balance : σ.Balance Cylinder.labelOperations r :=
  let f (p q) (a m) := s.realizes (p := p) (q := q) ρ
    (MarkedObject.ofWire (M.classDiagram h) (intervalColor p q) a)
    (MarkedObject.ofWire (M.classDiagram h) (c.cutColor q p) m)
  { toJoin := c.gluing
    square := s.square
    slide := fun p q a m => (f p q a m).choose
    plain := fun p q a m => (f p q a m).choose_spec.1
    eval := fun p q a m => (f p q a m).choose_spec.2 }

end Comparison

end

end OAI.Geometry.Skein.Collar.EquivariantModel

namespace OAI.Geometry.Skein.Collar.EquivariantModel

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.CategoryTheory.DG EnhancedSewing PhasedTangle SpatialAlgebra CylinderMovie BallGerm
open OAI.Algebra.BigradedComplex Skein OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG.BarGluing
  SeamGrammar

variable {h : PhaseMode} {S : PhasePair} {R : S.Reflection}
variable {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} {σ : EnhancedSewing.Seam w Y}

namespace Comparison

variable {M : EquivariantModel R} {c : σ.Split}
variable {K : BallOperations} [HasMovieOperations] [BallRealization]
variable {r : FilmEvaluation K R.diskAction} {P : GradedEvaluation r} (ρ : EvaluatesPaths P)
variable (s : Comparison M c)
variable {p q : SurfacePoints h Y}

lemma lengthZero (sc : (M.movieEvaluation ρ h).HasTransverseEvaluation c)
    (x : MarkedObject (M.classDiagram h) (c.cutColor p p)) (y : MarkedObject (M.classDiagram h)
        (c.cutColor q q))
    (u : PhasedFilm K (closeMarkedObject c x).wire (closeMarkedObject c y).wire) :
    Seam.LengthZero (s.balance ρ) p q (x := x.wire) (y := y.wire) (r.eval u) := by
  obtain ⟨v, hv⟩ := (moviePresentation K _ _).to_generator u
  obtain ⟨a, m, f, g, hf, e⟩ := sc x y v
  obtain ⟨F, kF, n⟩ := exists_play_representative P f
  obtain ⟨G, kG, -⟩ := exists_play_representative P g
  refine ⟨a.wire, m.wire, F, G, n.mpr hf, ?_⟩
  change r.eval u =
    (R.diskAction.one (c.closeOperation q).uno).mapCohomology (r.eval G) ⋄
      ((s.square p q).cell (a.wire, m.wire) ⋄
        (R.diskAction.one (c.closeOperation p).uno).mapCohomology (r.eval F))
  rw [kG, kF, ← P.placeUnary, ← P.placeUnary, ← P.via v u hv]
  apply M.transferClass_injective (closeMarkedObject c x) (closeMarkedObject c y)
  erw [M.transferClass_mul (closeMarkedObject c x) (arrive c a m) (closeMarkedObject c y),
    M.transferClass_mul (closeMarkedObject c x) (depart c a m) (arrive c a m),
    s.transfers a m]
  erw [BundledDGHom.compTotal_one]
  exact e

lemma exact_cuts (sc : (M.movieEvaluation ρ h).HasTransverseEvaluation c) :
    Seam.ExcisionLaw (s.balance ρ) where
  excise := s.exact
  lengthZero p q x y := s.lengthZero ρ sc
    (MarkedObject.ofWire _ (c.cutColor p p) x) (MarkedObject.ofWire _ (c.cutColor q q) y)

end Comparison

end

end OAI.Geometry.Skein.Collar.EquivariantModel

/-! ## Carry the enhanced square and a support toward slide to the signature -/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.CategoryTheory.DG

namespace CategoryTheory.DG.MarkedBimodule
open _root_.CategoryTheory GraphBaseChange

variable {L M N O : Type*}
    {A A' : PointedDGCat L} {B B' : PointedDGCat M} {C C' : PointedDGCat N} {D D' : PointedDGCat O}

structure TransportSquare (a : PureEquiv A A') (b : PureEquiv B B') (u : L → M)
    {s : A.cat.Obj → B.cat.Obj} (S : BigradedDG.Morita.QuasiFunctor A.dg B.dg s)
      (s' : A'.cat ⟶ B'.cat) where
  arrow : ComparisonIso a.hom.bimodule b.hom.bimodule S.bimodule (graph s').bimodule
  preservesMarks : PureEquiv.PreservesMarks a (b.reindex u) S (graph s') arrow

def transportSquare {a : PureEquiv A A'} {b : PureEquiv B B'} {u : L → M}
    {s : A.cat.Obj → B.cat.Obj} {S : BigradedDG.Morita.QuasiFunctor A.dg B.dg s}
      {s' : A'.cat ⟶ B'.cat}
    (p : a.HasCommutingLifts (b.reindex u) S s') :
    TransportSquare a b u S s' :=
  ⟨_, p.markedComparison.choose_spec⟩

namespace TransportSquare
variable {a : PureEquiv A A'} {b : PureEquiv B B'} {c : PureEquiv C C'} {d : PureEquiv D D'}
variable {u : L → M} {v : L → N} {y : M → O} {z : N → O}
variable
    {s : A.cat.Obj → B.cat.Obj} {t : A.cat.Obj → C.cat.Obj}
    {i : B.cat.Obj → D.cat.Obj} {j : C.cat.Obj → D.cat.Obj}
    {S : BigradedDG.Morita.QuasiFunctor A.dg B.dg s} {T : BigradedDG.Morita.QuasiFunctor A.dg C.dg
        t}
    {I : BigradedDG.Morita.QuasiFunctor B.dg D.dg i} {J : BigradedDG.Morita.QuasiFunctor C.dg D.dg
        j}
    {s' : A'.cat ⟶ B'.cat} {t' : A'.cat ⟶ C'.cat}
    {i' : B'.cat ⟶ D'.cat} {j' : C'.cat ⟶ D'.cat}
variable (f : TransportSquare a b u S s') (g : TransportSquare a c v T t')
    (m : TransportSquare b d y I i') (n : TransportSquare c d z J j')

def TransportsSquare (k : BigradedDG.Morita.QuasiFunctorSquare S T I J) : Prop :=
  ∃ (e : s' ≫ i' = t' ≫ j'),
    CompatibleSquares f.arrow g.arrow m.arrow n.arrow k (square e)

lemma exists_exactLift (h : BeckChevalley s' t' i' j') :
    ∃ k : BigradedDG.Morita.QuasiFunctorSquare S T I J, k.Exact ∧ f.TransportsSquare g m n k := by
  obtain ⟨k, hk, l⟩ := through_comparisonSquares f.arrow g.arrow m.arrow n.arrow
    a.invertible b.invertible c.invertible d.invertible
    ((square_exact_iff h.sq.w).mpr h)
  exact ⟨k, hk, h.sq.w, l⟩

variable {f g m n}

lemma map_cell {k : BigradedDG.Morita.QuasiFunctorSquare S T I J} (h : f.TransportsSquare g m n k)
    (x : L)
    (e₁ : i (s (A.mark x)) = D.mark (y (u x)))
    (e₂ : j (t (A.mark x)) = D.mark (z (v x))) :
    ∃ e, d.mapHomology (s := y (u x)) (t := z (v x)) (e₁ ▸ e₂ ▸ k.cell (A.mark x)) =
      transportId D'.cat e := by
  obtain ⟨eq, h⟩ := h
  have e₁' := m.preservesMarks.map_mark' (f.preservesMarks.map_mark' (r := x) rfl)
  have e₂' := n.preservesMarks.map_mark' (g.preservesMarks.map_mark' (r := x) rfl)
  have e := object_eq eq (A'.mark x)
  obtain ⟨w, hw, l⟩ := d.markAt_mapHomology e₁ e₁' e₂ e₂' (k.cell _) e
  exact ⟨e₁'.symm.trans (e.trans e₂'), l (h.matchesComposite
    (f.preservesMarks.matchesClasses (r := x) rfl rfl) (g.preservesMarks.matchesClasses rfl rfl)
    (m.preservesMarks.matchesClasses (f.preservesMarks.map_mark rfl) (f.preservesMarks.map_mark' rfl))
    (n.preservesMarks.matchesClasses (g.preservesMarks.map_mark rfl) (g.preservesMarks.map_mark' rfl))
    (a.hom_pure.insertMark_bij a.isEquivalence.universalLeft _ _ _).injective hw) _⟩

end TransportSquare

end CategoryTheory.DG.MarkedBimodule

namespace Geometry.Skein.Collar.EquivariantModel
open EnhancedSewing OAI.CategoryTheory.DG.BarGluing SeamGrammar OAI.CategoryTheory.DG.MarkedBimodule
open _root_.CategoryTheory

variable {S : SpatialAlgebra.PhasePair} {R : S.Reflection}
variable (M : EquivariantModel R)
variable {h : PhaseMode}

namespace CompatibleComparison

/-- Uniform extraction of unary arrows (up to identification of the kernels respecting the
designated marks). -/
def unary {a b : BoundaryColor h} (f : UnaryExpression a b) :
    TransportSquare ((M.comparisonSpan h).phaseMorphism a) ((M.comparisonSpan h).phaseMorphism b)
      (·.one f)
      (R.diskAction.one f.uno) ((M.classDiagram h).map f.erased) :=
  transportSquare ((M.comparisonSpan h).toSpatialPair_one R _root_.id f)

def binary {a b c : BoundaryColor h} (f : BinaryExpression a b c) :
    TransportSquare
      ((M.comparisonSpan h).pairPhaseMorphism
        (Prod.fst (α := MarkedObject (M.classDiagram h) a) (β := MarkedObject (M.classDiagram h) b)) Prod.snd)
      ((M.comparisonSpan h).phaseMorphism c)
      (fun pair => pair.1.two f pair.2)
      (R.diskAction.binaryOp f.two) ((M.classDiagram h).map f.erased) :=
  transportSquare ((M.comparisonSpan h).toSpatialPair_two R Prod.fst Prod.snd f)

variable {a b c d e : BoundaryColor h}
    (s : BinaryExpression a b c) (t : BinaryExpression a b d)
    (i : UnaryExpression c e) (j : UnaryExpression d e)

abbrev ComparisonSquare (R : S.Reflection) :=
  CategoryTheory.BigradedDG.Morita.QuasiFunctorSquare (R.diskAction.binaryOp s.two)
    (R.diskAction.binaryOp t.two)
  (R.diskAction.one i.uno) (R.diskAction.one j.uno)

def Correct (k : ComparisonSquare s t i j R) : Prop :=
  (binary M s).TransportsSquare (binary M t) (unary M i) (unary M j) k

lemma correct (bc : BeckChevalley ((M.classDiagram h).map s.erased)
      ((M.classDiagram h).map t.erased)
    ((M.classDiagram h).map i.erased) ((M.classDiagram h).map j.erased)) :
    ∃ k : ComparisonSquare s t i j R, k.Exact ∧ Correct M s t i j k :=
  (binary M s).exists_exactLift (binary M t) (unary M i) (unary M j) bc

variable {M s t i j} {k : ComparisonSquare s t i j R}

lemma step (hk : Correct M s t i j k)
    (x : MarkedObject (M.classDiagram h) a) (y : MarkedObject (M.classDiagram h) b) :
    ∃ e, (M.comparisonSpan h).transferHomology ((x.two s y).one i) ((x.two t y).one j)
      (k.cell (x.wire, y.wire)) = GraphBaseChange.transportId _ e := by
  rw [ComparisonSpan.transferHomology_eq]
  exact TransportSquare.map_cell hk (x, y) rfl rfl

private lemma put_transportId {D : DGCat} {x y} (e : x = y) :
    BundledDGHom.put (GraphBaseChange.transportId D e) = .one _ x := by cases e; rfl

lemma respects_evaluation (hk : Correct M s t i j k)
    (x : MarkedObject (M.classDiagram h) a) (y : MarkedObject (M.classDiagram h) b) :
    M.transferClass ((x.two s y).one i) ((x.two t y).one j)
      (k.cell (x.wire, y.wire)) = .one _ ((x.two s y).one i).label := by
  obtain ⟨e, w⟩ := step hk x y
  exact (congrArg BundledDGHom.put w).trans (put_transportId e)

end CompatibleComparison

open CompatibleComparison
variable {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} {σ : EnhancedSewing.Seam w Y}
  (c : σ.Split)

structure CompatibleComparison extends Comparison M c where
  carries (p q : SurfacePoints h Y) :
    Correct M (c.insertLeft p q) (c.insertRight p q) (c.closeOperation p) (c.closeOperation q) (square p q)

def compatibleComparison [HasBarGluing] (r : SatisfiesExcision (M.classDiagram h)) :
    CompatibleComparison M c :=
  let f (p q) :=
    correct M (c.insertLeft p q) (c.insertRight p q) (c.closeOperation p) (c.closeOperation q)
      (c.cancel_bc _ _ p q r).fst
  { square := fun p q => (f p q).choose
    exact := fun p q => (f p q).choose_spec.1
    carries := fun p q => (f p q).choose_spec.2
    transfers := fun {p q} => respects_evaluation (f p q).choose_spec.2 }

end Geometry.Skein.Collar.EquivariantModel

end

end OAI

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Set EnhancedSewing PhasedTangle FramedFamily CylinderMovie
open OAI.CategoryTheory.DG _root_.CategoryTheory

variable {h : PhaseMode} {a b c d : BoundaryColor h}

local notation "I" => Topology.Prism.interval

/-- A path of active binary operations, by a convex layout interpolation. -/
structure BinaryPath (a b d : BoundaryColor h) where
  f : I → BinaryExpression a b d
  layout : ∃ (L : InputLabels h (Fin 2))
      (p q : LabeledPlacement ctx⟦a, b⟧.color d L) (e : p.Equivalent q),
    ∀ t, Expression.ofPresentation (e.interpolate t) = (f t).expression

namespace BinaryPath
variable (w : BinaryPath a b d)

lemma smoothlyRealizable : Expression.SmoothlyRealizable (P := I) fun t => (w.f t).expression := by
  obtain ⟨_, _, _, e, k⟩ := w.layout
  refine ⟨_, fun t => e.interpolate t,
    ⟨fun t u => ((e.equivalent_dub t).symm.trans (e.equivalent_dub u)),
      fun i => (embeddingFamily_mix (e.g i) (e.align i i)).pp⟩, ?_⟩
  exact funext k |>.symm

lemma smoothFamily (x : EnhancedSewing.PhasedTangle a.site)
    (y : EnhancedSewing.PhasedTangle b.site) :
    DecoratedTangleFamily (vec ℝ) (s := unitIntervalSet) (fun t => decoratedTangle
        ((w.f t).two.obj x y)) := by
  obtain ⟨L, _, _, e, k⟩ := w.layout
  let u : (i : Fin 2) → DecoratedTangle (ctx⟦a, b⟧.color i).background :=
    BinaryExpression.includePair (decoratedTangle x) (decoratedTangle y)
  let pens (i) := (u i).field
  have fills (l : Input h (Fin 2)) :
      ∃ z : DecoratedTangle (inputColor ctx⟦a, b⟧.color l).background,
        assignInputs (a := ctx⟦a, b⟧.color) pens l = z.field := by
    cases l with
    | v i => exact ⟨u i,rfl⟩
    | mark g => exact ⟨g.obj,rfl⟩
  choose z hz using fills
  have ev (t : I) :
      decoratedTangle ((w.f t).two.obj x y) =
        (e.interpolate t).op.insert (fun i => z (L.label i)) := by
    apply DecoratedTangle.ext
    rw [(w.f t).two_act x y pens rfl rfl, ← k t, Expression.ofPresentation_actOnField,
        CompatibleEmbeddings.op_act_field]
    exact congrArg _ (funext fun i => hz _)
  simp only [ev]
  exact (opFamily (P := vec ℝ) (s := unitIntervalSet)
      (a := fun _ i => (inputColor ctx⟦a, b⟧.color (L.label i)).boundaryData) (b := fun _ => d.boundaryData)
      (fun t => e.interpolate t) (fun _ => .const _) (.const _)
      (fun i => embeddingFamily_mix (e.g i) (e.align i i))).insert_family
    (show IsCompact unitIntervalSet from isCompact_Icc) _ (fun _ => .const _)

lemma smoothlyRealizable_eval (x : ClosedExpression a) (y : ClosedExpression b) :
    Expression.SmoothlyRealizable (P := I) fun t => (w.f t).act x y :=
  w.smoothlyRealizable.sub _ _ (fun _ => .const _)

lemma guides {x : EnhancedSewing.PhasedTangle a.site} {y : EnhancedSewing.PhasedTangle b.site}
    {X Y : EnhancedSewing.PhasedTangle d.site}
    (x' : ClosedExpression a) (y' : ClosedExpression b) (ex : x'.wire = x) (ey : y'.wire = y)
    (e₀ : ((w.f 0).act x' y').wire = X) (e₁ : ((w.f 1).act x' y').wire = Y) :
    ∃ j : ObjectPath (decoratedTangle X) (decoratedTangle Y),
      (∀ t : I, j.curve t = decoratedTangle ((w.f t).two.obj x y)) ∧
      IsRealizedPath ((w.f 0).act x' y') ((w.f 1).act x' y') j.curve := by
  simp only [BinaryExpression.act_wire, ex, ey] at e₀ e₁
  subst X Y
  obtain ⟨r, hr⟩ := exists_retract (s := unitIntervalSet) ⟨_, (0 : I).prop⟩
  have hd : SmoothChangeOn R (vec ℝ) unitIntervalSet unitIntervalSet id :=
    ⟨fun _ h => h, fun _ _ => (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin⟩
  let f (t : I) := decoratedTangle ((w.f t).two.obj x y)

  refine ⟨⟨fun t => f (r t), congrArg f (hr 0), congrArg f (hr 1),
    (w.smoothFamily x y r hr).reparam hd⟩, fun t => congrArg f (hr t),
      _, w.smoothlyRealizable_eval x' y', rfl, rfl, ?_⟩
  intro t
  rw [BinaryExpression.act_wire, ex, ey]
  exact (congrArg f (hr t)).symm

lemma connect (s t : BinaryExpression a b d) (g : s.expression.erase = t.expression.erase) :
    ∃ w : BinaryPath a b d, w.f 0 = s ∧ w.f 1 = t := by
  obtain ⟨L, p, q, hp, hq, e⟩ := Expression.erase_eq.mp g
  have used (t : I) : (Expression.ofPresentation (L := L) (e.interpolate t)).used = univ := by
    rw [← s.uses, hp]
    ext
    rw [Expression.used_expose, Expression.used_expose]
  refine ⟨⟨fun t => ⟨_, used t⟩, _, _, _, e, fun _ => rfl⟩, ?_, ?_⟩
  · cases s
    dsimp
    congr
    exact (congrArg Expression.ofPresentation e.dub_zero).trans hp.symm
  · cases t
    dsimp
    congr
    exact (congrArg Expression.ofPresentation e.dub_one).trans hq.symm

end BinaryPath

namespace BinaryExpression

variable (s : BinaryExpression a b c) (i : UnaryExpression c d)

def next : BinaryExpression a b d :=
  let f := geometricArrow s.expression ≫ geometricArrow i.expression
  { expression := f.term (0 : Fin 1)
    uses := by
      apply eq_univ_of_forall
      intro k
      obtain ⟨j, h⟩ := (TermContext.active_iff f).mp (s.active.comp i.active) k
      rw [show j = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) ..] at h
      exact h }

lemma geometricArrow_next :
    geometricArrow (s.next i).expression = geometricArrow s.expression ≫
      geometricArrow i.expression :=
  (geometricArrow_eq ..).mpr rfl

lemma next_act (x : ClosedExpression a) (y : ClosedExpression b) :
    (s.next i).act x y = i.act (s.act x y) := by
  refine (geometricArrow_eq _ (geometricArrow (x := ctx⟦⟧) (i.act (s.act x y)))).mp ?_
  rw [geometricArrow_act, i.geometricArrow_act, geometricArrow_act,
    geometricArrow_next, Category.assoc]

lemma next_envelopeMap :
    (s.next i).envelopeMap = s.envelopeMap ≫ i.envelopeMap := by
  apply ActiveCat.Hom.ext
  have w := congrArg (erase h).raw.map (geometricArrow_next s i)
  rw [Functor.map_comp] at w
  erw [erase_geometricArrow (s.next i).expression, erase_geometricArrow s.expression,
      erase_geometricArrow i.expression] at w
  exact w

end BinaryExpression

namespace EquivariantModel
open Skein BallGerm SpatialAlgebra

variable {S : PhasePair} {R : S.Reflection} {M : EquivariantModel R}
variable {z : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} {σ : EnhancedSewing.Seam z Y}

variable (k : σ.Split)

def gluingPathLeft (p q : SurfacePoints h Y) :=
  (k.insertLeft p q).next (k.closeOperation p)

def gluingPathRight (p q : SurfacePoints h Y) :=
  (k.insertRight p q).next (k.closeOperation q)

lemma gluingPathExists (p q : SurfacePoints h Y) :
    ∃ w : BinaryPath (intervalColor p q) (k.cutColor q p) σ.ambient,
      w.f 0 = gluingPathLeft k p q ∧ w.f 1 = gluingPathRight k p q := by
  have e : (gluingPathLeft k p q).envelopeMap = (gluingPathRight k p q).envelopeMap := by
    unfold gluingPathLeft gluingPathRight
    rw [BinaryExpression.next_envelopeMap, BinaryExpression.next_envelopeMap]
    exact k.cancel ..
  exact BinaryPath.connect _ _ (congrArg (fun f => f.underlying.term (0 : Fin 1)) e)

def gluingPath (p q : SurfacePoints h Y) :
    BinaryPath (intervalColor p q) (k.cutColor q p) σ.ambient :=
  (gluingPathExists k p q).choose

variable {K : BallOperations} [HasMovieOperations] [BallRealization]

def FollowsWalk {p q : SurfacePoints h Y}
    (x : EnhancedSewing.PhasedTangle (intervalColor p q).site) (y : EnhancedSewing.PhasedTangle
        (k.cutColor q p).site)
    {X Y : EnhancedSewing.PhasedTangle σ.ambient.site} (P : PhasedFilm K X Y) : Prop :=
  ∃ j : ObjectPath (decoratedTangle X) (decoratedTangle Y),
    (∀ t : I, j.curve t = decoratedTangle (((gluingPath k p q).f t).two.obj x y)) ∧
      RepresentsGerms (j.trace K).val P.toPhasedDiagram

namespace Comparison

variable {k} {p q : SurfacePoints h Y}
variable (s : Comparison M k)
variable {r : FilmEvaluation K R.diskAction} {P : GradedEvaluation r} (ρ : EvaluatesPaths P)
include ρ

lemma crossing (x : MarkedObject (M.classDiagram h) (intervalColor p q))
    (y : MarkedObject (M.classDiagram h) (k.cutColor q p)) :
    ∃ F : PhasedFilm K (depart k x y).wire (arrive k x y).wire,
      FollowsWalk k x.wire y.wire F ∧ F.diagram.list = [] ∧
      r.eval F = (s.square p q).cell (x.wire, y.wire) := by
  let w := gluingPath k p q
  have e₀ :
      (w.f 0).act x.closedExpression y.closedExpression = (depart k x y).closedExpression := by
    unfold w gluingPath
    rw [(gluingPathExists k p q).choose_spec.1]
    exact BinaryExpression.next_act ..
  have e₁ :
      (w.f 1).act x.closedExpression y.closedExpression = (arrive k x y).closedExpression := by
    unfold w gluingPath
    rw [(gluingPathExists k p q).choose_spec.2]
    exact BinaryExpression.next_act ..
  obtain ⟨j, cj, g⟩ := w.guides _ _ x.wire_eq y.wire_eq
    ((congrArg ClosedExpression.wire e₀).trans (depart k x y).wire_eq)
    ((congrArg ClosedExpression.wire e₁).trans (arrive k x y).wire_eq)
  rw [e₀, e₁] at g
  obtain ⟨F, hF, -⟩ := (moviePresentation K _ _).to_ballDiagram (j.trace K)
  refine ⟨F, ⟨j, cj, hF⟩, ?_, M.transferClass_injective _ _ ?_⟩
  · have e : F.diagram.list = [] ↔ (j.trace K).val.labeledGerms = [] := by
      rw [← hF.labeledGerms, List.map_eq_nil_iff]
    rw [e]
    exact (j.flattenEnds.run_spec K j.flattenEnds_constantNearEnds).pins

  · rw [← P.via _ _ hF, s.transfers]
    exact (M.movieEvaluation ρ h).baton_motion (depart k x y) (arrive k x y) j g

def crossingBalance : σ.Balance Cylinder.labelOperations r :=
  let f (p q) (x y) := s.crossing (p := p) (q := q) ρ
    (MarkedObject.ofWire (M.classDiagram h) _ x)
    (MarkedObject.ofWire (M.classDiagram h) _ y)
  { toJoin := k.gluing
    square := s.square
    slide := fun p q x y => (f p q x y).choose
    plain := fun p q x y => (f p q x y).choose_spec.2.1
    eval := fun p q x y => (f p q x y).choose_spec.2.2 }

lemma crossingCutHom (sc : (M.movieEvaluation ρ h).HasTransverseEvaluation k) :
    Seam.ExcisionLaw (s.crossingBalance ρ) where
  excise := s.exact
  lengthZero p q x y a := (s.exact_cuts ρ sc).lengthZero p q x y a

end Comparison

end EquivariantModel

end

end OAI.Geometry.Skein.Collar
