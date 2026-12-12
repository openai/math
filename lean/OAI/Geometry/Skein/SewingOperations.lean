import OAI.CategoryTheory.BigradedDG.Morita.Fractions
import OAI.Geometry.Manifold.OrientedEmbeddings
import OAI.Geometry.Skein.EnhancedSewing.PhasedPoints
import OAI.Geometry.Skein.SignedDisk.Closure

/-!
Unary and binary operations on tangle categories are compatible with stacking and transport of
films.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

variable {K : BallOperations} {c : FilmComposition K} {z : Placements K}

abbrev DuoArrow {s t u : Site} (A : Morita.IndexedCategory s.obj) (B : Morita.IndexedCategory t.obj)
    (C : Morita.IndexedCategory u.obj)
    (d : BinaryPlacement s t u) :=
  Morita.QuasiFunctor (A ⊠ B) C (Function.uncurry d.obj)

structure FilmRepresentation (c : FilmComposition K) {s : Site}
    (A : Morita.IndexedCategory s.obj) where
  get {a b : s.obj} : TangleCategory.Hom K a b →ₗ[ℂ] A.cohomHom a b
  graded {a b : s.obj} (w : Films K a b) :
    Morita.Homogeneous (degree w) (get (mkClass w))
  comp {a b d : s.obj} (x : TangleCategory.Hom K b d) (y : TangleCategory.Hom K a b) :
    get (c.comp x y) = get x ⋄ get y
  id (a : s.obj) : get (c.id a) = A.one a

structure BijectiveRepresentation {s : Site} {A : Morita.IndexedCategory s.obj}
    (a : FilmRepresentation c A) :
    Prop where
  bij (x y : s.obj) : Function.Bijective (a.get (a := x) (b := y))

def Sends (z : Placements K) {s t : Site} {A : Morita.IndexedCategory s.obj}
    {B : Morita.IndexedCategory t.obj}
    (a : FilmRepresentation c A) (b : FilmRepresentation c B) {p : UnaryPlacement s t}
      (F : Morita.QuasiFunctor A B p.obj) : Prop :=
  ∀ ⦃i j : s.obj⦄ (x : TangleCategory.Hom K i j),
    b.get (z.one p x) = F.mapCohomology (a.get x)

def Sends₂ (z : Placements K) {s t u : Site} {A : Morita.IndexedCategory s.obj}
    {B : Morita.IndexedCategory t.obj} {C : Morita.IndexedCategory u.obj}
    (a : FilmRepresentation c A) (b : FilmRepresentation c B) (r : FilmRepresentation c C)
    {p : BinaryPlacement s t u} (F : DuoArrow A B C p) : Prop :=
  ∀ ⦃i i' : s.obj⦄ ⦃j j' : t.obj⦄ (x : TangleCategory.Hom K i i') (y : TangleCategory.Hom K j j'),
    r.get (z.two p x y) = F.mapCohomology₂ (a.get x) (b.get y)

abbrev FrameRow := Configuration Manifold.Collars.planeDisk

abbrev diskSite (p q : FrameRow) := spanSite Manifold.Collars.planeDisk p q

structure DiskCategories (c : FilmComposition K) (z : Placements K) where
  diagramCategory (p q : FrameRow) : Morita.IndexedCategory (diskSite p q).obj
  representation (p q) : FilmRepresentation c (diagramCategory p q)
  fullyFaithful (p q) : BijectiveRepresentation (representation p q)
  stack (p q r) : DuoArrow (diagramCategory p q) (diagramCategory q r) (diagramCategory p r) (z.stack p q r)
  sends (p q r) :
    Sends₂ z (representation p q) (representation q r) (representation p r) (stack p q r)

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

variable {K : BallOperations} {c : FilmComposition K} {z : Placements K}

/-- Spatial categories marked by actual tangles and paths. -/
structure TangleCategories where
  C (s : Site) : Morita.IndexedCategory s.obj
  one {s t : Site} (p : UnaryPlacement s t) : Morita.QuasiFunctor (C s) (C t) p.obj
  binaryOp {s t u : Site} (p : BinaryPlacement s t u) : DuoArrow (C s) (C t) (C u) p

abbrev TangleCategories.cell (P : TangleCategories) {Y : Manifold.Collars.OrientedManifold 2}
    (p q : Configuration Y) :=
  P.C (spanSite Y p q)

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.QuasiFunctor.tensor
set_option genInjectivity false in
structure DiskExtension (b : DiskCategories c z) where
  categories : TangleCategories
  representation (p q : FrameRow) : FilmRepresentation c (categories.C (diskSite p q))
  diskComparison (p q) : Morita.QuasiFunctor (b.diagramCategory p q) (categories.C (diskSite p q)) id
  cmpFF (p q) : (diskComparison p q).FullyFaithful
  cmpLog {p q} {a d : (diskSite p q).obj} (x : TangleCategory.Hom K a d) :
    (diskComparison p q).mapCohomology ((b.representation p q).get x) = (representation p q).get x
  cmpStack (p q r) :
    ((b.stack p q r).compose (diskComparison p r)).MarkedIso
      (((diskComparison p q).tensor (diskComparison q r)).compose (categories.binaryOp (z.stack p q r)))
  unaryPlacementAction {p q r s} (d : UnaryPlacement (diskSite p q) (diskSite r s)) :
    Sends z (representation p q) (representation r s) (p := d) (categories.one d)
  binaryPlacementAction {p q r s i j} (d : BinaryPlacement (diskSite p q) (diskSite r s) (diskSite i j)) :
    Sends₂ z (representation p q) (representation r s) (representation i j) (p := d) (categories.binaryOp d)

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory

set_option genInjectivity false

/-- Spatial baseline. -/
structure PhasedCategories where
  emptyBoundaryOps : EmptyBoundaryOps
  C {h : PhaseMode} (s : PhasedSite h) : Morita.IndexedCategory s
  one {h : PhaseMode} {s t : PhasedSite h} (p : UnaryOp s t) :
    Morita.QuasiFunctor (C s) (C t) p.obj
  binaryOp {h : PhaseMode} {s t u : PhasedSite h} (p : BinaryOp s t u) :
    Morita.QuasiFunctor (C s ⊠ C t) (C u) (Function.uncurry p.obj)
  rev {h : PhaseMode} (s : PhasedSite h) :
    Morita.QuasiFunctor (C s) (C s.minus).op PhasedTangle.minus
  revFF {h : PhaseMode} (s : PhasedSite h) : (rev s).FullyFaithful

namespace PhasedCategories
variable (R : PhasedCategories)

abbrev emptyBoundaryCategory (h : PhaseMode) (M : Manifold.Collars.CollaredPiece 2) := R.C (nil h M)

abbrev closedCategory (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 3) :=
  R.C (closedSite h Y)

abbrev unaryPlacementAction (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :=
  R.one (R.emptyBoundaryOps.one h M N e)

end PhasedCategories

def NoCompactInteriorComponent (M : Manifold.Collars.CollaredPiece 2) : Prop :=
  ∀ x : M.inside.X, ¬IsCompact (connectedComponent x)

open Function

/-- A relative logarithm, one lift to another. -/
def PhaseEquivalentOn {X : Type} [TopologicalSpace X] (R : Set X) (u v : X → Circle) : Prop :=
  ∃ g : X → ℝ, ContinuousOn g R ∧
    (∃ W : Set X, IsCompact W ∧ _root_.Function.support g ⊆ W) ∧
    ∀ x ∈ R, Circle.exp (g x) * u x = v x

variable {h : PhaseMode}

def PhaseDecomposition {s : PhasedSite h} {A : Morita.IndexedCategory s}
    {B : Morita.IndexedCategory s.site.obj}
    (f : Morita.QuasiFunctor A B PhasedTangle.tangle) : Prop :=
  ∀ (x y : PhasedTangle s) (I : Type) [DecidableEq I] (v : I → PhaseData (s := s) y.tangle),
    (∀ u : PhaseData (s := s) y.tangle, ∃! i, PhaseEquivalentOn Set.univ u.phase (v i).phase) →
    Function.Bijective
      (DirectSum.toModule ℂ I
        (B.cohomHom x.tangle y.tangle)
        (fun i => (f.mapCohomology (i := x) (i' := (v i).toTangle)).toLinearMap))

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.QuasiFunctor.tensor

structure PhaseLift (P : TangleCategories) where
  phased : PhasedCategories
  drop {h : PhaseMode} (s : PhasedSite h) : Morita.QuasiFunctor (phased.C s) (P.C s.site) PhasedTangle.tangle
  bare (s : PhasedSite .bare) : (drop s).FullyFaithful
  phaseDecomposition (s : PhasedSite .lifted) (air : NoCompactInteriorComponent s.piece) : PhaseDecomposition (drop s)
  forget_unary {h : PhaseMode} {s t : PhasedSite h} (p : UnaryOp s t) :
    ((phased.one p).compose (drop t)).MarkedIso
      ((drop s).compose (P.one p.underlying))
  forget_binary {h : PhaseMode} {s t u : PhasedSite h} (p : BinaryOp s t u) :
    ((phased.binaryOp p).compose (drop u)).MarkedIso
      (((drop s).tensor (drop t)).compose (P.binaryOp p.underlying))
  compress (h : PhaseMode) (M N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    e.Compresses → (phased.unaryPlacementAction h M N e).FullyFaithful

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open TangleCategory Skein Manifold.Gluing Manifold.Cutting Set Function
open scoped _root_.Manifold _root_.Topology

variable {K : BallOperations} {W : OrientedAmbient} {h : PhaseMode}

structure PhasedDiagram (h : PhaseMode) (K : BallOperations) (W : OrientedAmbient) where
  diagram : TangleCategory.Filling K W
  phase : W.X → Circle
  compatiblePhase : CompatiblePhase h diagram.w diagram.exterior phase

def PhasedDiagram.AmbientIsotopic (a b : PhasedDiagram h K W) : Prop :=
  ∃ f : ℝ → W.atlas.Diffeo W.atlas,
    (f 0 : W.X → W.X) = id ∧
    ((SmoothStructure.self ℝ (show Module.finrank ℝ ℝ = 1 by simp)).prod
      W.atlas).SmoothMap W.atlas (fun (r, x) => f r x) ∧
    (∃ s : Set W.X, IsCompact s ∧ ∀ r, EqOn (f r) id sᶜ) ∧
    a.diagram.w = pullFrame W.toOpenManifold (f 1) b.diagram.w ∧
    a.diagram.Sends (f 1) b.diagram.list ∧
    EqOn (b.phase ∘ f 1) a.phase a.diagram.exterior

def PhasedDiagram.PhaseEqOnExterior (a b : PhasedDiagram h K W) : Prop :=
  EqOn a.phase b.phase a.diagram.exterior

variable {I V : Type} [AddCommGroup V] [Module ℂ V]

structure RespectsRelations (p : I → PhasedDiagram h K W) (v : I → V) : Prop where
  isotopy (i j) : (p i).AmbientIsotopic (p j) → v i = v j
  phaseEquiv (i j) : (p i).diagram = (p j).diagram → PhaseEquivalentOn (p i).diagram.exterior (p i).phase (p j).phase → v i = v j
  insert (i j) : (p i).PhaseEqOnExterior (p j) → (p i).diagram.Insert (p j).diagram → v i = v j
  reparametrize (i j) : (p i).PhaseEqOnExterior (p j) →
    List.Forall₂ LabelledBall.Reparametrizes (p i).diagram.list (p j).diagram.list →
    EqOn (p i).diagram.w (p j).diagram.w (p i).diagram.exterior → v i = v j
  gradedSwap (i j) (l r a b) :
    (p i).PhaseEqOnExterior (p j) → (p i).diagram.w = (p j).diagram.w →
    (p i).diagram.list = l ++ (a :: b :: r) →
    (p j).diagram.list = l ++ (b :: a :: r) →
    v i = ((-1 : ℂ) ^ (a.lbl.g.1 * b.lbl.g.1)) • v j
  linearInLabel (i j k) (l r h L g) (x y : K.Label L g) (α β : ℂ) :
    (p i).PhaseEqOnExterior (p j) → (p i).PhaseEqOnExterior (p k) →
    (p i).diagram.w = (p j).diagram.w → (p i).diagram.w = (p k).diagram.w →
    (p i).diagram.list = relist l r h (α • x + β • y) →
    (p j).diagram.list = relist l r h x →
    (p k).diagram.list = relist l r h y →
    v i = α • v j + β • v k

variable {s t r : PhasedSite h}

abbrev PhasedSite.movieDomain (s : PhasedSite h) := interval s.piece.inside

structure PhasedFilm (K : BallOperations) {s : PhasedSite h} (x y : PhasedTangle s)
    extends PhasedDiagram h K s.movieDomain where
  strip : diagram ∈ Films K x.tangle y.tangle
  small : IsCompact (closure (s.piece.interiorInclusion '' (Prod.fst '' mulSupport phase)))
  collar : ∃ d : OpenUnit,
    (∀ z t, t < d → phase (z, t) = x.phase z) ∧
    (∀ z (t : OpenUnit), 1-t.val < d.val → phase (z, t) = y.phase z) ∧
    (∀ z a t, a < d → phase (s.piece.body.innerCollar (z, a), t) = s.ends.phase z)

variable {x y z : PhasedTangle s}

abbrev PhasedFilm.film (p : PhasedFilm K x y) : Films K x.tangle y.tangle := ⟨p.diagram, p.strip⟩

abbrev PhasedFilm.eval (p : PhasedFilm K x y) := degree p.film

def PhasedFilm.Id (p : PhasedFilm K x x) : Prop :=
  ProductFilling p.film ∧ p.phase = x.phase ∘ Prod.fst

def PhasedFilm.Stacks (p : PhasedFilm K y z) (q : PhasedFilm K x y) (r : PhasedFilm K x z) : Prop :=
  Join p.film q.film r.film ∧
    q.phase = r.phase ∘ Prod.map id lower ∧ p.phase = r.phase ∘ Prod.map id upper

def PhasedFilm.FixedOn (p : PhasedFilm K x y) (S : Set s.piece.inside.X) : Prop :=
  SupportedIn p.film S ∧ EqOn p.phase (x.phase ∘ Prod.fst) (Prod.fst ⁻¹' S)

def PhasedFilm.IsPart (p : PhasedFilm K x y) (e : Placement s.site t.site)
    {v w : PhasedTangle t} (q : PhasedFilm K v w) (l : List (LabelledBall K t.movieDomain)) :
      Prop :=
  RestrictsTo e p.diagram q.diagram l ∧ p.phase = q.phase ∘ Prod.map e.f id

def UnaryOp.ActsOnFilms (d : UnaryOp s t) (p : PhasedFilm K x y)
    (q : PhasedFilm K (d.obj x) (d.obj y)) :
    Prop :=
  p.IsPart d.embedding q q.diagram.list ∧ q.FixedOn (range d.embedding.f)ᶜ

def BinaryOp.ActsOnFilms (d : BinaryOp s t r) {a b : PhasedTangle t} (p : PhasedFilm K x y)
    (q : PhasedFilm K a b)
    (k : PhasedFilm K (d.obj x a) (d.obj y b)) : Prop :=
  (∃ l m, k.diagram.list = l ++ m ∧ p.IsPart d.leftEmbedding k l ∧ q.IsPart d.rightEmbedding k m) ∧
    k.FixedOn (range d.leftEmbedding.f ∪ range d.rightEmbedding.f)ᶜ

def PhasedFilm.MapsTo (p : PhasedFilm K x y) {v w : PhasedTangle t} (q : PhasedFilm K v w)
    (f : s.movieDomain.X → t.movieDomain.X) : Prop :=
  p.diagram.Sends f q.diagram.list ∧
  p.diagram.w = pullFrame s.movieDomain.toOpenManifold f q.diagram.w ∧
  EqOn p.phase (q.phase ∘ f) p.diagram.exterior

def revTime (s : PhasedSite h) (z : s.movieDomain.X) : s.minus.movieDomain.X :=
  (z.1, ⟨1-z.2.val, sub_pos.mpr z.2.2.2, sub_lt_self _ z.2.2.1⟩)

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

set_option genInjectivity false

/-- Value on all cylinders. -/
structure FilmEvaluation (K : BallOperations) (r : PhasedCategories) where
  eval {h : PhaseMode} {s : PhasedSite h} {a b : PhasedTangle s} (p : PhasedFilm K a b) : (r.C s).cohomHom a b
  degree {h : PhaseMode} {s : PhasedSite h} {a b : PhasedTangle s} (p : PhasedFilm K a b) :
    Morita.Homogeneous p.eval (eval p)
  respectsRelations {h : PhaseMode} {s : PhasedSite h} (a b : PhasedTangle s) :
    RespectsRelations PhasedFilm.toPhasedDiagram (eval (a := a) (b := b))
  eval_id {h : PhaseMode} {s : PhasedSite h} {a : PhasedTangle s} (p : PhasedFilm K a a) :
    p.Id → eval p = (r.C s).one a
  comp {h : PhaseMode} {s : PhasedSite h} {a b c : PhasedTangle s}
      (p : PhasedFilm K b c) (q : PhasedFilm K a b) (j : PhasedFilm K a c) :
    p.Stacks q j → eval j = eval p ⋄ eval q
  eval_unary {h : PhaseMode} {s t : PhasedSite h} (d : UnaryOp s t) {a b : PhasedTangle s} (p : PhasedFilm K a b) (k) :
    d.ActsOnFilms p k → eval k = (r.one d).mapCohomology (eval p)
  eval_binary {h : PhaseMode} {s t u : PhasedSite h} (d : BinaryOp s t u)
    {a b : PhasedTangle s} {i j : PhasedTangle t} (p : PhasedFilm K a b) (q : PhasedFilm K i j) (k) :
    d.ActsOnFilms p q k → eval k = (r.binaryOp d).mapCohomology₂ (eval p) (eval q)
  turn {h : PhaseMode} {s : PhasedSite h} {a b : PhasedTangle s} (p : PhasedFilm K a b)
    (q : PhasedFilm K b.minus a.minus) :
    p.MapsTo q (revTime s) → eval q = (r.rev s).mapCohomology (eval p)

variable {K : BallOperations} {c : FilmComposition K} {z : Placements K}
variable {b : DiskCategories c z}

/-- Cylinder comparison including on plain chambers and erasure. -/
structure GeometricRepresentation (S : DiskExtension b) (L : PhaseLift S.categories) where
  representation (s : Site) : FilmRepresentation c (S.categories.C s)
  diskSite_eq (p q : FrameRow) : representation (diskSite p q) = S.representation p q
  sends {s t : Site} (d : UnaryPlacement s t) :
    Sends z (representation s) (representation t) (p := d) (S.categories.one d)
  sends₂ {s t u : Site} (d : BinaryPlacement s t u) :
    Sends₂ z (representation s) (representation t) (representation u) (p := d) (S.categories.binaryOp d)
  eval_phasedFilm : FilmEvaluation K L.phased
  erase {h : PhaseMode} {s : PhasedSite h} {a d : PhasedTangle s} (p : PhasedFilm K a d) :
    (L.drop s).mapCohomology (eval_phasedFilm.eval p) = (representation s.site).get (mkClass p.film)

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Manifold.Gluing Manifold.Cutting Set Function
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

abbrev SurfacePoints (h) (Y : Manifold.Collars.OrientedManifold 2) :=
  PhasedPoints h Y.toOpenManifold

def phasedPoints {B : OpenManifold 2} (p : PhasedPoints h B) : ℤ := p.points.sites.card

def positiveCount (p : SurfacePoints h Y) : ℤ :=
  (p.points.sites.filter (positiveAt p.points ·)).card

def chargeDifference (p q : SurfacePoints h Y) : ℤ := positiveCount p - positiveCount q

structure PointUnionOp where
  union {h : PhaseMode} {M N : OpenManifold 2} (p : PhasedPoints h M) (q : PhasedPoints h N) :
    PhasedPoints h (M.sum N)

def PointUnionOp.disjointUnion (f : PointUnionOp) {M N : OpenManifold 2} (p : PhasedPoints h M)
    (q : PhasedPoints h N) :=
  letI := p.decidableEqZero; letI := q.decidableEqZero
  if p = 0 ∧ q = 0 then 0 else f.union p q

structure PointUnion extends PointUnionOp where
  rule {h : PhaseMode} {M N : OpenManifold 2} (p : PhasedPoints h M) (q : PhasedPoints h N) :
    (toPointUnionOp.disjointUnion p q).points.w = (p.points.ends q.points).w ∧
    (toPointUnionOp.disjointUnion p q).phase = Sum.elim p.phase q.phase

abbrev PointUnion.atQ (e : PointUnion) (p q : SurfacePoints h Y) : PhasedSite h :=
  ⟨Y.cylinder, e.disjointUnion p q⟩

def PhasedTangle.unminus {s : PhasedSite h} (x : PhasedTangle s.minus) : PhasedTangle s :=
  ⟨⟨x.tangle.w, x.tangle.neat, x.tangle.collar, x.tangle.relCompact⟩, x.phase, x.compatiblePhase,
      x.collar, x.compactSupport⟩

def PhasedSite.orient (s : PhasedSite h) (d : Orientation.Field s.piece.body.inner.domain) :
    PhasedSite h :=
  ⟨⟨s.piece.bd, { s.piece.cell with orientation := d }⟩, s.ends⟩

def PhasedTangle.orient {s : PhasedSite h} (d : Orientation.Field s.piece.body.inner.domain)
    (x : PhasedTangle s) :
    PhasedTangle (s.orient d) :=
  ⟨⟨x.tangle.w, x.tangle.neat, x.tangle.collar, x.tangle.relCompact⟩, x.phase, x.compatiblePhase,
      x.collar, x.compactSupport⟩

def PhasedCategories.unrev (R : PhasedCategories) (s : PhasedSite h) :
    Morita.QuasiFunctor (R.C s.minus) (R.C s).op PhasedTangle.unminus :=
  let F := fun d =>
    Morita.QuasiFunctor (R.C s.minus) (R.C (s.minus.orient d)).op (PhasedTangle.orient d)
  Eq.mp (congrArg F s.piece.cell.orientation.neg_neg) (R.rev s.minus)

def reverseBand (x : Band) : Band :=
  ⟨-x.val, by rcases x with ⟨x, h, k⟩; constructor <;> dsimp <;> linarith⟩

structure CylinderOps extends PointUnion where
  straight {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p : SurfacePoints h Y) :
    PhasedTangle (toPointUnion.atQ p p)
  through {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p : SurfacePoints h Y) :
    (straight p).tangle.w =
      pullFrame (cylinder Y) (B := Y.toOpenManifold) Prod.fst p.points.w ∧
    (straight p).phase = p.phase ∘ Prod.fst
  stack {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p q r : SurfacePoints h Y) :
    BinaryOp (toPointUnion.atQ p q) (toPointUnion.atQ q r) (toPointUnion.atQ p r)
  stack_maps {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p q r : SurfacePoints h Y) :
    (stack p q r).leftEmbedding.f = Prod.map id leftHalf ∧
    (stack p q r).rightEmbedding.f = Prod.map id rightHalf
  mid {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p q r : SurfacePoints h Y) (a b) (x : Y.X) :
    ((stack p q r).underlying.obj a b).w (x, 0) = (straight q).tangle.w (x, 0)
  backtrack {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p q : SurfacePoints h Y) :
    UnaryOp (toPointUnion.atQ p q) (toPointUnion.atQ q p).minus
  bounce_map {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p q : SurfacePoints h Y) :
    (backtrack p q).embedding.f = Prod.map id reverseBand

namespace CylinderOps

variable (b : CylinderOps) (R : PhasedCategories) (p q r : SurfacePoints h Y)

abbrev cylinderTangle := PhasedTangle (b.atQ p q)

abbrev bar {p q : SurfacePoints h Y} (x : b.cylinderTangle p q) : b.cylinderTangle q p :=
  PhasedTangle.unminus ((b.backtrack p q).obj x)

abbrev cylinderCategory := R.C (b.atQ p q)

abbrev mul :
    Morita.QuasiFunctor (b.cylinderCategory R p q ⊠ b.cylinderCategory R q r)
      (b.cylinderCategory R p r)
    (uncurry (b.stack p q r).obj) :=
  R.binaryOp _

def mirror : Morita.QuasiFunctor (b.cylinderCategory R p q) (b.cylinderCategory R q p).op b.bar :=
  (R.one (b.backtrack p q)).compose (R.unrev _)

end CylinderOps

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

variable {K : BallOperations} {c : FilmComposition K} {z : Placements K}

open SignedDisk
variable {F : Sector} {V : TangleAction K z.toTangleOperations F}

set_option genInjectivity false in
structure WebComparison (M : TangleComparison c z V) where
  base : DiskCategories c z

  read (p q : OrderedConfig) : Morita.QuasiFunctor (base.diagramCategory p.config q.config)
    (F.field p q).underlying (V.obj (p := p) (q := q))
  on_history {p q : OrderedConfig} {a b : DiskTangle p q} (x : TangleCategory.Hom K a b) :
    (read p q).mapCohomology ((base.representation p.config q.config).get x) = M.equiv x
  vertical (p q r : OrderedConfig) :
    let m := Composition.stack (J := V.juxtaposition) p q r
    (((read p q).tensor (read q r)).compose (Morita.toQuasiFunctor (m.functor F))).Comparison
      ((base.stack p.config q.config r.config).compose (read p r))
      (fun i => (V.chainIso m i.1 i.2).val)

lemma WebComparison.readFF {M : TangleComparison c z V} (h : WebComparison M)
    (p q : OrderedConfig) :
    (h.read p q).FullyFaithful := by
  intro i j
  have g := (h.base.fullyFaithful ..).bij (show DiskTangle p q from i) j
  rw [← Function.Bijective.of_comp_iff _ g, Function.comp_def,
    funext (h.on_history (p := p) (q := q) (a := i) (b := j))]
  exact M.equiv.bijective

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {f : I → J}

def CategoryTheory.BigradedDG.Morita.QuasiFunctor.toEnd (F : Morita.QuasiFunctor A B f) (i j)
    (e : f i = j) :
    Morita.AlgebraMorphism (A.endAlgebra i) (B.endAlgebra j) :=
  F.sub _ _ id fun _ => e

theorem CategoryTheory.BigradedDG.Morita.QuasiFunctor.endAt_h (F : Morita.QuasiFunctor A B f)
    (i : I) (x : A.cohomHom i i) :
    (F.endAt i).mapCohomology (i := ()) (i' := ()) x = F.mapCohomology x :=
  rfl

namespace Geometry.Skein.EnhancedSewing

variable {K : BallOperations} {h : PhaseMode} {s t : PhasedSite h}

def UnaryOp.MapsTo (d : UnaryOp s t) {a : PhasedTangle s} (p : PhasedFilm K a a)
    {b : PhasedTangle t} (q : PhasedFilm K b b) : Prop :=
  p.IsPart d.embedding q q.diagram.list ∧ q.FixedOn (Set.range d.embedding.f)ᶜ

variable {R : PhasedCategories}

theorem FilmEvaluation.mapsTo (Q : FilmEvaluation K R) (d : UnaryOp s t) {a : PhasedTangle s}
    {b : PhasedTangle t} (e : d.obj a = b)
    (p : PhasedFilm K a a) (q : PhasedFilm K b b) (g : d.MapsTo p q) :
    ((R.one d).toEnd a b e).mapCohomology (i := ()) (i' := ()) (Q.eval p) = Q.eval q := by
  cases e
  exact ((R.one d).endAt_h _ _).trans (Q.eval_unary d p q g).symm

abbrev PhasedCategories.vacuumEnd (R : PhasedCategories) (h)
    (M : Manifold.Collars.CollaredPiece 2) :=
  (R.emptyBoundaryCategory h M).endAlgebra emptyTangle

def PhasedCategories.post (R : PhasedCategories) (h) (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    Morita.AlgebraMorphism (R.vacuumEnd h M) (R.vacuumEnd h N) :=
  (R.unaryPlacementAction h _ _ e).toEnd _ _ (R.emptyBoundaryOps.unary_empty ..)

end Geometry.Skein.EnhancedSewing

end

end OAI

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Manifold.Gluing Manifold.Cutting Set Function
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

variable {K : BallOperations} {R : PhasedCategories}

set_option genInjectivity false

namespace CylinderOps
variable (b : CylinderOps) (s : FilmEvaluation K R) (p q : SurfacePoints h Y)

structure Adjunction where
  adj : Morita.DerivedEquivalence (((b.mirror R p q).bimodule).shiftQ (chargeDifference p q))
           ((b.mul R p q p).bimodule.split (b.straight p))
  cup (a : b.cylinderTangle p q) :
    PhasedFilm K (b.straight p) ((b.stack p q p).obj a (b.bar a))
  shift (a : b.cylinderTangle p q) : (cup a).eval = (0, chargeDifference p q)
  plain (a : b.cylinderTangle p q) : (cup a).diagram.list = []
  points (a : b.cylinderTangle p q) :
    adj.cohomMap (i := a) (j := b.bar a) ((b.mirror R p q).bimodule.shiftQClass (chargeDifference p q) ((b.mirror R p q).mark a)) =
      (b.mul R p q p).bimodule.rightAction (j' := b.straight p) ((b.mul R p q p).mark (a, b.bar a)) (s.eval (cup a))

end CylinderOps

structure CylinderAdjunctions (s : FilmEvaluation K R) where
  cylinderOps : CylinderOps
  bend {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (p q : SurfacePoints h Y) : cylinderOps.Adjunction s p q

end

end OAI.Geometry.Skein.EnhancedSewing

/-! ## Injectivity from orbit -/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open Set Function OAI.Algebra.BigradedComplex TangleCategory
open Manifold.Gluing Manifold.Cutting

namespace PhaseEquivalentOn
variable {X : Type} [TopologicalSpace X] {R : Set X}
  {u v w : X → Circle}

lemma refl (R) (u : X → Circle) : PhaseEquivalentOn R u u :=
  ⟨0, continuousOn_const,
    ⟨∅, isCompact_empty, by simp⟩,
    fun _ _ => by rw [Pi.zero_apply,Circle.exp_zero,one_mul]⟩

lemma symm (h : PhaseEquivalentOn R u v) : PhaseEquivalentOn R v u := by
  obtain ⟨f, c, ⟨K, k, s⟩, e⟩ := h
  refine ⟨-f, c.neg, ⟨K, k, by simpa using s⟩, fun x hx => ?_⟩
  rw [← e x hx, Pi.neg_apply, Circle.exp_neg, inv_mul_cancel_left]

lemma trans (h : PhaseEquivalentOn R u v) (h' : PhaseEquivalentOn R v w) :
    PhaseEquivalentOn R u w := by
  obtain ⟨f, c, ⟨K, k, s⟩, e⟩ := h
  obtain ⟨g, d, ⟨L, l, t⟩, z⟩ := h'
  refine ⟨g+f, d.add c, ⟨L ∪ K, l.union k, (support_add ..).trans (union_subset_union t s)⟩,
    fun x hx => ?_⟩
  rw [Pi.add_apply, Circle.exp_add, mul_assoc, e x hx, z x hx]

end PhaseEquivalentOn

namespace PhaseData
variable {h : PhaseMode} {s : PhasedSite h} {x : s.site.obj}

def equivalence : Setoid (PhaseData (s := s) x) :=
  ⟨fun u v => PhaseEquivalentOn univ u.phase v.phase,
    fun _ => .refl .., PhaseEquivalentOn.symm, PhaseEquivalentOn.trans⟩

abbrev Lifts (s : PhasedSite h) (x : s.site.obj) := Quotient (equivalence (s := s) (x := x))

def liftOf (u : PhaseData (s := s) x) : Lifts s x :=
  Quotient.mk _ u

lemma lift_iff (u v : PhaseData (s := s) x) :
    liftOf u = liftOf v ↔ PhaseEquivalentOn univ u.phase v.phase :=
  ⟨Quotient.exact, @Quotient.sound _ equivalence u v⟩

lemma through (u : PhaseData (s := s) x) :
    ∃ v : Lifts s x → PhaseData (s := s) x,
      RightInverse v liftOf ∧ v (liftOf u) = u := by
  classical
  exact ⟨fun i => if i = liftOf u then u else i.out,
    fun i => by
      dsimp only
      split
      · exact Eq.symm ‹_›
      exact Quotient.out_eq _,
    ite_eq_left rfl⟩

lemma unique {v : Lifts s x → PhaseData (s := s) x} (hv : RightInverse v liftOf)
    (u : PhaseData (s := s) x) :
    ∃! i, PhaseEquivalentOn univ u.phase (v i).phase := by
  exact ⟨liftOf u, (lift_iff ..).mp (hv _).symm,
    fun _ hi => ((lift_iff ..).mpr hi |>.trans (hv _)).symm⟩

end PhaseData

variable {h : PhaseMode} {s : PhasedSite h} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory s}
  {B : CategoryTheory.BigradedDG.Morita.IndexedCategory s.site.obj}

lemma PhaseDecomposition.inj {f : CategoryTheory.BigradedDG.Morita.QuasiFunctor A B
      PhasedTangle.tangle} (o : PhaseDecomposition f) (x y : PhasedTangle s) :
    Injective (f.mapCohomology (i := x) (i' := y)) := by
  classical
  let u : PhaseData (s := s) y.tangle := ⟨y.phase, y.compatiblePhase, y.collar, y.compactSupport⟩
  obtain ⟨v, hv, eu⟩ := PhaseData.through u
  have hAux (i) : Injective (f.mapCohomology (i := x) (i' := (v i).toTangle)) := by
    intro a b e
    apply DirectSum.of_injective (β := fun j => A.cohomHom x (v j).toTangle) i
    change (DirectSum.lof ℂ _ (fun j => A.cohomHom x (v j).toTangle) i) a = DirectSum.lof ℂ _ _ i b
    apply (o x y _ v (PhaseData.unique hv)).injective
    rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
    exact e
  have k := hAux u.liftOf
  rw [eu] at k
  exact k

lemma PhaseLift.inj {P : TangleCategories} (L : PhaseLift P) {t : PhasedSite .lifted}
    (vent : NoCompactInteriorComponent t.piece)
    (x y : PhasedTangle t) :
    Injective ((L.drop t).mapCohomology (i := x) (i' := y)) :=
  (L.phaseDecomposition t vent).inj x y

namespace NoCompactInteriorComponent
variable {M N : Manifold.Collars.CollaredPiece 2}

private lemma localCC (M : Manifold.Collars.CollaredPiece 2) :
    LocallyConnectedSpace M.inside.X := by
  let : LocallyConnectedSpace M.inside.atlas.H :=
    M.inside.atlas.I.toHomeomorph.locallyConnectedSpace
  exact ChartedSpace.locallyConnectedSpace M.inside.atlas.H _

lemma at_point (p : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (cl : IsClosed (range p.f))
    (v : NoCompactInteriorComponent M) (x : M.inside.X) :
    ¬ IsCompact (connectedComponent (p.f x)) := by
  intro k
  have h : Topology.IsClosedEmbedding p.f := ⟨p.embedding.isEmbedding, cl⟩
  apply v x
  exact (h.isCompact_preimage k).of_isClosed_subset isClosed_connectedComponent
    (p.embedding.continuous.mapsTo_connectedComponent x)

lemma via_cover {I : Type*} {Q : I → Manifold.Collars.CollaredPiece 2}
    (p : ∀ i, Manifold.Collars.OrientedEmbedding (Q i).inside N.inside)
    (dis : Pairwise fun i j => Disjoint (range (p i).f) (range (p j).f))
    (cov : ∀ y, ∃ i, y ∈ range (p i).f)
    (v : ∀ i, NoCompactInteriorComponent (Q i)) : NoCompactInteriorComponent N := by
  intro y
  obtain ⟨i, x, rfl⟩ := cov y
  refine at_point _ ?_ (v i) _
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨j, hj⟩ := cov y
  have ne : i ≠ j := by rintro rfl; exact hy hj
  exact ⟨_, (dis ne).symm.subset_compl_right, (p j).embedding.isOpen_range, hj⟩

lemma of_meets_boundary
    (reach : ∀ x : M.inside.X, ∃ y,
      M.body.collar.boundary y ∈ connectedComponent (M.interiorInclusion x)) : NoCompactInteriorComponent M := by
  intro x k
  have := localCC M
  have c : IsClopen (M.interiorInclusion '' connectedComponent x) :=
    ⟨(k.image M.body.inner.open_emb.continuous).isClosed,
      M.body.inner.open_emb.isOpenMap _ isOpen_connectedComponent⟩
  obtain ⟨y, h⟩ := reach x
  obtain ⟨z, _, e⟩ := c.connectedComponent_subset (mem_image_of_mem _ mem_connectedComponent) h
  exact M.body.inner_not_boundary z ⟨y, e.symm⟩

lemma connected [PreconnectedSpace M.X] (y : M.bd.X) : NoCompactInteriorComponent M :=
  of_meets_boundary (fun _ => ⟨y, isPreconnected_univ.subset_connectedComponent
    (mem_univ _) (mem_univ _)⟩)

end NoCompactInteriorComponent

end

end OAI.Geometry.Skein.EnhancedSewing
