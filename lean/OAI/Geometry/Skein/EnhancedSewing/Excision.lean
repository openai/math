import OAI.Geometry.Manifold.Collars.OpenCollars
import OAI.Geometry.Skein.SewingOperations

/-!
A separating seam determines a pair of sites and an excision law for their tangle categories.
-/

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

open TangleCategory Manifold.Gluing Manifold.Cutting Set Function

set_option genInjectivity false
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w : PhasedSite h}

/-- Seam in arbitrary W. -/
structure Seam (w : PhasedSite h) (Y : Manifold.Collars.OrientedManifold 2) where
  band : Manifold.Collars.OrientedEmbedding Y.cylinder.inside w.piece.inside
  proper (d : Half) :
    IsClosed (band.f '' {a | |a.2.val| ≤ d.val})
  away : Disjoint (range band.f) (range w.piece.body.innerCollar)

namespace Seam

def endsOf (w : PhasedSite h) (Y : Manifold.Collars.OrientedManifold 2) :=
  (Y.toOpenManifold.sum Y.toOpenManifold).sum w.piece.bd

variable (s : Seam w Y)

structure Split where
  body : Manifold.Collars.OrientedBody (endsOf w Y)
  join : Manifold.Collars.OrientedEmbedding (Manifold.Collars.CollaredPiece.inside ⟨_, body⟩) w.piece.inside
  complement : range join.f = (range fun x => s.band.f (x, 0))ᶜ
  enter (x) (t : OpenUnit) :
    join.f (body.manifold.innerCollar (Sum.inl (Sum.inl x), t)) =
      s.band.f (x, ⟨t.val, by rcases t with ⟨t, _, _⟩; constructor <;> dsimp <;> linarith⟩)
  leave (x) (t : OpenUnit) :
    join.f (body.manifold.innerCollar (Sum.inl (Sum.inr x), t)) =
      s.band.f (x, ⟨-t.val, by rcases t with ⟨t, _, _⟩; constructor <;> dsimp <;> linarith⟩)
  outside (x t) :
    join.f (body.manifold.innerCollar (Sum.inr x, t)) = w.piece.body.innerCollar (x, t)

variable {s}

abbrev Split.cutSite (c : Split s) (b : CylinderOps) (p q : SurfacePoints h Y) : PhasedSite h :=
  ⟨⟨_, c.body⟩, b.disjointUnion (b.disjointUnion p q) w.ends⟩

end Seam

def halfDepth : OpenUnit := ⟨1/2, by norm_num⟩

def collarTime (d : Bool) (t : Band) : OpenUnit :=
  ⟨if d then (1+t.val)/4 else (1-t.val)/4, by
    rcases t with ⟨t, l, u⟩; split <;> constructor <;> dsimp <;> linarith⟩

/-- Attach band on a boundary summand. -/
def AttachesCylinder (d : Bool) {M : Manifold.Collars.CollaredPiece 2} (face : Y.X → M.bd.X)
    {r : PhasedPoints h Y.cylinder.bd} {t u : PhasedPoints h M.bd}
    (p : SurfacePoints h Y)
    (f : BinaryOp ⟨Y.cylinder, r⟩ ⟨M, t⟩ ⟨M, u⟩) : Prop :=
  let e : Y.X × OpenUnit → M.inside.X := M.body.innerCollar ∘ Prod.map face id
  f.leftEmbedding.f = e ∘ Prod.map id (collarTime d) ∧
  EqOn f.rightEmbedding.f id (Set.range e)ᶜ ∧
  (∃ g : OpenUnit → OpenUnit, StrictMono g ∧ Set.range g = Set.Ioi halfDepth ∧
    f.rightEmbedding.f ∘ e = e ∘ Prod.map id g) ∧
  (∀ a b x, e (x, halfDepth) ∈ TangleCategory.support (f.underlying.obj a b).w ↔ x ∈ p.points.sites)

namespace Seam
variable (s : Seam w Y)

structure Join (b : CylinderOps) extends Split s where
  close (p : SurfacePoints h Y) : UnaryOp (toSplit.cutSite b p p) w
  map (p : SurfacePoints h Y) : (close p).embedding.f = toSplit.join.f
  meets (p : SurfacePoints h Y) (a) (x) : s.band.f (x, 0) ∈ TangleCategory.support ((close p).underlying.obj a).w ↔ x ∈ p.points.sites
  source (p q : SurfacePoints h Y) : BinaryOp (b.atQ p q) (toSplit.cutSite b q p) (toSplit.cutSite b p p)
  target (p q : SurfacePoints h Y) : BinaryOp (b.atQ p q) (toSplit.cutSite b q p) (toSplit.cutSite b q q)
  source_attaches (p q : SurfacePoints h Y) : AttachesCylinder (M := ⟨_, toSplit.body⟩) true (fun x => Sum.inl (Sum.inl x)) q (source p q)
  target_attaches (p q : SurfacePoints h Y) : AttachesCylinder (M := ⟨_, toSplit.body⟩) false (fun x => Sum.inl (Sum.inr x)) p (target p q)

variable {K : BallOperations} {R : PhasedCategories}

structure Balance (b : CylinderOps) (r : FilmEvaluation K R) extends Seam.Join s b where
  square (p q : SurfacePoints h Y) :
    Morita.QuasiFunctorSquare (R.binaryOp (source p q)) (R.binaryOp (target p q)) (R.one (close p)) (R.one (close q))
  slide (p q : SurfacePoints h Y) (a m) :
    PhasedFilm K ((close p).obj ((source p q).obj a m))
      ((close q).obj ((target p q).obj a m))
  plain (p q : SurfacePoints h Y) (a m) : (slide p q a m).diagram.list = []
  eval (p q : SurfacePoints h Y) (a m) : r.eval (slide p q a m) = (square p q).cell (a, m)

variable {s} {b : CylinderOps} {r : FilmEvaluation K R}

def LengthZero (j : Balance s b r) (p q : SurfacePoints h Y) {x y}
    (z : (R.C w).cohomHom ((j.close p).obj x) ((j.close q).obj y)) : Prop :=
  ∃ a m, ∃ (f : PhasedFilm K x ((j.source p q).obj a m))
    (g : PhasedFilm K ((j.target p q).obj a m) y),
    f.diagram.list = [] ∧
    z = (R.one (j.close q)).mapCohomology (r.eval g) ⋄
      ((j.square p q).cell (a, m) ⋄ (R.one (j.close p)).mapCohomology (r.eval f))

structure ExcisionLaw (j : Balance s b r) : Prop where
  excise (p q : SurfacePoints h Y) : (j.square p q).Exact
  lengthZero (p q : SurfacePoints h Y) (x y)
    (P : PhasedFilm K ((j.close p).obj x) ((j.close q).obj y)) :
    LengthZero j p q (r.eval P)

end Seam

variable {K : BallOperations} {R : PhasedCategories}

structure Joining (b : CylinderOps) (r : FilmEvaluation K R) where
  atSeam {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} (s : Seam w Y) : s.Balance b r

def ExactCuts {b : CylinderOps} {r : FilmEvaluation K R} (j : Joining b r) : Prop :=
  ∀ {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2} (s : Seam w Y),
    Seam.ExcisionLaw (j.atSeam s)

end

end OAI.Geometry.Skein.EnhancedSewing

/-! Cut by removing the center and adding two collars. -/

namespace OAI.Geometry.Skein.EnhancedSewing.Seam

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Collars.InteriorCuts TangleCategory
open Manifold.Gluing

variable {h : PhaseMode} {w : PhasedSite h} {Y : Manifold.Collars.OrientedManifold 2}

def interiorBicollar (s : Seam w Y) : InteriorBicollar Y w.piece where
  band := s.band
  proper := s.proper
  away := s.away

def canonical (s : Seam w Y) : Split s where
  body := s.interiorBicollar.cut.cell
  join := s.interiorBicollar.join
  complement := s.interiorBicollar.range_join
  enter := by
    intro x t
    rw [OpenCollar.innerCollar_cell]; rfl
  leave := by
    intro x t
    rw [OpenCollar.innerCollar_cell]; rfl
  outside := by
    intro x t
    rw [OpenCollar.innerCollar_cell]; exact s.interiorBicollar.join_outer _

end

end OAI.Geometry.Skein.EnhancedSewing.Seam

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

open TangleCategory Manifold.Gluing Manifold.Cutting Set Function

variable {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
  {L M N : Manifold.Collars.OrientedBody b} {h : PhaseMode}

abbrev endAt (L : Manifold.Collars.OrientedBody b) (p : PhasedPoints h b) : PhasedSite h :=
  ⟨⟨b, L⟩, p⟩

structure Gluing where
  pair {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b} {Y : Manifold.Collars.OrientedManifold 3} (s : Manifold.Collars.OrientedCut Y L M)
    {h : PhaseMode} (p : PhasedPoints h b) :
    BinaryOp (endAt L p) (endAt M p) (closedSite h Y)
  embeddings_eq {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b} {Y : Manifold.Collars.OrientedManifold 3} (s : Manifold.Collars.OrientedCut Y L M)
    {h : PhaseMode} (p : PhasedPoints h b) :
    let z := pair s p
    z.leftEmbedding.f = s.left.f ∧ z.rightEmbedding.f = s.right.f
  glue_empty {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b} {Y : Manifold.Collars.OrientedManifold 3} (s : Manifold.Collars.OrientedCut Y L M) (h : PhaseMode) :
    (pair s (h := h) 0).obj EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle = EnhancedSewing.emptyTangle

namespace Gluing

abbrev gluingFunctor (c : Gluing) (R : PhasedCategories) (s : Manifold.Collars.OrientedCut Y L M)
    (p : PhasedPoints h b) :=
  R.binaryOp (c.pair s p)

/-- Matrices at *any* cut of boundary. Read by both chamber actions. -/
def restrictModule (c : Gluing) {R : PhasedCategories} (s : Manifold.Collars.OrientedCut Y L M)
    (p : PhasedPoints h b) (H : Morita.LeftModule (R.closedCategory h Y)) :=
  (c.gluingFunctor R s p).pullbackBimodule H

variable (c : Gluing) {R : PhasedCategories} (s : Manifold.Collars.OrientedCut Y L M)
    {p : PhasedPoints h b} (H : Morita.LeftModule (R.closedCategory h Y))
      {x : PhasedTangle (endAt L p)}
    {y : PhasedTangle (endAt M p)}

abbrev join (p : PhasedPoints h b) := (c.pair s p).obj

abbrev out : Morita.CohomologyMap (H.c (c.join s p x y) ()) ((c.restrictModule s p H).c x y) :=
  (c.gluingFunctor R s p).intoPullback H

abbrev glueMap : Morita.CohomologyMap ((c.restrictModule s p H).c x y) (H.c (c.join s p x y) ()) :=
  (c.gluingFunctor R s p).evalPullback H

end Gluing

def boundaryShift (M : Manifold.Collars.OrientedBody b) (p : PhasedPoints h b) : ℤ :=
  positiveCount (Y := (Manifold.Collars.CollaredPiece.orientedBoundary ⟨_, M⟩).neg) p

set_option genInjectivity false
attribute [local irreducible] PhasedCategories.unrev Gluing.restrictModule

structure DoubleModule (R : PhasedCategories) (c : Gluing)
    (s : Manifold.Collars.OrientedCut Y M.neg M) (h : PhaseMode) where
  prism : Morita.LeftModule (R.closedCategory h Y)
  eqv (p : PhasedPoints h b) :
    Morita.DerivedEquivalence ((R.unrev (endAt M p)).bimodule.shiftQ (-boundaryShift M p))
      (c.restrictModule s p prism)

namespace DoubleModule
variable {R : PhasedCategories} {c : Gluing} {s : Manifold.Collars.OrientedCut Y M.neg M}
    (d : DoubleModule R c s h)
    {p : PhasedPoints h b} (x : PhasedTangle (endAt M.neg p)) (y : PhasedTangle (endAt M p))

def doubleMap (z : (R.C (endAt M p)).cohomHom (PhasedTangle.unminus x) y) :
    d.prism.cohomology (c.join s p x y) () :=
  let F := R.unrev (endAt M p)
  let w := F.column x y z
  c.glueMap s d.prism ((d.eqv p).cohomMap (F.bimodule.shiftQClass _ w))

end DoubleModule

variable {YL YR : Manifold.Collars.OrientedManifold 3}

/-- Seam M of paste, L and N the exterior faces. -/
structure CutTriple (YL YR Y : Manifold.Collars.OrientedManifold 3)
    (L M N : Manifold.Collars.OrientedBody b) where
  left : Manifold.Collars.OrientedCut YL L M
  right : Manifold.Collars.OrientedCut YR M.neg N
  outside : Manifold.Collars.OrientedCut Y L N

structure GluingAdjoints (R : PhasedCategories) where
  gluing : Gluing
  reversalAdjoint {h : PhaseMode} (s : PhasedSite h) : Morita.RightAdjoint (R.rev s)
  rightAdjoint {h : PhaseMode} (s : PhasedSite h) : Morita.RightAdjoint (R.unrev s)

structure SewnModule {R : PhasedCategories} (buckle : GluingAdjoints R)
    (s : CutTriple YL YR Y L M N) (left : Morita.LeftModule (R.closedCategory h YL))
    (right : Morita.LeftModule (R.closedCategory h YR)) where
  paste : Morita.LeftModule (R.closedCategory h Y)
  bridge (p : PhasedPoints h b) :
    Morita.ShiftedPairing (boundaryShift M p) (buckle.gluing.restrictModule s.left p left)
      (buckle.rightAdjoint (endAt M p))
      (buckle.gluing.restrictModule s.right p right)
      (buckle.gluing.restrictModule s.outside p paste)

namespace SewnModule

variable {R : PhasedCategories} {buckle : GluingAdjoints R}
    {s : CutTriple YL YR Y L M N} {left : Morita.LeftModule (R.closedCategory h YL)}
    {right : Morita.LeftModule (R.closedCategory h YR)} (J : SewnModule buckle s left right)
    {p : PhasedPoints h b}

def pairing (l : PhasedTangle (endAt L p)) (n : PhasedTangle (endAt N p))
    (m : PhasedTangle (endAt M p))
    (x : left.cohomology (buckle.gluing.join s.left p l m) ())
    (y : right.cohomology (buckle.gluing.join s.right p m.minus n) ()) :
    J.paste.cohomology (buckle.gluing.join s.outside p l n) () :=
  buckle.gluing.glueMap s.outside J.paste <|
    (J.bridge p).pair (n := m.minus) (buckle.gluing.out s.left left x)
                        (buckle.gluing.out s.right right y)

end SewnModule

structure Sewing (R : PhasedCategories) extends GluingAdjoints R where
  doubleModule {b : OpenManifold 2} {M : Manifold.Collars.OrientedBody b} {Y : Manifold.Collars.OrientedManifold 3} (s : Manifold.Collars.OrientedCut Y M.neg M) (h : PhaseMode) :
    DoubleModule R gluing s h
  sewModules {b : OpenManifold 2} {L M N : Manifold.Collars.OrientedBody b} {YL YR Y : Manifold.Collars.OrientedManifold 3} {h : PhaseMode}
    (s : CutTriple YL YR Y L M N) (left : Morita.LeftModule (R.closedCategory h YL)) (right : Morita.LeftModule (R.closedCategory h YR)) :
    SewnModule toGluingAdjoints s left right

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

open TangleCategory Skein Manifold.Gluing Manifold.Cutting Set Function

variable {W : Manifold.Collars.CompactPiece 3} {M : Manifold.Collars.CompactPiece 2} {h : PhaseMode}
  {K : BallOperations}
variable {r : PhasedCategories}
set_option genInjectivity false

abbrev boundarySite (h : PhaseMode) (W : Manifold.Collars.CompactPiece 3) :=
  closedSite h W.toCollaredPiece.orientedBoundary

abbrev fillingDomain (W : Manifold.Collars.CompactPiece 3) := fillingAmbient W.toCollaredPiece.inside

structure PhasedFilling (K : BallOperations) (W : Manifold.Collars.CompactPiece 3)
    (x : PhasedTangle (boundarySite h W)) extends
    PhasedDiagram h K (fillingDomain W) where
  collar : Collared W.toCollaredPiece diagram.w x.tangle.w
  tight : RelCompact W.toCollaredPiece diagram.exteriorSurface
  ends : CollarPhase (M := W.toCollaredPiece) phase x.phase

def PhasedDiagram.empty (h : PhaseMode) (K : BallOperations) (A : OrientedAmbient) :
    PhasedDiagram h K A where
  diagram := .empty _
  phase := 1
  compatiblePhase := .empty _ rfl _

variable {x y : PhasedTangle (boundarySite h W)}

def blankAt (K : BallOperations) (x : PhasedTangle (boundarySite h W))
    (e : x = EnhancedSewing.emptyTangle) :
    PhasedFilling K W x where
  toPhasedDiagram := PhasedDiagram.empty h K _
  collar := by subst_vars; exact ⟨⟨1/2,by norm_num⟩,by intros; rfl⟩
  tight := by simp [RelCompact, Filling.exteriorSurface, TangleCategory.support, PhasedDiagram.empty, Filling.empty, Filling.plain]
  ends := by subst_vars; exact ⟨⟨1/2,by norm_num⟩,by intros; rfl⟩

variable {A B : OrientedAmbient}

def PhasedDiagram.IsPart (p : PhasedDiagram h K A) (f : A.X → B.X)
    (q : PhasedDiagram h K B) (l : List (LabelledBall K B)) : Prop :=
  p.diagram.Sends f l ∧
  p.diagram.w = pullFrame A.toOpenManifold (B := B.toOpenManifold) f q.diagram.w ∧
  p.phase = q.phase ∘ f

@[simp] theorem empty_in (f : A.X → B.X) :
    (PhasedDiagram.empty h K A).IsPart f (PhasedDiagram.empty h K B) [] :=
  ⟨.nil, rfl, rfl⟩

def reversedCollar (W : Manifold.Collars.CompactPiece 3) (d : OpenUnit) :
    W.bd.X × OpenUnit → W.toCollaredPiece.inside.X :=
  fun z => W.body.innerCollar (z.1, ⟨d.val*(1-z.2.val),
    mul_pos d.2.1 (sub_pos.mpr z.2.2.2),
    lt_trans (by nlinarith [d.2.1,z.2.2.1] :
      d.val*(1-z.2.val) < d.val) d.2.2⟩)

/-- Replace a layer that is strictly product on a neighborhood in depth. -/
def Applied (p : PhasedFilm K x y) (q : PhasedFilling K W x) (z : PhasedFilling K W y) : Prop :=
  ∃ d e : OpenUnit, d < e ∧
    (∀ t : W.bd.X × OpenUnit, t.2 < e →
      (∀ i ∈ q.diagram.list, W.body.innerCollar t ∉ i.body) ∧
      pullFrame (W.bd.prod openUnitInterval) W.body.innerCollar q.diagram.w t =
        pullFrame (W.bd.prod openUnitInterval) Prod.fst x.tangle.w t ∧
      q.phase (W.body.innerCollar t) = x.phase t.1) ∧

    EqOn z.diagram.w q.diagram.w (range (reversedCollar W d))ᶜ ∧
    EqOn z.phase q.phase (range (reversedCollar W d))ᶜ ∧
    ∃ l, z.diagram.list = l ++ q.diagram.list ∧
      p.toPhasedDiagram.IsPart (B := fillingDomain W) (reversedCollar W d) z.toPhasedDiagram l

structure FillingEvaluation (R : FilmEvaluation K r) (W : Manifold.Collars.CompactPiece 3)
    (H : Morita.LeftModule (r.C (boundarySite h W))) where
  eval {x : PhasedTangle (boundarySite h W)} (p : PhasedFilling K W x) : H.cohomology x ()
  degree {x : PhasedTangle (boundarySite h W)} (p : PhasedFilling K W x) : Morita.Homogeneous p.diagram.degree (eval p)
  respectsRelations (x : PhasedTangle (boundarySite h W)) : RespectsRelations PhasedFilling.toPhasedDiagram (eval (x := x))
  eval_action {x y : PhasedTangle (boundarySite h W)}
    (p : PhasedFilm K x y) (q : PhasedFilling K W x) (z : PhasedFilling K W y) :
    Applied p q z → eval z = R.eval p ▷ eval q

namespace FillingEvaluation

variable {R : FilmEvaluation K r} {H : Morita.LeftModule (r.C (boundarySite h W))}
  (a : FillingEvaluation R W H)

def emptyValue (x : PhasedTangle (boundarySite h W)) (e : x = EnhancedSewing.emptyTangle) :
    H.cohomology x () :=
  a.eval (blankAt K x e)

abbrev vacuum := a.emptyValue EnhancedSewing.emptyTangle rfl

theorem vacant_is (x : PhasedTangle (boundarySite h W)) (e : x = EnhancedSewing.emptyTangle) :
    a.emptyValue x e = e.symm ▸ a.vacuum := by subst_vars; rfl

open OAI.Topology.AlexanderSpanier

theorem vacuum_gr : Morita.Homogeneous 0 a.vacuum := by
  let b := blankAt (W := W) (h := h) K EnhancedSewing.emptyTangle rfl
  have s : b.diagram.exteriorSurface = ∅ := by
    simp [b, blankAt, PhasedDiagram.empty, Filling.empty, Filling.exteriorSurface, Filling.plain,
        TangleCategory.support]
  have e : b.diagram.degree = 0 := by
    unfold TangleCategory.Filling.degree
    rw [s, hasEuler_empty.2, neg_zero, show b.diagram.list = [] from rfl, List.map_nil,
        List.sum_nil, zero_add]
    rfl
  exact e ▸ a.degree b

abbrev pointedModule : Morita.PointedLeftModule (r.C (boundarySite h W)) emptyTangle :=
  ⟨_, _, a.vacuum_gr⟩

end FillingEvaluation

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

open TangleCategory Skein Manifold.Gluing Manifold.Cutting Set Function

variable {W : Manifold.Collars.CompactPiece 3} {M : Manifold.Collars.CompactPiece 2} {h : PhaseMode}
  {K : BallOperations}
variable {r : PhasedCategories}
set_option genInjectivity false

abbrev Equator (W : Manifold.Collars.CompactPiece 3) (M : Manifold.Collars.CompactPiece 2) :=
  Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary M.toCollaredPiece.cell.neg
    M.toCollaredPiece.cell

variable (W M) in
abbrev prismParametrizationInterior :=
  (interval M.toCollaredPiece.inside).atlas.Diffeo W.toCollaredPiece.inside.atlas

abbrev ClosedTime := Set.Icc (0 : ℝ) 1

def closedTime (u : OpenUnit) : ClosedTime := ⟨u.val, u.prop.1.le, u.prop.2.le⟩

open scoped _root_.Topology

structure PrismParametrization (s : Equator W M) where
  interiorDiffeo : prismParametrizationInterior W M
  parametrize : C(M.X × ClosedTime, W.X)
  via z t :
    parametrize (M.toCollaredPiece.interiorInclusion z, closedTime t) =
      W.toCollaredPiece.interiorInclusion (interiorDiffeo (z, t))
  side y t :
    parametrize (M.toCollaredPiece.collar y 0, t) = W.toCollaredPiece.collar (s.tube (y, 0)) 0
  product : ∃ d : Half, 0 < d ∧ ∀ u t, u < d →
    ∃ w v, ∀ y, parametrize (M.toCollaredPiece.collar y u, t) =
      W.toCollaredPiece.collar (s.tube (y, w)) v
  bottom (z : M.toCollaredPiece.inside.X) :
    ∀ᶠ p : M.toCollaredPiece.inside.X × Half in 𝓝 (z, 0),
      parametrize (M.toCollaredPiece.interiorInclusion p.1, ⟨p.2.val, p.2.2.1, p.2.2.2.le⟩) =
      W.toCollaredPiece.collar (s.left.f p.1) p.2

  top (z : M.toCollaredPiece.inside.X) :
    ∀ᶠ p : M.toCollaredPiece.inside.X × Half in 𝓝 (z, 0),
      parametrize (M.toCollaredPiece.interiorInclusion p.1, ⟨1-p.2.val, sub_nonneg.mpr p.2.2.2.le,
        sub_le_self _ p.2.2.1⟩) =
      W.toCollaredPiece.collar (s.right.f p.1) p.2

structure PrismEvaluation (R : FilmEvaluation K r) {c : Gluing} {s : Equator W M}
    (v : PrismParametrization s) (d : DoubleModule r c s h) extends FillingEvaluation R W
      d.prism where
  reads {p : PhasedPoints h M.bd} (x : PhasedTangle (endAt M.toCollaredPiece.cell.neg p)) (y : PhasedTangle (endAt M.toCollaredPiece.cell p))
      (z : PhasedFilling K W (c.join s p x y)) (b : PhasedFilm K (s := endAt M.toCollaredPiece.cell p) (PhasedTangle.unminus x) y) :
    b.toPhasedDiagram.IsPart (B := fillingDomain W) v.interiorDiffeo z.toPhasedDiagram z.diagram.list →
    eval z = d.doubleMap x y (R.eval b)

def PrismLaw (R : FilmEvaluation K r) (u : Sewing r) :=
  {W : Manifold.Collars.CompactPiece 3} → {M : Manifold.Collars.CompactPiece 2} →
    {s : Equator W M} →
  (v : PrismParametrization s) → (h : PhaseMode) → PrismEvaluation R v (u.doubleModule s h)

def openClosedSite (K : BallOperations) {N : Manifold.Collars.CollaredPiece 2} :
    PhasedFilm K (s := nil h N) EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle where
  toPhasedDiagram := PhasedDiagram.empty h K _
  strip := by
    refine ⟨⟨⟨1/2, by norm_num⟩, by intros; rfl, by intros; rfl, ?_⟩, ?_, ?_⟩
    · dsimp; intros
      have hz : (nil h N).site.p.w = (fun _ => 0) := by
        change (FramedPoints.empty _).w = _
        ext x; simp [FramedPoints.empty, FramedPoints.w]
      rw [hz]
      rfl
    all_goals simp [PhasedDiagram.empty, Filling.exteriorSurface, TangleCategory.support, Filling.empty, Filling.plain]
    exact (isCompact_empty.image_of_continuousOn (continuousOn_empty _)).closure
  small :=
    by
      change IsCompact (closure (N.interiorInclusion '' (Prod.fst '' mulSupport
        (1 : (N.inside.X × OpenUnit) → Circle))))
      simp
  collar := ⟨⟨1/2, by norm_num⟩, by intros; rfl, by intros; rfl, by intros; rfl⟩

theorem PrismEvaluation.identity {R : FilmEvaluation K r} {c : Gluing} {s : Equator W M}
    {v : PrismParametrization s} {d : DoubleModule r c s h} (a : PrismEvaluation R v d) :
    a.emptyValue _ (c.glue_empty s h) = d.doubleMap (p := 0) EnhancedSewing.emptyTangle
      EnhancedSewing.emptyTangle ((r.emptyBoundaryCategory h M.toCollaredPiece).one
        EnhancedSewing.emptyTangle) := by
  have hid := R.eval_id (s := nil h M.toCollaredPiece) (openClosedSite K)
    ⟨⟨rfl, rfl⟩, rfl⟩
  have e :=
    a.reads (p := 0) EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle
      (blankAt K _ (c.glue_empty s h))
    (openClosedSite (h := h) (N := M.toCollaredPiece) K) (empty_in ..)
  exact e.trans (congrArg (d.doubleMap (p := 0) EnhancedSewing.emptyTangle
        EnhancedSewing.emptyTangle) hid)

end

end OAI.Geometry.Skein.EnhancedSewing

namespace OAI.Geometry.Skein.EnhancedSewing

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped Morita

open TangleCategory Skein Manifold.Gluing Manifold.Cutting Set Function

variable {W : Manifold.Collars.CompactPiece 3} {M : Manifold.Collars.CompactPiece 2} {h : PhaseMode}
  {K : BallOperations}
variable {r : PhasedCategories}
set_option genInjectivity false

structure BoundaryCuts (s : Manifold.Collars.CornerCut W) extends
    CutTriple s.L.toCollaredPiece.orientedBoundary s.R.toCollaredPiece.orientedBoundary
      W.toCollaredPiece.orientedBoundary
      s.leftExteriorPiece.toCollaredPiece.cell s.seam.toCollaredPiece.cell
        s.rightExteriorPiece.toCollaredPiece.cell where
  read_left : left.i = s.leftExteriorMap ∧ left.j = s.leftSeamMap
  read_right : right.i = s.rightSeamMap ∧ right.j = s.rightExteriorMap
  read_out : outside.i = s.edgeL ∧ outside.j = s.edgeR
  leftEmbedding : Manifold.Collars.OrientedEmbedding s.L.toCollaredPiece.inside W.toCollaredPiece.inside
  rightEmbedding : Manifold.Collars.OrientedEmbedding s.R.toCollaredPiece.inside W.toCollaredPiece.inside
  via_left : W.toCollaredPiece.interiorInclusion ∘ leftEmbedding.f =
    s.cut.gluedEquiv.homeomorph ∘ s.cut.gluing.i ∘ s.cut.left.roundedEquiv.homeomorph.symm ∘ s.L.toCollaredPiece.interiorInclusion
  via_right : W.toCollaredPiece.interiorInclusion ∘ rightEmbedding.f =
    s.cut.gluedEquiv.homeomorph ∘ s.cut.gluing.j ∘ s.cut.right.roundedEquiv.homeomorph.symm ∘ s.R.toCollaredPiece.interiorInclusion

variable {s : Manifold.Collars.CornerCut W}

def GluedAlongCut {x : PhasedTangle (boundarySite h s.L)} {y : PhasedTangle (boundarySite h s.R)}
    {z : PhasedTangle (boundarySite h W)}
    (rd : BoundaryCuts s)
    (X : PhasedFilling K s.L x) (Y : PhasedFilling K s.R y) (Z : PhasedFilling K W z) : Prop :=
  (∃ a b, Z.diagram.list = a ++ b ∧
    X.IsPart (B := fillingDomain W) rd.leftEmbedding.f Z.toPhasedDiagram a ∧
    Y.IsPart (B := fillingDomain W) rd.rightEmbedding.f Z.toPhasedDiagram b) ∧
  -- No extra sheets in the seam.
  TangleCategory.support Z.diagram.w ⊆ closure (TangleCategory.support Z.diagram.w ∩
    (range rd.leftEmbedding.f ∪ range rd.rightEmbedding.f : Set W.toCollaredPiece.inside.X))

variable {R : FilmEvaluation K r}
variable {H : Morita.LeftModule (r.C (boundarySite h s.L))}
  {J : Morita.LeftModule (r.C (boundarySite h s.R))}

structure CutEvaluation {buckle : GluingAdjoints r}
    (rd : BoundaryCuts s) (a : FillingEvaluation R s.L H) (b : FillingEvaluation R s.R J)
    (j : SewnModule buckle rd.toCutTriple H J) extends FillingEvaluation R W j.paste where
  reads {p : PhasedPoints h s.seam.bd} (l n m) (X : PhasedFilling K s.L (buckle.gluing.join rd.left p l m))
    (Y : PhasedFilling K s.R (buckle.gluing.join rd.right p m.minus n))
    (Z : PhasedFilling K W (buckle.gluing.join rd.outside p l n)) :
    GluedAlongCut rd X Y Z → eval Z = j.pairing l n m (a.eval X) (b.eval Y)

structure SewingLaw (R : FilmEvaluation K r) (u : Sewing r) where
  boundaryCuts {W : Manifold.Collars.CompactPiece 3} (s : Manifold.Collars.CornerCut W) : BoundaryCuts s
  paste {W : Manifold.Collars.CompactPiece 3} {s : Manifold.Collars.CornerCut W} {h : PhaseMode}
    {H : Morita.LeftModule (r.C (boundarySite h s.L))} {J : Morita.LeftModule (r.C (boundarySite h s.R))}
    (a : FillingEvaluation R s.L H) (b : FillingEvaluation R s.R J) :
    CutEvaluation (boundaryCuts s) a b (u.sewModules _ _ _)

theorem CutEvaluation.empty {buckle : GluingAdjoints r}
    {rd : BoundaryCuts s} {a : FillingEvaluation R s.L H} {b : FillingEvaluation R s.R J}
    {j : SewnModule buckle rd.toCutTriple H J} (z : CutEvaluation rd a b j) :
    z.emptyValue _ (buckle.gluing.glue_empty rd.outside h) =
    j.pairing (p := 0) EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle
      EnhancedSewing.emptyTangle (a.emptyValue _ (buckle.gluing.glue_empty rd.left h))
      (b.emptyValue _ (buckle.gluing.glue_empty rd.right h)) := by
  exact z.reads (p := 0) EnhancedSewing.emptyTangle EnhancedSewing.emptyTangle
    EnhancedSewing.emptyTangle
    (blankAt K _ (buckle.gluing.glue_empty rd.left h))
    (blankAt K _ (buckle.gluing.glue_empty rd.right h))
    (blankAt K _ (buckle.gluing.glue_empty rd.outside h))
    ⟨⟨[],[], rfl, empty_in _, empty_in _⟩, fun _ h => (h rfl).elim⟩

end

end OAI.Geometry.Skein.EnhancedSewing
