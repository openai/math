import OAI.Geometry.ExoticSphere.Sweep.LinkMotion
import OAI.Geometry.Skein.WeightedTangle.DiskComparison

/-!
Extend motion invariance from families with a common gap to the full sweep by working locally in the
motion parameter.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open Skein.SpatialAlgebra FramedLink Skein.EnhancedSewing Skein.SweepTrace

/-- Canonical move of bare positions into the actual show. -/
abbrev bareWire {s : Skein.TangleCategory.Site} (a : s.obj) :=
  unphasedDecoratedTangle (unphased s) a

variable {Z : GlobalDiagram .bare} {w : IsLocal Z}
  {A : OrdinaryTheory} {R : DenseEmbedding (bareTheory w) A} {T : TwistedTheory A}

/-- Sweeps identifies `Skein.SweepTrace.Sweep` by its formula at a gap. -/
structure AgreesLocally (f : Skein.SweepTrace.Sweep w.places) (H : LaurentExpansion R T)
    (W : CollisionTransport T) :
    Prop where
  integralDuals : IntegralDuals T
  series_eq {s : Skein.TangleCategory.Site} (a : s.obj) {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] (c : AnnularChart U s.m)
    (gap : c.Gap a.w) {z v} (kite : ColoredLink z 1 v)
    (d : BasedLoopClass U.X) (u : RepresentsLink U.cylinder.inside v [centerLoop d]) :
    termSeries H W c (bareWire a) z = f.trace c.strip a d.2

namespace AgreesLocally
variable {s : Skein.TangleCategory.Site} {a : s.obj} {c : AnnularChart U s.m}
  {f : Skein.SweepTrace.Sweep w.places} {H : LaurentExpansion R T} {W : CollisionTransport T}
  (S : AgreesLocally f H W)
  {z : ClosedTerm T.labels True (vacuumStrip U)} {v : Frame (Inner U.cylinder)}
    (kite : ColoredLink z 1 v)
  {d : BasedLoopClass U.X} (tells : RepresentsLink U.cylinder.inside v [centerLoop d])
include S kite tells

lemma coeff_eq (gap : c.Gap a.w) (n) :
    H.expand (x := bareWire a) (y := bareWire a) (termTrace W c (bareWire a) z).val n =
      (f.trace c.strip a d.2 n).val :=
  congrArg (fun x => (x n).val) (S.series_eq a c gap kite d tells)

lemma scale
    (h : (bareRegion T c (bareWire a)).CanEnlarge t.hull)
    {D : DualPair T.laurent t z} {r} (e : D.ScaledSnake W.toTransport r) :
    ∃ u : T.laurentHom (bareWire a) (bareWire a),
      D.traceStroke W.toTransport (bareRegion T c (bareWire a)) h.admissibleInterval
        (kite.admissibleSweepTerm (bareWire a) c one_ne_zero) =
        T.arrow _ _ u ∧
      ∀ n, H.expand u n = r • (f.trace c.strip a d.2 n).val := by
  refine ⟨_, S.integralDuals.termTrace_scale W (kite.admissibleSweepTerm (bareWire a) c one_ne_zero)
      h e, fun n => ?_⟩
  rw [map_smul]
  have gap : c.Gap a.w := ((black_canEnlarge_iff ..).mp h).gap
  exact congrArg (fun x => r • x) (S.coeff_eq kite tells gap n)

lemma regular
    (h : (bareRegion T c (bareWire a)).CanEnlarge t.hull)
    (hz : (bareRegion T c (bareWire a)).Allows True z)
    {D : DualPair T.integral t z} {r} (e : D.ScaledSnake (T.transport false) r) :
    T.reduction.mapArrow
      (D.traceStroke (T.transport false) (bareRegion T c (bareWire a)) h.admissibleInterval hz) =
      r • R.mapArrow (x := bareWire a) (y := bareWire a) (f.trace c.strip a d.2 0).val := by
  have gap : c.Gap a.w := ((black_canEnlarge_iff ..).mp h).gap
  rw [S.integralDuals.termSeries_regular H W hz h e, S.series_eq a c gap kite d tells]

end AgreesLocally

abbrev pageSite (r : BoundaryPoints M) : Site := ⟨M, r⟩

def MotionInvariant (f : Skein.SweepTrace.Sweep w.places) :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {feet : P → BoundaryPoints M}
    {a : ∀ p, (pageSite (feet p)).obj} (pp : DecoratedTanglePlot
        (fun p => bareWire (s := pageSite (feet p)) (a p)))
    {U : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U M) (d : BasedLoopClass U.X)
    (p q : P) (n),
    (bareTheory w).move pp pp p q (f.trace c.strip (a p) d.2 n).val =
      (f.trace c.strip (a q) d.2 n).val

variable {f : Skein.SweepTrace.Sweep w.places}

lemma MotionInvariant.fixed (h : MotionInvariant f) {s : Skein.TangleCategory.Site}
    {a : P → s.obj} (pp : DecoratedTanglePlot (fun p => bareWire (a p)))
    {B : OpenManifold 2} (c : CircleFamily s B) {x : B.X} (d : Skein.SweepTrace.PathClass x x)
      (p q : P) (n) :
    (bareTheory w).move pp pp p q (f.trace c (a p) d n).val =
      (f.trace c (a q) d n).val :=
  h (feet := fun _ => s.p) pp (OrientationTransfer.annularChart c) ⟨x, d⟩ p q n

end Sweep

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open Skein.SpatialAlgebra FramedLink Skein.EnhancedSewing Skein.SweepTrace

/-! Motion at a gap suffices for motion everywhere. -/

open Path.Homotopic.Quotient in
omit [Nonempty U.X] in
lemma bareSweep_left {L : TangleCategories} (f : Skein.SweepTrace.Sweep L)
    {V : Manifold.Collars.OrientedManifold 2} (c : AnnularChart U M)
      (p : Manifold.Collars.OrientedEmbedding V U)
    {e d} (eq : Conjugate (onBasedLoop p e) d) {r : BoundaryPoints M}
    (a : (pageSite r).obj) :
    f.trace (c.pre p).strip a e.2 = f.trace c.strip a d.2 := by
  refine (f.restrict _ c.strip (onMap p) (fun _ _ => rfl) ..).trans ?_
  change f.trace c.strip a (onBasedLoop p e).2 = _
  obtain ⟨g, h⟩ := eq
  rw [← f.based c.strip a d.2 g, ← h, trans_assoc, trans_symm, trans_refl]

variable {Z : GlobalDiagram .bare} {w : IsLocal Z}
  {A : OrdinaryTheory} {R : DenseEmbedding (bareTheory w) A} {T : TwistedTheory A}
  {f : Skein.SweepTrace.Sweep w.places} {H : LaurentExpansion R T} {W : CollisionTransport T}

lemma AgreesLocally.local_motion (S : AgreesLocally f H W) (k : LinkClassification)
    {feet : P → BoundaryPoints M}
    {a : ∀ p, (pageSite (feet p)).obj} (pp : DecoratedTanglePlot
        (fun p => bareWire (s := pageSite (feet p)) (a p)))
    (c : AnnularChart U M) (d : BasedLoopClass U.X)
    (si : i.Short) (b : ∀ p, c.Blank (a p).w i)
    (p q : P) (n) :
    (bareTheory w).move pp pp p q (f.trace c.strip (a p) d.2 n).val =
      (f.trace c.strip (a q) d.2 n).val := by
  obtain ⟨z, _, kite, tells⟩ := exists_coloredLink_centerLoop k T.labels d
  have h p := S.series_eq (a p) c ⟨_, si, b p⟩ kite d tells
  rw [← h, ← h]
  exact S.integralDuals.termSeries_move pp H W (.const c) si b
    (fun r => kite.admissibleSweepTerm (bareWire (a r)) c one_ne_zero) p q n

lemma AgreesLocally.motionInvariant (S : AgreesLocally f H W) (k : LinkClassification)
    (wk : GapExistence) :
    MotionInvariant f := by
  intro M P feet a pp U c d x y n
  refine transport pp pp R (fun p => (f.trace c.strip (a p) d.2 n).val) ?_ x y
  intro p
  obtain ⟨V, r, i, dry, e, eq⟩ := wk.basedLoop c d (regularFrameAt_tangle (a p))
  have ct : Continuous c.f := continuous_iff_continuousAt.mpr fun z =>
    (LocalDiffeoAt.smoothAt (c.pos.regular z)).continuous
  have nw := dry.near (c := fun _ => c)
    (w := fun q => (a q).w)
    (ct.comp continuous_snd)
    (sets_clear pp)
  refine ⟨_, nw, fun j m l r' => ?_⟩
  have g (t) : c.RelativelyCompactGap (a (j t)).w r i := m t
  rw [← bareSweep_left f c r eq, ← bareSweep_left f c r eq]
  have : Nonempty V.X := ⟨e.1⟩
  exact S.local_motion k (feet := fun t => feet (j t)) (a := fun t => a (j t))
    (pp.reindex (Topology.Prism.piecewiseLinear j)) _ e dry.short (fun t => (g t).blank) _ _ _

end Sweep

end

end OAI.Geometry.ExoticSphere
