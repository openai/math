import OAI.Geometry.ExoticSphere.Sweep.ExtensionAcrossGaps
import OAI.Geometry.ExoticSphere.Sweep.FamiliesOfRegions
import OAI.Geometry.ExoticSphere.Sweep.Recoloring
import OAI.Geometry.Skein.WeightedTangle.CentralPotential

/-!
Use integral duals to bound the Laurent series of a trace and prove invariance under motion at a
fixed gap.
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
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

lemma black_has (X : Labels) {s : Skein.WeightedTangle.Boundary M} (c : AnnularChart U M)
    (a : DecoratedTangle s) :
    (∃ i, (blackSweepRegion X c a).admissibleInterval i) ↔ c.Gap (frame a) :=
  exists_congr fun _ => black_admissibleInterval ..

lemma black_canEnlarge_iff (X : Labels) {s : Skein.WeightedTangle.Boundary M} (c : AnnularChart U M)
    (a : DecoratedTangle s) :
    (blackSweepRegion X c a).CanEnlarge i ↔ c.CanEnlarge (frame a) i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, b, h, t⟩
    exact ⟨j, b, ((black_admissibleInterval ..).mp h).2, t⟩
  · rintro ⟨_, b, h, t⟩
    exact black_canEnlarge _ _ _ b h t

variable {s : Skein.WeightedTangle.Boundary M} {A : OrdinaryTheory} {T : TwistedTheory A}
  {c : AnnularChart U M} {a : DecoratedTangle s}
  {G : BareTheory} {R : DenseEmbedding G A}
  (H : LaurentExpansion R T) (W : CollisionTransport T)

abbrev bareRegion (T : TwistedTheory A) (c : AnnularChart U M) (a : DecoratedTangle s) :=
  blackSweepRegion T.labels c a

def IntegralDuals (T : TwistedTheory A) :=
  ∀ (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X], HasDuals (T.transport false) U

namespace DualPair
variable {z : ClosedTerm T.labels True (vacuumStrip U)}

def localize (D : DualPair T.integral t z) : DualPair T.laurent t z :=
  ChangeMotion.dualPair T.localizationMap D

lemma bareSweep_scale {D : DualPair T.integral t z} {r} (e : D.ScaledSnake (T.transport false) r) :
    D.localize.ScaledSnake W.toTransport r := by
  rw [← restrictRegular_scale, W.regular_eq]
  exact ChangeMotion.scale T.localizationMap e

lemma localize_snakeIdentity {D : DualPair T.integral t z}
    (e : D.SnakeIdentity (T.transport false)) :
    D.localize.SnakeIdentity W.toTransport := by
  rw [← restrictRegular_snakeIdentity, W.regular_eq]
  exact ChangeMotion.snakeIdentity T.localizationMap e

end DualPair

namespace IntegralDuals
variable {W} (o : IntegralDuals T)
include o

lemma traceExists_i (e : c.Gap (frame a)) :
    TraceExists (T.transport false) (bareRegion T c a) :=
  ⟨o U, (black_has ..).mpr e⟩

variable (W)

lemma hasDuals (U : Manifold.Collars.OrientedManifold 2) [Nonempty U.X] :
    HasDuals W.toTransport U :=
  fun t z => let ⟨_, n⟩ := o U t z; ⟨_, DualPair.localize_snakeIdentity W n⟩

lemma traceExists (e : c.Gap (frame a)) :
    TraceExists W.toTransport (bareRegion T c a) :=
  ⟨o.hasDuals W U, (black_has ..).mpr e⟩

end IntegralDuals

/-- Endomorphisms of a black term in L. -/
abbrev Endomorphism (T : TwistedTheory A) (a : DecoratedTangle s) :=
  Morita.CohomologyEnd (T.laurent.category (blackSite a)).underlying
    (T.laurent.eval (blackTerm T.labels a))

/-- `LaurentExpansion` on the end ring. -/
def toSeries (a : DecoratedTangle s) :
    Endomorphism T a →ₐ[ℂ] Algebra.LaurentSeriesAtInfinity (Morita.CohomologyEnd (G.dg s) a) :=
  AlgHom.ofLinearMap H.expand (H.one a) (fun _ _ => H.expand_mul ..)

def termTrace (c : AnnularChart U M) (a : DecoratedTangle s)
    (z : ClosedTerm T.labels True (vacuumStrip U)) :
    Endomorphism T a :=
  sweepTrace W.toTransport (bareRegion T c a) z

def termSeries (c : AnnularChart U M) (a : DecoratedTangle s)
    (z : ClosedTerm T.labels True (vacuumStrip U)) :
    Algebra.LaurentSeriesAtInfinity (Morita.CohomologyEnd (G.dg s) a) :=
  toSeries H a (termTrace W c a z)

variable {z : ClosedTerm T.labels True (vacuumStrip U)}

lemma termSeries_cls (n) :
    (termSeries H W c a z n).val = H.expand (termTrace W c a z).val n := rfl

namespace IntegralDuals
variable (o : IntegralDuals T)
include o

lemma termSeries_grade (e : c.Gap (frame a)) (hz : (bareRegion T c a).Allows False z)
    (n) :
    Morita.Homogeneous (Algebra.LaurentSeriesAtInfinity.degreeShift n)
      (termSeries H W c a z n).val := by
  rw [termSeries_cls, ← zero_add (Algebra.LaurentSeriesAtInfinity.degreeShift n)]
  exact H.grade ((o.traceExists W e).grade hz) n

lemma termTrace_scale (hz : (bareRegion T c a).Allows False z)
    (h : (bareRegion T c a).CanEnlarge t.hull)
    {D : DualPair T.laurent t z} {r} (n : D.ScaledSnake W.toTransport r) :
    D.traceStroke W.toTransport (bareRegion T c a) h.admissibleInterval hz =
      T.arrow a a (r • (termTrace W c a z).val) :=
  (o.traceExists W (((black_canEnlarge_iff ..).mp h).gap)).scale hz h n

lemma termTrace_regular (e : c.Gap (frame a))
    (hz : (bareRegion T c a).Allows True z) :
    (termTrace W c a z).val =
      T.localizeHom (sweepTrace (T.transport false) (bareRegion T c a) z).val := by
  have h := (o.traceExists W e).restrictRegular_sweepTrace hz
  rw [W.regular_eq] at h
  have q := ChangeMotion.over_sweepTrace T.localizationMap (o.traceExists_i e) hz
  rw [h] at q
  exact (bareRegion T c a).endStroke_injective _ q.symm

lemma termSeries_bound (e : c.Gap (frame a))
    (hz : (bareRegion T c a).Allows True z) :
    (termSeries H W c a z).Bound 0 := by
  change (H.expand (termTrace W c a z).val).Bound 0
  rw [o.termTrace_regular W e hz]
  exact H.bound _

lemma termSeries_regular (hz : (bareRegion T c a).Allows True z)
    (h : (bareRegion T c a).CanEnlarge t.hull)
    {D : DualPair T.integral t z} {r} (n : D.ScaledSnake (T.transport false) r) :
    T.reduction.mapArrow (D.traceStroke (T.transport false) (bareRegion T c a) h.admissibleInterval
        hz) =
      r • R.mapArrow (termSeries H W c a z 0).val := by
  have e := ((black_canEnlarge_iff ..).mp h).gap
  erw [termSeries_cls, o.termTrace_regular W e hz, H.reduceHom, (o.traceExists_i e).scale hz h n]
  exact T.reduction.mapArrow_smul ..

end IntegralDuals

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
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open _root_.CategoryTheory

variable {s : P → Skein.WeightedTangle.Boundary M} {a b : ∀ p, DecoratedTangle (s p)}
  (pp : DecoratedTanglePlot a) (qq : DecoratedTanglePlot b)
  {A : OrdinaryTheory} {T : TwistedTheory A} {G : BareTheory} (R : DenseEmbedding G A)

open Skein.Cylinder in
lemma sets_clear (pp : DecoratedTanglePlot a) :
    IsOpen {y : P × M.inside.X | frame (a y.1) y.2 = 0} := by
  rw [isOpen_iff_eventually]
  rintro ⟨p, x⟩ hp
  apply eventually_prod_of_pieces
  filter_upwards [plotFilter_iff.mp (act_plotFilter.mp pp)] with t ht
  intro cp
  obtain ⟨ρ, e⟩ := exists_retract t.cell.nonempty
  have n := ((ht _ (plotFilter_std e)).compatible (p.val, x) cp).regularFrame.off cp
  filter_upwards [(PlotAt.pv (A := Inner M)).eventually <|
    eventually_nhdsWithin_iff.mp (n (by
      change ¬(frame (a (t.i (ρ p.val))) x ≠ 0)
      rw [not_ne_iff, fixPiece t e p cp]
      exact hp))]
    with y hy cy
  have h : frame (a (t.i (ρ y.1.val))) y.2 = 0 := not_not.mp (hy cy)
  rw [fixPiece t e y.1 cy] at h
  exact h

include R in
lemma move_split (p q r : P) (u) :
    G.move pp qq q r (G.move pp qq p q u) =
      G.move pp qq p r u := by
  apply (R.embedding_bij ..).injective
  rw [R.move, R.move, R.move]
  exact A.transport.move_split (.weightZero A.labels pp p r) (.weightZero A.labels qq p r) q
    (Term.disjointWeights _ ) (Term.disjointWeights _) _

include R in
lemma move_shorter (j : Q ⟶ P) (p q : Q) (u) :
    G.move (pp.reindex (Topology.Prism.piecewiseLinear j))
      (qq.reindex (Topology.Prism.piecewiseLinear j)) p q u =
      G.move pp qq (j p) (j q) u := by
  apply (R.embedding_bij ..).injective
  rw [R.move pp qq]
  refine (R.move (pp.reindex (Topology.Prism.piecewiseLinear j))
      (qq.reindex (Topology.Prism.piecewiseLinear j)) _ _ u).trans ?_
  exact A.transport.move_pull j (.weightZero A.labels pp _ _) (.weightZero A.labels qq _ _) _

private lemma across (S : P → P → Prop)
    (thenDo : ∀ p q r, S p q → S q r → S p r)
    (h : ∀ p : P, ∃ s ∈ 𝓝 p, ∀ j : Topology.Prism.interval ⟶ P, (∀ t, j t ∈ s) →
      ∀ x y, S (j x) (j y)) :
    ∀ p q, S p q := by
  have near (p : P) : ∀ᶠ q in 𝓝 p, S p q ∧ S q p := by
    obtain ⟨_, s, r⟩ := h p
    obtain ⟨ε, pos, sub⟩ := Metric.mem_nhds_iff.mp s
    filter_upwards [Metric.ball_mem_nhds p pos] with q hq
    let L := AffineMap.lineMap (k := ℝ) p.val q.val
    let j : Topology.Prism.interval ⟶ P :=
      ⟨fun t => ⟨_, P.cell.convex.mapsTo_lineMap p.prop q.prop t.prop⟩,
        Topology.AffinePlot.IsPLMap.affine Topology.Prism.interval.cell L (fun _ => rfl)⟩
    have p0 : j 0 = p := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
    have q1 : j 1 = q := Subtype.ext (AffineMap.lineMap_apply_one _ _)
    have w := r j (fun t => sub ((convex_ball p.val ε).mapsTo_lineMap
      (Metric.mem_ball_self pos) (show q.val ∈ _ from hq) t.prop))
    exact ⟨p0 ▸ q1 ▸ w 0 1, p0 ▸ q1 ▸ w 1 0⟩

  intro p q
  have c : IsClopen {r | S p r} := by
    constructor
    · exact isOpen_compl_iff.mp (isOpen_iff_eventually.mpr fun r n => (near r).mono fun _ e k => n
          (thenDo _ _ _ k e.2))
    · exact isOpen_iff_eventually.mpr fun r a => (near r).mono fun _ e => thenDo _ _ _ a e.1
  have : PreconnectedSpace P :=
    isPreconnected_iff_preconnectedSpace.mp P.cell.convex.isPreconnected
  change q ∈ {r | S p r}
  rw [c.eq_univ ⟨p, (near p).self_of_nhds.1⟩]
  exact trivial

include R in
lemma transport (u : ∀ p, (G.dg (s p)).cohomHom (a p) (b p))
    (h : ∀ p : P, ∃ v ∈ 𝓝 p, ∀ j : Topology.Prism.interval ⟶ P, (∀ t, j t ∈ v) →
      ∀ x y, G.move (pp.reindex (Topology.Prism.piecewiseLinear j))
        (qq.reindex (Topology.Prism.piecewiseLinear j))
        x y (u (j x)) = u (j y)) :
    ∀ p q, G.move pp qq p q (u p) = u q :=
  across (fun p q => G.move pp qq p q (u p) = u q)
    (fun p q r h k => by rw [← move_split pp qq R p q r, h, k])
    (fun p => (h p).imp fun _ ⟨e, k⟩ =>
      ⟨e, fun j m x y => (move_shorter pp qq R j x y _).symm.trans (k j m x y)⟩)

variable {R} (H : LaurentExpansion R T) (W : CollisionTransport T)

lemma IntegralDuals.termSeries_move
    (o : IntegralDuals T) {c : P → AnnularChart U M} (cc : SmoothCharts c)
    (si : i.Short) (b : ∀ p, (c p).Blank (frame (a p)) i)
    {z : ClosedTerm T.labels True (vacuumStrip U)}
    (hz : ∀ p, (bareRegion T (c p) (a p)).Allows False z) (p q : P) (n) :
    G.move pp pp p q (termSeries H W (c p) (a p) z n).val =
      (termSeries H W (c q) (a q) z n).val := by
  rw [termSeries_cls, termSeries_cls, ← H.move pp pp p q,
    ← W.move_regular]
  have e := (cc.black pp T.labels).move_sweepTrace W.toTransport hz (o.hasDuals W U)
    (fun r => (black_admissibleInterval ..).mpr ⟨si, b r⟩) p q
  exact congrArg (fun u : T.laurentHom (a q) (a q) => H.expand u n) e

lemma IntegralDuals.termSeries_same
    (o : IntegralDuals T) {c : P → AnnularChart U M} (cc : SmoothCharts c)
    {s : Skein.WeightedTangle.Boundary M} (a : DecoratedTangle s)
    (si : i.Short) (b : ∀ p, (c p).Blank (frame a) i)
    {z : ClosedTerm T.labels True (vacuumStrip U)}
    (hz : ∀ p, (bareRegion T (c p) a).Allows False z) (p q : P) :
    termSeries H W (c p) a z = termSeries H W (c q) a z := by

  have e := (cc.black (.const a) T.labels).move_sweepTrace W.toTransport hz (o.hasDuals W U)
    (fun r => (black_admissibleInterval ..).mpr ⟨si, b r⟩) p q
  apply congrArg (toSeries H a)
  exact ((W.move_const p q (blackTerm T.labels a) (blackTerm T.labels a)
    (termTrace W (c p) a z).val).symm.trans e)

end Sweep

end

end OAI.Geometry.ExoticSphere
