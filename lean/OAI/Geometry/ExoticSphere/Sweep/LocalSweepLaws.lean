import OAI.Geometry.ExoticSphere.Sweep.LinkIdentities
import OAI.Geometry.ExoticSphere.Sweep.MotionInvariance

/-!
Pass strands of different weights across one another in a strip to establish the local commutation
laws of the sweep.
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

section
variable {s : Skein.WeightedTangle.Site M}

private def recolorSum (r : ℝ) (x y : ColoredTangle s) : ColoredTangle s where
  fiber c := if c = r then x.fiber c else y.fiber c
  finiteWeights := (y.finiteWeights.insert r).subset fun c h => by
    rcases eq_or_ne c r with e|e
    · exact Or.inl e
    · exact Or.inr (by rwa [mem_support, ite_eq_right e] at h)

private lemma recolorSum_smoothFamily (r : ℝ) {x y : P → ColoredTangle s}
    (a : ColoredTanglePlot x) (b : ColoredTanglePlot y) :
    ColoredTanglePlot (fun p => recolorSum r (x p) (y p)) := by
  constructor
  · intro c
    change DecoratedTanglePlot (fun p => if c = r then (x p).fiber c else (y p).fiber c)
    rcases eq_or_ne c r with e|e
    · simp only [ite_eq_left e]; exact a.1 c
    · simp only [ite_eq_right e]; exact b.1 c
  refine (b.2.insert r).subset fun c h => ?_
  rcases eq_or_ne c r with e|e
  · exact Or.inl e
  · change (fun p => frame (if c = r then (x p).fiber c else (y p).fiber c)) ≠ 0 at h
    simp only [ite_eq_right e] at h; exact Or.inr h

lemma combine_color {x y : P → ClosedTerm X True s}
    (a : TermPlot x) (b : TermPlot y) {r t : ℝ} {w v : P → Frame (Inner M)}
    (u : ∀ p, ColoredLink (x p) r (w p))
    (i : ∀ p, ColoredLink (y p) t (v p))
    (n : r ≠ t) :
    ∃ z : P → ClosedTerm X False s, TermPlot z ∧
      ∀ p, markedWire (z p) = markedWire (x p) + markedWire (y p) := by
  let f p := (x p).asColoredTangle (u p).plain
  let g p := (y p).asColoredTangle (i p).plain
  have e := recolorSum_smoothFamily (x := f) (y := g) r (a.asColoredTangle _) (b.asColoredTangle _)
  refine ⟨_, TermPlot.ofColoredTangle X (.const _) e (fun _ => False.elim),
      fun p => MarkedWire.ext ?_ ?_⟩
  · change (recolorSum r (f p) (g p)).profile = (x p).profile + (y p).profile
    funext c
    rw [Pi.add_apply]
    change frame (if c = r then (f p).fiber c else (g p).fiber c) = _
    rcases eq_or_ne c r with rfl|h
    · rw [ite_eq_left rfl, (i p).alone _ n, add_zero]
      exact congrFun ((x p).asColoredTangle_w _) c
    · rw [ite_eq_right h, (u p).alone _ h, zero_add]
      exact congrFun ((y p).asColoredTangle_w _) c
  · change ∅ = (x p).marks ∪ (y p).marks
    rw [(u p).plain, (i p).plain, empty_union]

end

variable {s : Skein.WeightedTangle.Boundary M} {a : DecoratedTangle s} {c : AnnularChart U M}
  {C : Interpretation X} {W : FunctorialAction C} {D : Transport W False}
  {x y : ClosedTerm X True (vacuumStrip U)}

lemma TraceExists.meet (b : TraceExists D (blackSweepRegion X c a))
    {z : P → ClosedTerm X False (vacuumStrip U)} (h : TermPlot z)
    (m : ∀ p, (z p).marks = ∅)
    (n : ∀ p, (z p).profile 0 = 0)
    {p q : P} (f : markedWire (z p) = markedWire x) (g : markedWire (z q) = markedWire y) :
    sweepTrace D (blackSweepRegion X c a) x = sweepTrace D (blackSweepRegion X c a) y := by
  let e : ClosedPath X False (fun _ => vacuumStrip U) p q :=
    ⟨z, h,
      by change DisjointWeights (markedWire (z p)).w; rw [f]; exact x.disjointWeights,
      by change DisjointWeights (markedWire (z q)).w; rw [g]; exact y.disjointWeights⟩
  rw [← show e.lo = x from markedWire_ext f, ← show e.hi = y from markedWire_ext g]
  exact b.invariant_under_link_motion e m n

lemma TraceExists.cross (b : TraceExists D (blackSweepRegion X c a))
    {r t : ℝ} {w v} (u : ColoredLink x r w) (i : ColoredLink y t v)
    (r0 : r ≠ 0) (t0 : t ≠ 0) (ne : r ≠ t) :
    Commute (sweepTrace D (blackSweepRegion X c a) x) (sweepTrace D (blackSweepRegion X c a)
        y) := by
  let k := OrderedIntervals.has_pair.some
  rw [Commute, SemiconjBy, ← b.stack (u.admissibleSweepTerm _ _ r0) (i.admissibleSweepTerm _ _ t0) k,
    ← b.stack (i.admissibleSweepTerm _ _ t0) (u.admissibleSweepTerm _ _ r0) k]
  symm
  have l := (move_smoothFamily (base U 1) (sup_le k.left k.right)).up (.const x)
  have r := (move_smoothFamily (base U 1) (sup_le k.right k.left)).up (.const y)
  obtain ⟨z, h, e⟩ := combine_color l r (fun _ => u.up _) (fun _ => i.up _) ne
  refine b.meet h ?_ ?_ (p := 0) (q := 1) ?_ ?_
  · intro p
    change (markedWire (z p)).marks = _
    rw [e, MarkedWire.marks_add]
    exact (congrArg₂ (· ∪ ·) (u.up _).plain (i.up _).plain).trans (empty_union _)
  · intro p
    change (markedWire (z p)).w _ = _
    rw [e, MarkedWire.w_add, Pi.add_apply]
    exact (congrArg₂ (· + ·) ((u.up _).alone _ r0.symm) ((i.up _).alone _ t0.symm)).trans
      (add_zero _)
  · rw [e, Interval.move_zero, Interval.move_zero, OrderedIntervals.stack, WindowPair.markedWire_pair]; rfl
  · rw [e, Interval.move_one, Interval.move_one, OrderedIntervals.stack, WindowPair.markedWire_pair, add_comm]; rfl

end Sweep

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

open FramedLink (BasedLoopClass Conjugate)
variable {s : Skein.WeightedTangle.Boundary M} {u : Skein.WeightedTangle.Boundary N}
  {a : DecoratedTangle s} {c : AnnularChart U M}
  {A B : OrdinaryTheory} {T : TwistedTheory A} {S : TwistedTheory B}
  {W : CollisionTransport T} {V : CollisionTransport S}
  {D : CollisionRetraction W V} {G : BareTheory} {R : DenseEmbedding G A}
  {H : LaurentExpansion R T}

structure LocalSweepLaws (D : CollisionRetraction W V) (H : LaurentExpansion R T) :
    Prop extends LinkIdentities D where
  diskRank : DiskRank A
  respectsRescaling : RescalingInvariant W H

/-- Local sweep series. -/
def loopSeries {U : Manifold.Collars.OrientedManifold 2} (H : LaurentExpansion R T)
    (W : CollisionTransport T)
    (c : AnnularChart U M) (a : DecoratedTangle s) (d : BasedLoopClass U.X) :=
  toSeries H a (loopTrace W c a d)

def weightedRepresentative (X : Labels) {U : Manifold.Collars.OrientedManifold 2}
    (d : BasedLoopClass U.X) (r : ℝ) :=
  weightedTerm X r (linkWire U.cylinder (linkRepresentative d))

lemma loopSeries_termSeries (d : BasedLoopClass U.X) :
    loopSeries H W c a d = termSeries H W c a (weightedRepresentative T.labels d 1) := rfl

omit [Nonempty U.X] in
lemma weightedRepresentative_coloredLink (kn : FramedLink.LinkClassification) (X : Labels)
    (d : BasedLoopClass U.X) (r : ℝ) :
    ColoredLink (weightedRepresentative X d r) r (linkRepresentative d) := by
  have := coloredLink_weightedTerm X r (linkWire U.cylinder (linkRepresentative d))
  rw [linkWire_lays (linkRepresentative_representsLoops kn d).tidy] at this
  exact this

namespace LocalSweepLaws

variable (p : LocalSweepLaws D H) (e : c.Gap (frame a))
include p e

lemma loopSeries_coloredLink {d} {w} (s : Sweep.RepresentsLoops U w [d])
    {z} (k : ColoredLink z 1 w) :
    loopSeries H W c a d = termSeries H W c a z :=
  congrArg (toSeries H a) (p.toLinkIdentities.loopTrace_coloredLink e s k)

lemma rescale_loopSeries (d : BasedLoopClass U.X) {r : ℝ} (h : 0 < r) :
    rescaleSeries r (loopSeries H W c a d) = termSeries H W c a
      (weightedRepresentative T.labels d r) := by
  obtain ⟨F, echo⟩ := p.respectsRescaling r h
  let L := Recoloring.remix (Reweighting.scale r h) F.key.injective False
  have v := p.integralDuals.traceExists W e
  have stamp :
      HEq ((F.key.functorialAction False).termMap.mapRegular (weightedRepresentative T.labels d 1))
        (weightedRepresentative T.labels d r) :=
    (L.mapRegular_weightedTerm F.map 1 _).trans
      (heq_of_eq (congrArg (weightedRepresentative T.labels d) (mul_one r)))
  have want := L.black_sweepTrace F.map v v
    ((weightedRepresentative_coloredLink p.linkTools T.labels _ _).admissibleSweepTerm a c one_ne_zero)
    ((weightedRepresentative_coloredLink p.linkTools T.labels _ _).admissibleSweepTerm a c h.ne') stamp
  obtain ⟨u, eq, out⟩ := echo (termTrace W c a (weightedRepresentative T.labels d 1)).val
  have eq' : u = (termTrace W c a (weightedRepresentative T.labels d r)).val :=
    T.laurent.arrow_injective _ _ (eq_of_heq (eq.symm.trans want))
  rw [eq'] at out
  exact Algebra.LaurentSeriesAtInfinity.ext (fun n => (out n).symm)

lemma comm (d d' : BasedLoopClass U.X) {r : ℝ} (h : 1 < r) :
    Commute (loopSeries H W c a d) (rescaleSeries r (loopSeries H W c a d')) := by
  have hr := zero_lt_one.trans h
  rw [p.rescale_loopSeries e _ hr, loopSeries_termSeries]
  exact ((p.integralDuals.traceExists W e).cross
    (weightedRepresentative_coloredLink p.linkTools T.labels d 1) (weightedRepresentative_coloredLink p.linkTools T.labels d' r)
    one_ne_zero hr.ne' h.ne).map (toSeries H a)

variable {U' : Manifold.Collars.OrientedManifold 2} [Nonempty U'.X]

lemma apart {b : AnnularChart U' M} (e' : b.Gap (frame a))
    (dis : Disjoint (range c.f) (range b.f))
    (d : BasedLoopClass U.X) (d' : BasedLoopClass U'.X) {r : ℝ} (h : 0 < r) :
    Commute (loopSeries H W c a d) (rescaleSeries r (loopSeries H W b a d')) := by
  rw [p.rescale_loopSeries e' _ h, loopSeries_termSeries]
  apply Commute.map _ (toSeries H a)
  apply (bareRegion T c a).endStroke_injective
  rw [SweepRegion.endStroke_mul, SweepRegion.endStroke_mul]
  exact (p.integralDuals.traceExists W e).apart (p.integralDuals.traceExists W e') rfl dis
    ((weightedRepresentative_coloredLink p.linkTools T.labels d _).admissibleSweepTerm _ _ one_ne_zero)
    ((weightedRepresentative_coloredLink p.linkTools T.labels d' _).admissibleSweepTerm _ _ h.ne')

lemma grade (d : BasedLoopClass U.X) (n) :
    Morita.Homogeneous (Algebra.LaurentSeriesAtInfinity.degreeShift n)
      (loopSeries H W c a d n).val :=
  p.integralDuals.termSeries_grade H W e ((weightedRepresentative_coloredLink p.linkTools T.labels d
        _).admissibleSweepTerm _ _ one_ne_zero) n

lemma bound (d : BasedLoopClass U.X) (clear : ∀ x, frame a (c.f x) = 0) :
    (loopSeries H W c a d).Bound 0 :=
  p.integralDuals.termSeries_bound H W e (admissibleSweepTerm_of_frame_zero c clear True
      (weightedRepresentative T.labels d _))

lemma two (x : U.X) :
    loopSeries H W c a ⟨x, .refl x⟩ = 2 := by
  rw [loopSeries, p.toLinkIdentities.two p.diskRank e, map_ofNat]

lemma polarization : PolarizationLaw (loopSeries H W c a) :=
  polarization_map (p.toLinkIdentities.polarization e) (toSeries H a).toRingHom

lemma conj {d d'} (f : Conjugate d d') :
    loopSeries H W c a d = loopSeries H W c a d' :=
  congrArg (toSeries H a) (p.toLinkIdentities.loopTrace_conj e f)

lemma pre (f : Manifold.Collars.OrientedEmbedding U' U) (d : BasedLoopClass U'.X) :
    loopSeries H W (c.pre f) a d = loopSeries H W c a (onBasedLoop f d) := by
  have k := weightedRepresentative_coloredLink p.linkTools T.labels d 1
  rw [loopSeries_termSeries, p.loopSeries_coloredLink e (tells_onStrip f
        (linkRepresentative_representsLoops p.linkTools d)) (k.up (stripWindow f))]
  apply congrArg (toSeries H a)
  apply (bareRegion T c a).endStroke_injective
  refine (p.integralDuals.traceExists W (e.pre f)).onStrip (p.integralDuals.traceExists W e) ?_ f
    rfl rfl
    (k.admissibleSweepTerm _ _ one_ne_zero) ((k.up (stripWindow f)).admissibleSweepTerm _ _ one_ne_zero) rfl
  obtain ⟨_, s, h⟩ := e
  exact ⟨_, (black_admissibleInterval ..).mpr ⟨s, h.pre f⟩, (black_admissibleInterval ..).mpr
      ⟨s, h⟩⟩

omit e in
lemma move (b : ℝ → AnnularChart U M) (r : AnnularChart.SmoothFamily b) (f : i.Short)
    (g : ∀ x ∈ Icc 0 1, (b x).Blank (frame a) i)
    (d : BasedLoopClass U.X) :
    loopSeries H W (b 0) a d = loopSeries H W (b 1) a d :=
  p.integralDuals.termSeries_same H W (.of_smooth b r) a f (fun x => g _ x.prop)
    (fun _ => (weightedRepresentative_coloredLink p.linkTools T.labels d _).admissibleSweepTerm _ _
        one_ne_zero) 0 1

lemma post (q : Unary s u)
    (post_gap : ∀ i : Interval, c.Blank (frame a) i →
      (c.post (q.placements ())).Blank (frame (q.insert fun _ => a)) i)
    (d : BasedLoopClass U.X) (n) :
    (G.unary q).mapCohomology (loopSeries H W c a d n).val =
      (loopSeries H W (c.post (q.placements ())) (q.insert fun _ => a) d n).val := by
  let b := q.insert fun _ => a
  let c' := c.post (q.placements ())
  let z := weightedRepresentative T.labels d 1
  have k := weightedRepresentative_coloredLink p.linkTools T.labels d 1
  have big : NondegenerateInputs (fun _ : Unit => M) N :=
    fun _ => .inl (bareRegion T c a).portless.ne
  have e' : c'.Gap (frame b) :=
    e.imp fun _ h => ⟨h.1, post_gap _ h.2⟩
  obtain ⟨v, hv, eq⟩ := H.push q big (termTrace W c a z).val

  have unique : v = (termTrace W c' b z).val := by
    apply T.laurent.arrow_injective
    refine hv.symm.trans ((p.integralDuals.traceExists W e).draw (p.integralDuals.traceExists W e')
        ?_
      (Term.weightZero T.labels _ _ q big) (Term.plug_weightZero q big (fun _ => a)) rfl
      (k.admissibleSweepTerm _ _ one_ne_zero) (k.admissibleSweepTerm _ _ one_ne_zero))
    obtain ⟨_, w, h⟩ := e
    exact ⟨_, (black_admissibleInterval ..).mpr ⟨w, h⟩, (black_admissibleInterval ..).mpr
        ⟨w, post_gap _ h⟩⟩
  rw [unique] at eq
  exact (eq n).symm

end LocalSweepLaws

end Sweep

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

open Skein.TangleCategory FramedLink Skein.EnhancedSewing Skein.SweepTrace Skein.SpatialAlgebra

variable {Z : GlobalDiagram .bare} {w : IsLocal Z}
  {A B : OrdinaryTheory} {T : TwistedTheory A} {S : TwistedTheory B}
  {W : CollisionTransport T} {V : CollisionTransport S} {D : CollisionRetraction W V}
  {R : DenseEmbedding (bareTheory w) A} {H : LaurentExpansion R T}
  {s u : Skein.TangleCategory.Site}

lemma bareTheory_unary_map (w : IsLocal Z) (q : UnaryPlacement s u)
    {a b : s.obj} (x : (w.places.C s).cohomHom a b) :
    (w.places.one q).mapCohomology x =
      ((bareTheory w).unary (ordinaryUnary q)).mapCohomology (i := bareWire a)
        (i' := bareWire b) x := by
  change (fieldGraph (bareUnary Z q)).mapCohomology (i := a) (i' := b) x =
    (fieldGraph (push Z (ordinaryUnary q))).mapCohomology (i := bareWire a) (i' := bareWire b) x
  rw [fieldGraph, fieldGraph, Morita.toQuasiFunctor_cohomology, Morita.toQuasiFunctor_cohomology]
  rfl

abbrev EndSeries (w : IsLocal Z) (a : s.obj) :=
  Algebra.LaurentSeriesAtInfinity (Morita.CohomologyEnd (w.places.C s) a)

abbrev bareLoopSeries {U : Manifold.Collars.OrientedManifold 2} (H : LaurentExpansion R T)
    (W : CollisionTransport T)
    (c : AnnularChart U s.m) (a : s.obj) (d : BasedLoopClass U.X) : EndSeries w a :=
  loopSeries H W c (bareWire a) d

namespace LocalSweepLaws
variable (p : LocalSweepLaws D H)
include p

lemma post_unaryPlacement (q : UnaryPlacement s u) (a : s.obj) (c : AnnularChart U s.m) (e : c.Gap a.w)
    (d : BasedLoopClass U.X) :
    Algebra.LaurentSeriesAtInfinity.mapAlg ((w.places.one q).onEnd a) (bareLoopSeries H W c a d) =
      bareLoopSeries H W (c.post q.s) (q.obj a) d := by
  refine Algebra.LaurentSeriesAtInfinity.ext (fun n => ?_)
  exact (bareTheory_unary_map w q (bareLoopSeries H W c a d n).val).trans
    (p.post (a := bareWire a) e (ordinaryUnary q)
      (fun _ b => AnnularChart.Blank.post_unaryPlacement (a := a) b q) d n)

def localReading (a : s.obj) : LocalReading s.m a.w (EndSeries w a) where
  read c _ d := bareLoopSeries H W c a d
  conj {_} c h {d _} f :=
    letI : Nonempty _ := ⟨d.1⟩
    p.conj (c := c) (a := bareWire a) h f
  pre c h q d :=
    letI : Nonempty _ := ⟨d.1⟩
    letI : Nonempty _ := ⟨q.f d.1⟩
    p.pre (c := c) (a := bareWire a) h q d
  move c _ _ d _ r s b :=
    letI : Nonempty _ := ⟨d.1⟩
    p.move (a := bareWire a) c r s b d

def localSeries : LocalSeries w.places where
  reading := p.localReading
  graded a _ c e d n :=
    letI : Nonempty _ := ⟨d.1⟩
    p.grade (a := bareWire a) (c := c) e d n
  commutes_rescaled a _ c e d d' _ h :=
    letI : Nonempty _ := ⟨d.1⟩
    p.comm (a := bareWire a) (c := c) e d d' h
  apart a _ _ c b dis e e' d d' _ h :=
    letI : Nonempty _ := ⟨d.1⟩
    letI : Nonempty _ := ⟨d'.1⟩
    p.apart (a := bareWire a) (c := c) e (b := b) e' dis d d' (zero_lt_one.trans h)
  constant_loop a _ c e x :=
    letI : Nonempty _ := ⟨x⟩
    p.two (a := bareWire a) (c := c) e x
  polarization a _ c e x g h j :=
    letI : Nonempty _ := ⟨x⟩
    p.polarization (a := bareWire a) (c := c) e x g h j
  place q a _ c e d :=
    letI : Nonempty _ := ⟨d.1⟩
    p.post_unaryPlacement q a c e d
  integral a _ c m e d :=
    letI : Nonempty _ := ⟨d.1⟩
    p.bound (a := bareWire a) (c := c) e d m

def bareSweep : Skein.SweepTrace.Sweep w.places := p.localSeries.bareSweep p.gaps

omit [Nonempty U.X] in
lemma bareSweep_gap (a : s.obj) (c : AnnularChart U s.m) (e : c.Gap a.w) (d : BasedLoopClass U.X) :
    p.bareSweep.trace c.strip a d.2 = bareLoopSeries H W c a d := by
  rw [bareSweep, LocalSeries.bareSweep_strip, LocalSeries.extend,
      LocalReading.extendedValue_gap _ _ _ _ e]
  rfl

lemma agreesLocally : AgreesLocally p.bareSweep H W where
  integralDuals := p.integralDuals
  series_eq a _ _ c e _ _ k d t := by
    rw [p.bareSweep_gap a c e d]
    exact (p.loopSeries_coloredLink (a := bareWire a) (c := c) e t k).symm

lemma motionInvariant : MotionInvariant p.bareSweep :=
  p.agreesLocally.motionInvariant p.linkTools p.gaps

end LocalSweepLaws
end Sweep

end

end

end

end OAI.Geometry.ExoticSphere
