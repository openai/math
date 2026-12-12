import OAI.Geometry.ExoticSphere.Sweep.AdditiveTrace

/-!
Transport the local trace as the annular chart and the background both vary smoothly.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {K : I → Manifold.Collars.CollaredPiece 2}
  {sites : ∀ i, Skein.WeightedTangle.Site (K i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}
  {C : Interpretation X} {W : FunctorialAction C}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open _root_.CategoryTheory

section
variable {Z : Type}

def supportTotal (a : P → SupportPair Z) : SupportPair (P × Z) :=
  ({z | z.2 ∈ (a z.1).1},{z | z.2 ∈ (a z.1).2})

lemma supportTotal_mono {a b : P → SupportPair Z} (h : ∀ p, a p ≤ b p) :
    supportTotal a ≤ supportTotal b :=
  ⟨fun z hz => (h z.1).1 hz, fun z hz => (h z.1).2 hz⟩

lemma supportTotal_push {L : Type} (a : P → SupportPair Z) (f : P → Z → L) :
    supportPush (fun z => (z.1, f z.1 z.2)) (supportTotal a) ≤
      supportTotal (fun p => supportPush (f p) (a p)) :=
  ⟨by rintro _ ⟨_,h,rfl⟩; exact ⟨_,h,rfl⟩,
    by rintro _ ⟨_,h,rfl⟩; exact ⟨_,h,rfl⟩⟩

lemma Separated.reindex [TopologicalSpace Z] {a b : P → SupportPair Z}
    (h : Separated (supportTotal a) (supportTotal b)) (f : Q ⟶ P) (ct : Continuous f) :
    Separated (supportTotal (a ∘ f)) (supportTotal (b ∘ f)) :=
  h.pull (ct.prodMap continuous_id)

end

section
variable {A : P → Window N M} {B : P → Window R M}

lemma swept_support (A : P → Window N M) :
    Window.span A = supportTotal (fun p => (A p).support) := by
  have e : range (Window.graph A) = {z | z.2 ∈ range (A z.1).e.f} := by
    ext ⟨p, y⟩
    constructor
    · rintro ⟨_, h⟩; cases h; exact ⟨_, rfl⟩
    · rintro ⟨x, h⟩; exact ⟨(p, x), Prod.ext rfl h⟩
  rw [Window.span, e]
  rfl

lemma SmoothWindows.total_high (pp : SmoothWindows A) :
    IsOpen (supportTotal (fun p => (A p).support)).1 := by
  rw [← swept_support]
  exact pp.graph_open.isOpen_range

lemma SmoothWindows.total_separated (pp : SmoothWindows A) (qq : SmoothWindows B)
    (h : ∀ p, Separated (A p).support (B p).support) :
    Separated (supportTotal (fun p => (A p).support)) (supportTotal (fun p => (B p).support)) :=
  Separated.boxes pp.total_high qq.total_high
    (disjoint_left.mpr fun z a b => disjoint_left.mp (h z.1).high a b)

end

structure SmoothCharts (c : P → AnnularChart U M) : Prop where
  small : ∀ {i : Interval}, i.Short → SmoothWindows (fun p => (c p).slots.window i)

lemma SmoothCharts.const (c : AnnularChart U M) :
    SmoothCharts (fun _ : P => c) := ⟨fun _ => SmoothWindows.const _⟩

lemma SmoothCharts.pull {c : P → AnnularChart U M} (pp : SmoothCharts c) (f : Q ⟶ P) :
    SmoothCharts (fun p => c (f p)) :=
  ⟨fun s => (pp.small s).pull f⟩

lemma SmoothCharts.window {c : P → AnnularChart U M} (pp : SmoothCharts c)
    {a : P → Interval} (slot : SmoothIntervals a) (s : i.Short) (e : ∀ p, a p ≤ i) :
    SmoothWindows (fun p => (c p).slots.window (a p)) := by
  rw [funext fun p => ((c p).slots.pre_window s (e p)).symm]
  exact (pp.small s).pre (slot.window (base U i) le_rfl e)

variable {s : P → Skein.WeightedTangle.Site M}

structure SmoothRegions (B : ∀ p, SweepRegion X U (s p)) : Prop where
  annularChart : SmoothCharts (fun p => (B p).annularChart)
  background : TermPlot (fun p => (B p).background)
  separated : Separated (supportTotal (fun p => fullSupport (B p).background)) (supportTotal (fun p => (B p).regionSupport))

lemma SmoothCharts.black {c : P → AnnularChart U M} (pp : SmoothCharts c)
    {a : P → Skein.WeightedTangle.Boundary M} {x : ∀ p, DecoratedTangle (a p)}
      (hx : DecoratedTanglePlot x) (X : Labels) :
    SmoothRegions (fun p => blackSweepRegion X (c p) (x p)) := by
  refine ⟨pp, blackTerm_smoothFamily X hx, ?_⟩
  change Separated (supportTotal (fun p => fullSupport (blackTerm X (x p))))
    (supportTotal (fun p => freeSupport (x p)))
  simp_rw [blackTerm_fullSupport]
  refine ⟨by simp [supportTotal], by simp [supportTotal], disjoint_left.mpr fun _ h => h⟩

namespace SmoothRegions
variable {B : ∀ p, SweepRegion X U (s p)}
    (pp : SmoothRegions B)

lemma pull (pp : SmoothRegions B) (f : Q ⟶ P) (ct : Continuous f) :
    SmoothRegions (fun p => B (f p)) :=
  ⟨pp.annularChart.pull f, pp.background.reindex f, pp.separated.reindex f ct⟩

include pp

lemma slot (h : ∀ p, (B p).admissibleInterval i) :
    TermPlot (fun p => ((B p).backgroundSlot (h p)).slot) := by
  have q : Separated (familyFootprint (fun p => (B p).background))
      (Window.span (fun p => (B p).slots.window i)) := by
    rw [swept_support]
    exact pp.separated.mono RawSupport.footprint_fullSupport
      (supportTotal_mono fun p => (h p).support)
  exact (pp.annularChart.small (h P.point).short).socket (fun p => (B p).portless) pp.background q

variable (h : ∀ p, (B p).admissibleInterval t.hull)
    (y : ClosedTerm X True (vacuumStrip U))

lemma wait : TermPlot (fun p => (B p).stationarySpectator (h p) y) :=
  (pp.slot (fun p => (h p).mono t.mh)).fill (.const y)

lemma wait_separated :
    Separated (supportTotal (fun p => fullSupport ((B p).stationarySpectator (h p) y)))
      (supportTotal (fun p => totalSupportSupport (B p).slots (B p).regionSupport t.l t.r.dn)) := by
  have q := pp.separated.mono le_rfl
    (supportTotal_mono (a := fun p => totalSupportSupport (B p).slots (B p).regionSupport t.l t.r.dn)
      (fun _ => inf_le_left))
  have m := (pp.annularChart.small ((h P.point).short.mono t.mh)).total_separated
    (pp.annularChart.small (h P.point).long.short)
    (fun p => ((B p).annularChart.separated (t.long (h p).short)).symm)

  refine (q.sup_left (m.mono le_rfl (supportTotal_mono (fun _ => inf_le_right)))).mono ?_ le_rfl
  refine supportTotal_mono
    (b := fun p => fullSupport (B p).background ⊔ ((B p).slots.window t.m).support) (fun p => ?_)
  rw [SweepRegion.stationarySpectator, BackgroundSlot.nestedDuals, BackgroundSlot.add,
      BackgroundSlot.slot, Window.fullSupport_load]
  exact sup_le_sup le_rfl (Window.fullSupport_up ..)

variable {z : ClosedTerm X True (vacuumStrip U)}
    (hz : ∀ p, (B p).Allows g z)

lemma sweepPath (f : P ⟶ Topology.Prism.interval) :
    TermPlot (fun p => ((B p).sweepPath (h p) y (hz p)).atP (f p)) := by
  let A p := (B p).slots.window (t.l.move t.r.dn (f p))
  have le (p : P) := Interval.move_le (i := t.l) (j := t.r.dn) le_sup_left le_sup_right (f p)
  have win : SmoothWindows A :=
    pp.annularChart.window ((SmoothIntervals.edge ..).pull f) (h P.point).long.short le
  let u : ClosedTerm X g (vacuumStrip U) := z.changeConstraint (fun _ => z.disjointWeights)
  let x p : ClosedTerm X g (s p) :=
    ((B p).stationarySpectator (h p) y).changeConstraint (fun _ => Term.disjointWeights _)

  have sep : Separated (familyFootprint x) (familyFootprint (fun p => (A p).up u)) := by
    refine (pp.wait_separated h y).mono RawSupport.footprint_fullSupport
      ((win.path_push _).trans ((supportPush_mono (familyFootprint_const u)).trans ?_))
    refine (supportTotal_push (fun _ => allowedSupport g z) (fun p => (A p).e.f)).trans
      (supportTotal_mono fun p => ?_)
    exact le_inf ((hz p).safe _ ((h p).long.short.mono (le p)))
      (((A p).push_le _).trans ((B p).slots.support_mono (h p).long.short (le p)))
  exact superpose_smoothFamily (fun p => (B p).portless)
    ((pp.wait h y).wrap _) (win.up (.const u)) sep

end SmoothRegions

structure ParallelTransport (D : Transport W g) (f : ∀ p, Arrow C (s p)) : Prop where
  src : TermPlot (fun p => (f p).src)
  tgt : TermPlot (fun p => (f p).tgt)
  commutativeSquare (p q) : D.Parallel (.reg p q src) (.reg p q tgt) (f p) (f q)

namespace ParallelTransport
variable {D : Transport W g} {f h : ∀ p, Arrow C (s p)}

lemma overOn {x y : ∀ p, ClosedTerm X True (s p)}
    (a : ParallelTransport D f) (hx : TermPlot x) (hy : TermPlot y)
    (r : ∀ p, (f p).Route (x p) (y p)) (p q) :
    D.Parallel (.reg p q hx) (.reg p q hy) (f p) (f q) := by
  cases funext (fun p => (r p).1)
  cases funext (fun p => (r p).2)
  exact a.commutativeSquare p q

lemma mul (a : ParallelTransport D f) (b : ParallelTransport D h)
    (e : ∀ p, (f p).src = (h p).tgt) :
    ParallelTransport D (fun p => f p * h p) :=
  ⟨b.src, a.tgt, fun p q => (a.overOn b.tgt a.tgt (fun i => ⟨e i, rfl⟩) p q).mul
      (b.commutativeSquare p q)⟩

lemma draw (D : Transport W g) {c : ∀ p, Context X True u (s p)}
    (pp : TermPlot c) (x : Arrow C u) :
    ParallelTransport D (fun p => W.applyContext (c p) x) :=
  ⟨pp.fill (.const _), pp.fill (.const _), fun p q =>
    (Transport.Parallel.const D p q x).apply (.reg p q pp)⟩

lemma run (D : Transport W g) {l r : Q}
    (x : ∀ p, ClosedPath X g (fun _ => s p) l r)
    (pp : TermPlot (fun z : P.prod Q => (x (Topology.Prism.left z)).atP (Topology.Prism.right z))) :
    ParallelTransport D (fun p => D.transportId (x p)) :=
  ⟨(pp.reindex (Topology.Prism.onLeft P l)).valid _, (pp.reindex (Topology.Prism.onLeft P r)).valid
      _,
    fun _ _ => D.parallel_square _ _ _ _ pp (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl)⟩

end ParallelTransport

lemma left_continuous (P Q : Topology.Prism) : Continuous (Topology.Prism.fst P Q) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

namespace SmoothRegions
variable {B : ∀ p, SweepRegion X U (s p)} (pp : SmoothRegions B)
    {z : ClosedTerm X True (vacuumStrip U)}
    (D : Transport W g)
    (hz : ∀ p, (B p).Allows g z)
include pp

lemma sweepArrow (A : DualPair C t z) (h : ∀ p, (B p).admissibleInterval t.hull) :
    ParallelTransport D (fun p => A.sweepArrow D (B p) (h p) (hz p)) :=
  ParallelTransport.run D (fun p => (B p).sweepPath (h p) A.spectator (hz p))
    ((pp.pull _ (left_continuous P Topology.Prism.interval)).sweepPath
      (fun _ => h _) A.spectator (fun _ => hz _) (Topology.Prism.snd _ _))

lemma traceStroke (A : DualPair C t z) (h : ∀ p, (B p).admissibleInterval t.hull) :
    ParallelTransport D (fun p => A.traceStroke D (B p) (h p) (hz p)) := by
  have a : ParallelTransport D (fun p => A.enter W ((B p).backgroundSlot (h p))) :=
    ParallelTransport.draw D (pp.slot (fun p => (h p).mono t.first_le)) A.eta
  have b : ParallelTransport D (fun p => A.exit W ((B p).backgroundSlot (h p))) :=
    ParallelTransport.draw D (pp.slot (fun p => (h p).mono t.last_le)) A.eps
  have n p := A.sweepArrow_route D (B p) (h p) (hz p)
  have o p := A.exit_route W ((B p).backgroundSlot (h p))
  exact (b.mul (pp.sweepArrow D hz A h) (fun p => (o p).join (n p))).mul a
    (fun p => ((o p).mul (n p)).join (A.enter_route ..))

include hz

lemma sweepTrace_parallelTransport (op : HasDuals D U) (h : ∀ p, (B p).admissibleInterval i) :
    ParallelTransport D (fun p => (B p).endStroke (sweepTrace D (B p) z)) := by
  obtain ⟨t, _, e⟩ := SweepRegion.has_orderedTriple (h P.point)
  have k p : (B p).CanEnlarge t.hull := ⟨i, (h p).short, h p, e⟩
  have v p : TraceExists D (B p) := ⟨op, _, h p⟩
  obtain ⟨A, n⟩ := op t z
  rw [← funext (fun p => (v p).traceStroke (hz p) (k p) n)]
  exact pp.traceStroke D hz A _

lemma move_sweepTrace (op : HasDuals D U) (h : ∀ p, (B p).admissibleInterval i) (p q : P) :
    D.move (.reg p q pp.background) (.reg p q pp.background)
      (sweepTrace D (B p) z).val = (sweepTrace D (B q) z).val :=
  ((pp.sweepTrace_parallelTransport D hz op h).commutativeSquare p q).eq_move.symm

end SmoothRegions

open Manifold.Surface (smoothCircle)
open Manifold.Cutting

lemma SmoothCharts.of_smooth (c : ℝ → AnnularChart U M)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      SmoothAt (Skein.FramedFamily.R.prod (U.toOpenManifold.prod smoothCircle)) M.inside.toOpenManifold
        (fun p => (c p.1).f p.2) (t, x)) :
    SmoothCharts (fun t : Topology.Prism.interval => c t.val) := by
  constructor
  intro i _
  let j (z : Band) := Skein.FramedCurve.spin (i.clip.f z)
  have k :
      Manifold.Orientation.PreservesOrientation Manifold.Orientation.bandOrientation
        Manifold.Orientation.circleOrientation j :=
    (Manifold.Orientation.positive_band_val.comp i.clip.positive).comp Skein.FramedCurve.spin_positive
  have a := SmoothScalars.edge
  unfold SmoothWindows PlacementPiecewiseSmooth
  filter_upwards [a] with p hp w hw
  let S := p.P.prod U.cylinder.inside.toOpenManifold
  let s : Set S.X := Prod.fst ⁻¹' p.s
  have t : SmoothGermWithin S R (fun y => (p.r y.1).val) s w :=
    (hp _ hw).comp smoothAt_fst.smoothGermWithin hw self_mem_nhdsWithin
  have b :
      Manifold.Orientation.PreservesOrientation (Manifold.Orientation.rightFirst U.orientation
          Manifold.Orientation.bandOrientation) (Manifold.Orientation.rightFirst U.orientation
          Manifold.Orientation.circleOrientation)
      (Prod.map id j) := (Manifold.Orientation.PreservesOrientation.identity _).prod k
  have n : SmoothAt S (U.toOpenManifold.prod smoothCircle) (fun y => Prod.map id j y.2) w :=
    (show LocalDiffeoAt (U.toOpenManifold.prod openBand) (U.toOpenManifold.prod smoothCircle) _ w.2 from b.regular w.2).smoothAt.comp (A := S) (f := Prod.snd) (x := w) smoothAt_snd
  exact (h _ (p.r w.1).prop _).compOn
    (A := S) (B := R.prod (U.toOpenManifold.prod smoothCircle)) (s := s) (f := fun y => ((p.r y.1).val, Prod.map id j y.2)) (x := w) (t.pair n.smoothGermWithin) hw

end Sweep

end

end OAI.Geometry.ExoticSphere
