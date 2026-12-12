import OAI.Geometry.ExoticSphere.Annulus.Holonomy
import OAI.Geometry.ExoticSphere.Annulus.PlateAction
import OAI.Geometry.ExoticSphere.Annulus.SingleCoreBound
import OAI.Geometry.ExoticSphere.CrossingBounds.CrossingStates
import OAI.Geometry.ExoticSphere.Sweep.BendTrace
import OAI.Geometry.ExoticSphere.Sweep.CyclicSweep
import OAI.Geometry.ExoticSphere.Sweep.PlanarConcentration
import OAI.Geometry.ExoticSphere.Sweep.Reflection

/-!
Reduce the two-strand bound to the estimate for one core. This gives the degree bound and reflection
law for the torus sweep.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

open Sweep (weightedTerm coloredLink_weightedTerm ColoredLink)
open FramedRing (ann)

namespace FramedRing

variable {g h : FramedRing}

/-- Suitable pair in annulus. -/
structure SeparatedRings (g h : FramedRing) : Prop where
  fst : g.Annular
  snd : h.Annular
  sep : (g.x, g.s) ≠ (h.x, h.s)

theorem separatedRings_s (m : g.Annular) (n : h.Annular) (sep : g.s ≠ h.s) :
    SeparatedRings g h :=
  ⟨m, n, fun e => sep (congrArg Prod.snd e)⟩

theorem SeparatedRings.disj (c : SeparatedRings g h) :
    Disjoint (TangleCategory.support g.annularFrame) (TangleCategory.support h.annularFrame) := by
  refine disjoint_left.mpr fun z a b => c.sep ?_
  have x := (memA c.fst.det).mp a
  have y := (memA c.snd.det).mp b
  exact Prod.ext (x.1.symm.trans y.1) (x.2.symm.trans y.2)

def SeparatedRings.act (c : SeparatedRings g h) : DecoratedTangle (emptyBoundary ann.cylinder) :=
  BinaryFunctor.join c.fst.act c.snd.act c.disj

theorem separatedRings_smoothFamily {P : Topology.Prism} {g h : P → FramedRing}
    (p : SmoothFamily g) (q : SmoothFamily h) (f : ∀ t, SeparatedRings (g t) (h t)) :
    DecoratedTanglePlot (fun t => (f t).act) :=
  BinaryFunctor.join_plot (fun t => (f t).disj) (p.annularWire _) (q.annularWire _)

def standardCore (b : Bool) (s : Band) : FramedRing :=
  ⟨0, s, if b then e 1 else -e 1, e 0⟩

lemma standardCore_det (b : Bool) (s : Band) :
    (standardCore b s).det = if b then -1 else 1 := by
  cases b <;> simp [det, standardCore, e]

lemma standardCore_fit (b : Bool) (s : Band) : (standardCore b s).Annular :=
  ⟨(0 : Band).property, s.property, by rw [standardCore_det]; split <;> norm_num⟩

lemma standardCore_pair (b c : Bool) {s t : Band} (h : s ≠ t) :
    SeparatedRings (standardCore b s) (standardCore c t) :=
  separatedRings_s (standardCore_fit ..) (standardCore_fit ..) (fun r => h (Subtype.ext r))

lemma standardCore_pos (f : g.Annular) (s : Band) :
    0 < (standardCore (decide (g.det < 0)) s).det * g.det := by
  rw [standardCore_det]
  simp only [decide_eq_true_eq]
  rcases f.det.lt_or_gt with n|p
  · simp [n]
  simpa [p.not_gt] using p

def Axis (w : Frame A) (b : Bool) (s : Band) :=
  ∀ y v,
    w ((y, 0), s) v 0 = v.2 ∧
    w ((y, 0), s) v 1 = if b then v.1.2 else -v.1.2

lemma Axis.standardCore_eq {b : Bool} {s : Band} {w : Frame A}
    (a : Axis w b s) (y : Circle) :
    w ((y, 0), s) = (standardCore b s).annularFrame ((y, 0), s) := by
  refine ContinuousLinearMap.ext fun v => ?_
  erw [evalA (z := ((y, 0), s)) ((standardCore_fit b s).hit y)]
  apply PiLp.ext
  rintro i
  obtain ⟨p, q⟩ := a y v
  cases b <;> fin_cases i <;> simp [standardCore, e, p, q]

lemma standardCore_supp (b : Bool) (s : Band) {z : A.X} :
    z ∈ TangleCategory.support (standardCore b s).annularFrame ↔ ∃ y, z = ((y, 0), s) := by
  rw [(standardCore_fit b s).supp]
  exact exists_congr fun _ => eq_comm

lemma wire_eq {u v : Frame A} (h : TangleCategory.support u = TangleCategory.support v)
    (a : EqOn u v (TangleCategory.support u)) : u = v := by
  funext z
  by_cases w : z ∈ TangleCategory.support u
  · exact a w
  have x : z ∉ TangleCategory.support v := h ▸ w
  exact (by_contradiction w).trans (by_contradiction x).symm

lemma wire_one {u : Frame A} {b : Bool} {s : Band}
    (h : TangleCategory.support u = {z | ∃ y, z = ((y,0),s)}) (a : Axis u b s) :
    u = (standardCore b s).annularFrame := by
  refine wire_eq (h.trans (Set.ext fun _ => (standardCore_supp ..).symm)) ?_
  rw [h]
  rintro _ ⟨y, rfl⟩
  exact a.standardCore_eq y

lemma wire_two {u : Frame A} {b c : Bool} {s t : Band}
    (ne : s ≠ t)
    (h : TangleCategory.support u = {z | (∃ y, z = ((y,0),s)) ∨ (∃ y, z = ((y,0),t))})
    (x : Axis u b s) (y : Axis u c t) :
    u = (standardCore b s).annularFrame + (standardCore c t).annularFrame := by
  have d := (standardCore_pair b c ne).disj
  apply wire_eq
  · rw [h, FramedCurve.supp_join d]
    exact Set.ext fun _ => or_congr (standardCore_supp ..).symm (standardCore_supp ..).symm
  rw [h]
  rintro _ (⟨z,rfl⟩|⟨z,rfl⟩)
  · have e : (standardCore c t).annularFrame ((z, 0), s) = 0 :=
      by_contradiction (disjoint_left.mp d ((standardCore_fit b s).mem z))
    rw [Pi.add_apply, e, add_zero, x.standardCore_eq]
  · have e : (standardCore b s).annularFrame ((z, 0), t) = 0 :=
      by_contradiction (disjoint_right.mp d ((standardCore_fit c t).mem z))
    rw [Pi.add_apply, e, zero_add, y.standardCore_eq]

variable {j k : FramedRing}

lemma SeparatedRings.arc_lt (p : SeparatedRings g h) (q : SeparatedRings j k)
    (l : Arc g j) (r : Arc h k)
    (lt : g.s < h.s) (lt' : j.s < k.s) (t : Topology.Prism.interval) :
    SeparatedRings (l.run t.val) (r.run t.val) := by
  rcases t with ⟨t, ht⟩
  refine separatedRings_s (l.annular p.fst q.fst ht) (r.annular p.snd q.snd ht) (ne_of_lt ?_)
  dsimp only [Arc.run]
  rcases ht.1.eq_or_lt with e|b
  · simpa [← e]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left lt.le (sub_nonneg.mpr ht.2))
    (mul_lt_mul_of_pos_left lt' b)

end FramedRing

variable {O : OrdinaryTheory} {T : TwistedTheory O}

namespace RingBounds

open PosedTrace (nil stripSite)

abbrev body (T : TwistedTheory O) (a : DecoratedTangle (emptyBoundary ann.cylinder)) :=
  weightedTerm T.labels 1 a

lemma forgetWeights (a : DecoratedTangle (emptyBoundary ann.cylinder)) :
    T.forgetfulLabels.closedTerm (body T a) = ClosedTerm.weightZero O.labels a := by
  refine (ForgetfulLabels.of T.forgetfulLabels (RegularTangle.withWeight (vac_hue _ 1) a)).trans ?_
  change ClosedTerm.weightZero O.labels (RegularTangle.withWeight (vac_hue _ 1) a).all = _
  rw [RegularTangle.all_withWeight]

open AnnularWords hiding chargeSign
open Skein.SpatialAlgebra

variable {S : PhasePair} {r : S.Reflection} {b : EnhancedSewing.CylinderOps}
    (D : AnnularModelAt r.diskAction b models .bare)

abbrev origin (a : Word .bare) : DecoratedTangle (emptyBoundary ann.cylinder) :=
  decoratedTangle (D.words.obj a)

abbrev IntegralPath (T : TwistedTheory O) :=
  ClosedPath T.labels True (fun _ : Topology.Prism.interval => stripSite) 0 1

def RealizedByCores (n : ℕ) (x : ClosedTerm T.labels True stripSite) : Prop :=
  ∃ (a : Word .bare) (p : IntegralPath T), a.n = n ∧ p.lo = body T (RingBounds.origin D a) ∧ p.hi =
    x

variable {D} {x y : ClosedTerm T.labels True stripSite}

theorem realizeByCores (R : DenseEmbedding (bareTheory (S.isLocal .bare)) O) (t : TotalWidthTwo D)
    {n m} (fx : RealizedByCores (T := T) D n x) (fy : RealizedByCores (T := T) D m y)
      (count : n + m = 2) :
    SlopeAndRay.HoldsAfterReduction T x y := by
  obtain ⟨a, p, rfl, e, rfl⟩ := fx
  obtain ⟨c, q, rfl, h, rfl⟩ := fy
  apply SlopeAndRay.alongClosedPaths p q
  rw [e, h]
  unfold SlopeAndRay.HoldsAfterReduction
  erw [forgetWeights, forgetWeights]
  exact (t a c count).push (R.map (x := RingBounds.origin D a) (y := RingBounds.origin D c))
    (R.ff _ _ _ _)

theorem feed_route (a : Word .bare)
    {z : Topology.Prism.interval → DecoratedTangle (emptyBoundary ann.cylinder)}
      (pp : DecoratedTanglePlot z)
    (start : frame (RingBounds.origin D a) = frame (z 0))
    (stop : ColoredLink x 1 (frame (z 1))) :
    RealizedByCores (T := T) D a.n x := by
  refine ⟨a, TermPath.reg 0 1 (weightedTerm_smoothFamily T.labels 1 pp), rfl, ?_, ?_⟩
  · exact congrArg (body T) (frame_ext start.symm)
  · exact (coloredLink_weightedTerm ..).eq stop

theorem realizedByCores_empty : RealizedByCores (T := T) D 0 (nil T.labels) := by
  refine feed_route .nil (.const (WeightedTangle.emptyTangle _)) ?_ (coloredLink_empty ..)
  simp only [RingBounds.origin, WordRealization.obj, Word.nil, ite_true]

variable {g h : FramedRing}
open FramedRing (standardCore)

theorem realizedByCores_one (f : g.Annular) (k : ColoredLink x 1 g.annularFrame) :
    RealizedByCores (T := T) D 1 x := by
  let l := decide (g.det < 0)
  let a : Word .bare := ⟨⟨1, fun _ => l⟩, nofun⟩
  obtain ⟨w, _, supp, axes⟩ := D.straight a
  have e : frame (RingBounds.origin D a) = (standardCore l (w (0 : Fin 1))).annularFrame := by
    refine FramedRing.wire_one (supp.trans (Set.ext fun _ => ?_)) (axes (0 : Fin 1))
    exact Fin.exists_fin_one
  obtain ⟨j⟩ := FramedRing.arc (FramedRing.standardCore_pos f (w (0 : Fin 1)))
  refine feed_route a (j.smoothFamily.annularWire (fun t => j.annular
        (FramedRing.standardCore_fit ..) f t.property)) ?_ ?_
  · change frame (RingBounds.origin D a) = (j.run 0).annularFrame
    rwa [j.run_zero]
  · change ColoredLink x 1 (j.run 1).annularFrame
    rwa [j.run_one]

theorem realizedByCores_of_lt (f : g.Annular) (f' : h.Annular) (lt : g.s < h.s)
    (k : ColoredLink x 1 (g.annularFrame + h.annularFrame)) :
    RealizedByCores (T := T) D 2 x := by
  let l := decide (g.det < 0)
  let l' := decide (h.det < 0)
  let a : Word .bare := ⟨⟨2, ![l, l']⟩, nofun⟩
  obtain ⟨w, m, supp, axes⟩ := D.straight a
  let i : Fin 2 := 0
  let j : Fin 2 := 1
  have t : w i < w j := m (by decide : i < j)
  have e :
      frame (RingBounds.origin D a) = (standardCore l (w i)).annularFrame +
        (standardCore l' (w j)).annularFrame := by
    refine FramedRing.wire_two t.ne (supp.trans (Set.ext fun _ => ?_)) (axes i) (axes j)
    exact Fin.exists_fin_two
  obtain ⟨u⟩ := FramedRing.arc (FramedRing.standardCore_pos f (w i))
  obtain ⟨v⟩ := FramedRing.arc (FramedRing.standardCore_pos f' (w j))
  refine feed_route a (FramedRing.separatedRings_smoothFamily u.smoothFamily v.smoothFamily
      ((FramedRing.standardCore_pair l l' t.ne).arc_lt
    (FramedRing.separatedRings_s f f' lt.ne) u v t lt)) ?_ ?_
  · change frame (RingBounds.origin D a) = (u.run 0).annularFrame + (v.run 0).annularFrame
    rwa [u.run_zero, v.run_zero]
  · change ColoredLink x 1 ((u.run 1).annularFrame + (v.run 1).annularFrame)
    rwa [u.run_one, v.run_one]

theorem realizedByCores_two (f : g.Annular) (f' : h.Annular) (ne : g.s ≠ h.s)
    (k : ColoredLink x 1 (g.annularFrame + h.annularFrame)) :
    RealizedByCores (T := T) D 2 x := by
  rcases ne.lt_or_gt with l|l
  · exact realizedByCores_of_lt f f' l k
  rw [add_comm] at k
  exact realizedByCores_of_lt f' f l k

theorem of_totalWidthTwo (R : DenseEmbedding (bareTheory (S.isLocal .bare)) O)
    (t : TotalWidthTwo D) : RingBounds T where
  one _ _ f k :=
    realizeByCores R t (realizedByCores_one f k) (realizedByCores_one f k) rfl
  two _ _ _ f f' n k :=
    ⟨realizeByCores R t realizedByCores_empty (realizedByCores_two f f' n k) rfl,
     realizeByCores R t (realizedByCores_two f f' n k) realizedByCores_empty rfl⟩

end RingBounds
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

/-! ## Derive the two-strand estimate -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open AnnularWords Skein.EnhancedSewing Function OAI.Algebra.Graded.KoszulDuality
  OAI.Algebra.ArcAlgebra JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

variable {R : PhasedCategories} {b : CylinderOps} {S : Skein.SignedDisk.Sectors}
  {D : AnnularModel R b}

private theorem widthTwo_slope_and_ray (w : Annulus.ParallelCores.CoreHomSupport S D)
    (x : AnnularWords.Word .bare) (n : x.n = 1) :
    SlopeAndRay ((SurfaceCategory R .bare D.models.annulus).homComplex
      ((D.model .bare).words.obj x) ((D.model .bare).words.obj x)) where
  slope := w.singleStrandBound x n
  ray u v gu nz gv := by
    have small : Module.finrank ℂ (RepresentationTheory.Algebraic.intertwiner x x) = 1 := by
      rw [RepresentationTheory.Algebraic.finrank_intertwiner_eq x x rfl 1 (by rw [n])]
      rfl
    let a := D.model .bare
    let paint (u : a.words.hom R x x) (g : Morita.Homogeneous 0 u) :
        RepresentationTheory.Algebraic.intertwiner x x :=
      ⟨a.matrices.map u, (RepresentationTheory.Algebraic.mem_intertwiner ..).mpr ((a.range ..).mpr ⟨_, g, rfl⟩)⟩
    have k : paint u gu ≠ 0 :=
      fun z => nz (a.faithful _ gu (congrArg Subtype.val z))
    obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' _ k).mp small (paint v gv)
    refine ⟨c, sub_eq_zero.mp (a.faithful (x := x) (y := x) _ (gv.sub (gu.smul c)) ?_)⟩
    rw [map_sub, map_smul, sub_eq_zero]
    exact congrArg Subtype.val e.symm

lemma equiv_of_readings {X Y : Cochain} {n : ℕ} (a : HochschildComparison S n X)
    (b : HochschildComparison S n Y) :
    HomologyIso X Y := by
  let := hasMultiplicativeFiltration S.formal
  let g := (MatchingBoundary.strip n).onMatches S
  exact (HomologyIso.trans ⟨a.cohomologyMap, a.bij⟩ (g.hochschild_homologyIso a.model)).trans
    (HomologyIso.trans ⟨b.cohomologyMap, b.bij⟩ (g.hochschild_homologyIso b.model)).symm

theorem totalWidthTwo (w : Annulus.ParallelCores.CoreHomSupport S D) :
    TotalWidthTwo (D.model .bare) := by
  intro x y count
  rcases eq_or_ne x.weight y.weight with h|k
  · let z := Word.ofSigns ⟨1, fun _ => true⟩
    obtain ⟨f, bij⟩ := equiv_of_readings ((w.hasHomSupport _ x y).read 1 h count)
      ((w.hasHomSupport _ z z).read 1 rfl rfl)
    exact (widthTwo_slope_and_ray w z rfl).pull f bij.injective
  · have := (w.hasHomSupport _ x y).vacant k
    exact ⟨fun _ u _ nz => (nz (Subsingleton.elim u 0)).elim,
      fun u _ _ nz => (nz (Subsingleton.elim u 0)).elim⟩

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

namespace Sweep.Graph

open Skein.EnhancedSewing AnnularWords Skein.SpatialAlgebra Skein.WeightedTangle
open PosedTrace

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

structure ComparisonData where
  cores : ∀ h, AnnularModelAt Excision.phaseLift.phased Skein.Cylinder.labelOperations models h
  sectors : Skein.SignedDisk.Sectors
  coreHomSupport : Annulus.ParallelCores.CoreHomSupport sectors (⟨models, cores⟩ : AnnularModel Excision.phaseLift.phased Skein.Cylinder.labelOperations)
  coreMotion : Annulus.ParallelCores.PlanarLines.DiskCalibration (Excision.Chamber.chamberPair.isLocal .bare)
  holonomy : Holonomy.SheetEvaluation Excision.cylinderAction.eval_phasedFilm cores
  passageSystem : CrossingTheory Excision.Chamber.reflection
  folds : SideBends.MirrorCompatibleLifts passageSystem.reflection
  sweepData : SweepData passageSystem

namespace ComparisonData
variable (k : ComparisonData)

private lemma totalWidthTwoOf {R : PhasedCategories} {b : CylinderOps} (m : Models)
    (D : ∀ h, AnnularModelAt R b m h) {sectors : Skein.SignedDisk.Sectors}
    (bandwidth : Annulus.ParallelCores.CoreHomSupport sectors (⟨m, D⟩ : AnnularModel R b)) :
    TotalWidthTwo (D .bare) := totalWidthTwo (D := ⟨m, D⟩) (S := sectors) bandwidth

private lemma ringBoundsOf {S : PhasePair} {r : S.Reflection}
    {b : CylinderOps} {O : OrdinaryTheory} {T : TwistedTheory O}
    (D : ∀ h, AnnularModelAt r.diskAction b models h) {sectors : Skein.SignedDisk.Sectors}
    (bandwidth : Annulus.ParallelCores.CoreHomSupport sectors (⟨models, D⟩ :
          AnnularModel r.diskAction b))
    (R : DenseEmbedding (bareTheory (S.isLocal .bare)) O) : RingBounds T :=
  RingBounds.of_totalWidthTwo (r := r) (D := D .bare) R (totalWidthTwoOf models D bandwidth)

lemma ringBounds : RingBounds k.passageSystem.twists :=
  ringBoundsOf (r := Excision.Chamber.reflection) k.cores k.coreHomSupport k.passageSystem.embedding

def movieEvaluation :
    Graph.MovieEvaluation Skein.Khovanov.SignedOperations.ballOperations
      k.passageSystem.ordinary where
  toMovieEvaluation := Transport.cylinderMap Excision.Chamber.cylinderEvaluation k.passageSystem.embedding
  clear := PlanarConcentrationLemmas.clear (Excision.Chamber.chamberPair.isLocal .bare) (PlanarConcentrationLemmas.planarConcentration _ k.coreMotion) (Excision.Chamber.chamberExtension.covered .bare)
    k.passageSystem.embedding

lemma normalized :
    VacuumNormalization.Normalized Excision.phaseLift k.sweepData.bareSweep
      Excision.cylinderAction.eval_phasedFilm :=
  VacuumNormalization.holonomy k.holonomy

lemma respectsEvaluation :
    CompatibleOnVacuum (Z := Excision.Chamber.reflection) (Q :=
        Excision.cylinderAction.eval_phasedFilm) k.passageSystem.embedding
      k.movieEvaluation.toMovieEvaluation Excision.Cylinder.movieEvaluation :=
  fun _ => rfl

abbrev vacuumLaws :
    VacuumComparison k.movieEvaluation.toMovieEvaluation k.sweepData.bareSweep
      k.passageSystem.embedding :=
  vacuumComparison (Z := Excision.Chamber.reflection) (Q := Excision.cylinderAction.eval_phasedFilm)
    (v := Excision.Phase.orbitAndCompression) k.respectsEvaluation k.normalized

lemma vacuumAgreement :
    VacuumNormalization.VacuumAgreement Excision.phaseLift k.sweepData.bareSweep
      Excision.cylinderAction.eval_phasedFilm :=
  agreesOnVacuum_vacuumAgreement (p := k.respectsEvaluation) (s := k.normalized)
    (PairTrace.agreesOnVacuum (B := k.movieEvaluation) k.sweepData.agreesLocally k.vacuumLaws
        k.ringBounds)

def traceComparison :
    PosedTrace.TraceComparison k.sweepData.bareSweep k.passageSystem.expansion
      k.passageSystem.collisions :=
  (PairTrace.traceComparison (B := k.movieEvaluation) k.sweepData.agreesLocally k.vacuumLaws
      k.ringBounds).some

lemma comparisonLaws :
    WidthReduction.Bounded k.sweepData.bareSweep ∧
      WidthReduction.MirrorInvariant k.sweepData.bareSweep (WidthReduction.beta
          (Excision.Chamber.reflection.mirror .bare)) :=
  SideBends.comparisonLaws k.passageSystem.mirror k.folds k.passageSystem.reflectionScalar
    k.passageSystem.crossingPoleOrders
    (fun m _ => ⟨CrossingBounds.crossingCircuit models m⟩) k.traceComparison

theorem graphDescent (H : TorusModel Excision.cylinderAction.eval_phasedFilm (⟨models, k.cores⟩ :
        AnnularModel Excision.phaseLift.phased Skein.Cylinder.labelOperations)) :
    SweepLaws H (k.sweepData.torusSweep Excision.Phase.orbitAndCompression models) where
  bound := WidthReduction.graphDescent_bound (k.sweepData.agreesOnTorus Excision.Phase.orbitAndCompression models)
    k.traceComparison.chart k.comparisonLaws.1
  chart := WidthReduction.graphDescent_chart (k.sweepData.agreesOnTorus Excision.Phase.orbitAndCompression models) k.traceComparison.chart
  turn := WidthReduction.graphDescent_turn (k.sweepData.agreesOnTorus Excision.Phase.orbitAndCompression models)
    k.traceComparison.chart k.comparisonLaws.2
  vac := k.vacuumAgreement.vac (Q := Excision.cylinderAction) H (TorusCollar.hasInterior models) _ (k.sweepData.agreesOnTorus Excision.Phase.orbitAndCompression models)

end ComparisonData

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

/-! Bind `ComparisonData` to our concrete sweep and band data. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

attribute [local instance] Skein.CylinderMovie.hasMovieOperations
  Skein.BallGerm.isotopyAndCompression Skein.BallGerm.ballRealization
  Skein.CylinderReparam.intervalActions
attribute [local irreducible] Excision.Chamber.chamberExtension

namespace Graph

def comparisonData : ComparisonData where
  cores := Annulus.parallelCores.model
  sectors := Skein.SignedDisk.webSectors
  coreHomSupport := Annulus.ParallelCores.coreHomSupport
  coreMotion := Annulus.ParallelCores.PlanarLines.diskCalibration
  holonomy := Annulus.Holonomy.sheetEvaluation
  passageSystem := Passage.system
  folds := fun u => Transport.regularSystem.preservesIntegral u
  sweepData := sweepData

def traceComparison :
    PosedTrace.TraceComparison bareSweep Passage.system.expansion Passage.system.collisions :=
  comparisonData.traceComparison

theorem bounded : WidthReduction.Bounded bareSweep :=
  comparisonData.comparisonLaws.1

end Graph

theorem sweep_graph_descent :
    SweepLaws Annulus.annularHolonomy (cyclicSweep Annulus.parallelCores.models) :=
  Graph.comparisonData.graphDescent Annulus.annularHolonomy

end Sweep

end

end OAI.Geometry.ExoticSphere
