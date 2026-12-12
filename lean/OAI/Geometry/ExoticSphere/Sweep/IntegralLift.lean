import OAI.Geometry.ExoticSphere.Sweep.GraphMovie
import OAI.Geometry.Skein.WeightedTangle.CollisionTransport
import OAI.Geometry.Skein.WeightedTangle.Movies

/-!
Lift a segment value in an ordinary movie to an integral value by the lower degree bound for planar
morphisms.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
  Skein.FramedInsertion Skein.FramedInsertion.DiskCylinders

open Skein.CylinderMovie

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

variable {M N : Manifold.Collars.CollaredPiece 2} {s : UnitWeightSite M} {t : UnitWeightSite N}
local notation "I" => Topology.Prism.interval
variable {O : OrdinaryTheory} {x y z : s.label}

section
variable {X Y : Labels} {g : Prop} {P : Topology.Prism}

def PlanarConcentration (O : OrdinaryTheory) :=
  ∀ {M : Manifold.Collars.CollaredPiece 2} {a : WeightedTangle.Boundary M}
    {x y : DecoratedTangle a}, PlanarPair x y →
    ∀ d : Degree, d.1 < 0 →
    VanishesIn (O.interpretation.category (Site.weightZero a ⟨x⟩)).underlying
      (O.interpretation.eval (ClosedTerm.weightZero O.labels x)) (O.interpretation.eval
          (ClosedTerm.weightZero O.labels y)) d

structure MovieEvaluation [HasMovieOperations] (K : BallOperations)
    (O : OrdinaryTheory) extends WeightedTangle.MovieEvaluation K O where
  clear : PlanarConcentration O

namespace UnitWeightSite

variable (s)

abbrev ofWire (X : Labels) (x : s.label) : ClosedTerm X g s.site :=
  ClosedTerm.of X (s.withWeightOne x)

lemma sitePlot_const_site (s : UnitWeightSite M) : SitePlot (fun _ : P => s.site) :=
  .const _

def track (X : Labels) {x : P → s.label} (h : DecoratedTanglePlot x) (p q : P) :
    ClosedPath X g (fun _ => s.site) p q :=
  TermPath.reg p q (TermPlot.of X s.sitePlot_const_site
    (RegularTanglePlot.withWeight (s := fun _ => s.site) (fun _ => s.mono_site) h))

abbrev liftObjectPath (X : Labels) {x y : s.label} (j : ObjectPath x y) :
    ClosedPath X g (fun _ : I => s.site) 0 1 :=
  s.track X (objectPath_plot j) 0 1

lemma forgetWeights_peal (k : ForgetfulLabels X Y) (x : s.label) :
    k.closedTerm (s.ofWire X x) = ClosedTerm.weightZero Y x := by
  refine (ForgetfulLabels.of k (s.withWeightOne x)).trans ?_
  change ClosedTerm.weightZero Y (g := True) (RegularTangle.withWeight s.mono_site x).all = _
  rw [RegularTangle.all_withWeight]

lemma forgetWeights_track (k : ForgetfulLabels X Y) {x : P → s.label}
    (h : DecoratedTanglePlot x) (p q : P) :
    k.termMap.closedPath (s.track X h p q) =
      ClosedPath.weightZero Y h p q :=
  TermPath.ext (funext fun r => s.forgetWeights_peal k (x r))

lemma forgetWeights_liftObjectPath (k : ForgetfulLabels X Y) {x y : s.label}
    (j : ObjectPath x y) :
    k.termMap.closedPath (s.liftObjectPath X j) = ClosedPath.ofIsotopy Y j :=
  s.forgetWeights_track k (objectPath_plot j) 0 1

end UnitWeightSite

lemma PlanarPair.concentration_of_planarPair (h : PlanarPair x y) (c : PlanarConcentration O)
    (T : TwistedTheory O) :
    T.NoNegativeDegrees (s.ofWire T.labels x) (s.ofWire T.labels y) := by
  intro d hd
  unfold TwistSystem.vanishes
  erw [s.forgetWeights_peal, s.forgetWeights_peal]
  exact c h d hd

section
variable [HasMovieOperations] {K : BallOperations} (B : Graph.MovieEvaluation K O)
  (T : TwistedTheory O)

structure IntegralLift (a : Movie K x y) (u : Arrow T.integral s.site) : Prop where
  route : u.Route (s.ofWire T.labels x) (s.ofWire T.labels y)
  homDegreeZero : u.HorizontalDegreeZero
  reduce_eq : T.reducedArrow u = B.evaluate a

namespace IntegralLift

open Skein.BallGerm in
lemma possible (a : Movie K x y) (nil : a.val.labeledGerms = []) (h : PlanarPair x y) :
    ∃ u, IntegralLift B T (s := s) a u := by
  have f : (CylinderMovie.degree a).1 = 0 := by simp [CylinderMovie.degree,boundaryShift,GermDiagram.degree,nil]
  have r : (B.evaluate a).Route
      (T.forgetfulLabels.closedTerm (s.ofWire T.labels x)) (T.forgetfulLabels.closedTerm (s.ofWire T.labels y)) := by
    erw [s.forgetWeights_peal, s.forgetWeights_peal]
    exact B.route a
  obtain ⟨u, g, k, e⟩ :=
    (h.concentration_of_planarPair B.clear T).lift r ⟨CylinderMovie.degree a, f, B.grade a⟩
  exact ⟨u, g, k, e⟩

lemma trace (j : ObjectPath x y) :
    IntegralLift B T (j.trace K) ((T.transport false).transportId (s.liftObjectPath T.labels j)) := by
  refine ⟨⟨?_, ?_⟩, Arrow.horizontalDegreeZero_run .., ?_⟩
  · exact congrArg (s.ofWire T.labels) j.start
  · exact congrArg (s.ofWire T.labels) j.finish
  · rw [T.reducedArrow_run, B.trace]
    erw [s.forgetWeights_liftObjectPath]

variable {B T} {a : Movie K x y} {u v : Arrow T.integral s.site}

lemma unique (b : IntegralLift B T a u) (c : IntegralLift B T a v) (h : PlanarPair x y) :
    u = v :=
  (h.concentration_of_planarPair B.clear T).reflect b.route c.route b.homDegreeZero c.homDegreeZero
    (b.reduce_eq.trans c.reduce_eq.symm)

lemma replays (b : IntegralLift B T a u) {a' : Movie K x y} (r : Isotopic a a') :
    IntegralLift B T a' u :=
  ⟨b.route, b.homDegreeZero, b.reduce_eq.trans (B.replays r)⟩

lemma splice (b : IntegralLift B T a u) {r : Movie K y z} (c : IntegralLift B T r v) :
    IntegralLift B T (CylinderMovie.splice r a) (v * u) := by
  refine ⟨c.route.mul b.route, c.homDegreeZero.mul b.homDegreeZero, ?_⟩
  rw [T.reducedArrow_mul (c.route.join b.route), b.reduce_eq, c.reduce_eq, B.splice]

lemma of_traceMovie (B : Graph.MovieEvaluation K O) (T : TwistedTheory O)
    (j : ObjectPath x y) (h : ConstantNearEnds j.curve) :
    IntegralLift B T (j.traceMovie K h) ((T.transport false).transportId (s.liftObjectPath T.labels j)) :=
  (trace B T j).replays (run_trace K j h).symm

lemma whisker {x y : ℝ → s.label} {a : ∀ t, Movie K (x t) (y t)}
    (w : PictureFamily R unitIntervalSet a)
    (b : IntegralLift B T (a 0) u) (c : IntegralLift B T (a 1) v)
    (g : PlanarPair (x 0) (y 1)) :
    (T.transport false).transportId (s.liftObjectPath T.labels w.endPath) * u =
      v * (T.transport false).transportId (s.liftObjectPath T.labels w.startPath) :=
  ((b.splice (trace B T w.endPath)).replays w.whisker).unique
    ((trace B T w.startPath).splice c) g

end IntegralLift
end

namespace MonoMountedWindow

variable {v : MountedWindow s t.site} (m : MonoMountedWindow v)

abbrev pureDiagram (X : Labels) (m : MonoMountedWindow v) : Context X g s.site t.site :=
  Term.pure X m.monochromeFan

lemma pureDiagram_fill (X : Labels) (x) :
    (m.pureDiagram X (g := g)).fill (s.ofWire X x) =
      t.ofWire X (applyUnary v.op x) := by
  refine (Term.plug_of m.monochromeFan (fun _ => s.withWeightOne x)).trans ?_
  erw [m.filled]

lemma reduce_pureDiagram (k : ForgetfulLabels X Y) :
    k.term (m.pureDiagram X) = weightZeroContext Y v.op m.monochromeFan.nondegenerateInputs
      s.site.viable_sig t.site.viable_sig := by
  refine (ForgetfulLabels.pure k m.monochromeFan).trans ?_
  unfold RegularOp.forgetWeights
  erw [m.pack]

end MonoMountedWindow

structure PlacementPath {F G : Unary s.site.boundary t.site.boundary}
    (v : I → MountedWindow s t.site) (r : OperationPath F G) : Prop where
  mono (p) : MonoMountedWindow (v p)
  smoothFamily : AdmissibleOpPlot (MountedWindow.f ∘ v)
  path (p) : (v p).op = r.curve p.val

namespace PlacementPath

variable {F G : Unary s.site.boundary t.site.boundary}
    {v : I → MountedWindow s t.site} {r : OperationPath F G} (h : PlacementPath v r)

def operationPath (X : Labels) :
    MovingContext X True (fun _ => s.site) (fun _ : I => t.site) 0 1 :=
  TermPath.reg 0 1 (TermPlot.pure X (A := fun p => (h.mono p).monochromeFan) h.smoothFamily)

include h

lemma low : (v 0).op = F := (h.path 0).trans r.start

lemma high : (v 1).op = G := (h.path 1).trans r.finish

lemma big : NondegenerateInput M N := (h.mono 0).monochromeFan.nondegenerateInputs

lemma forgetWeights_operationPath (k : ForgetfulLabels X Y) :
    k.movingContext (h.operationPath X) =
      MovingContext.placementPath Y r h.big s.site.viable_sig t.site.viable_sig := by
  refine TermPath.ext (funext fun p => ?_)
  rw [MovingContext.placementPath_atP, ← h.path p]
  exact (h.mono p).reduce_pureDiagram k

lemma deploy [HasMovieOperations] {K : BallOperations} {B : Graph.MovieEvaluation K O}
    {T : TwistedTheory O}
    {a : Movie K x y} {u : Arrow T.integral s.site}
    (b : IntegralLift B T a u) (hr : ConstantNearEnds r.curve) :
    IntegralLift B T (s := t) (placeAlong r hr a) ((T.transport false).carry
        (h.operationPath T.labels) u) := by
  refine ⟨?_, b.homDegreeZero.carry .., ?_⟩
  · rw [← congrArg (applyUnary · x) h.low, ← congrArg (applyUnary · y) h.high,
      ← (h.mono 0).pureDiagram_fill, ← (h.mono 1).pureDiagram_fill]
    exact b.route.carry ..
  rw [T.reducedArrow_carry, h.forgetWeights_operationPath, b.reduce_eq,
      B.eval_movingInsertion r hr h.big]

end PlacementPath

end

variable {Y : Manifold.Collars.OrientedManifold 2} {b : MarkedSurface Y}
  {g : FramedInsertion.Graph Y.toOpenManifold}
    {l m r : OpenUnit} {v : OpenUnit → MountedWindow s b.cylinderSite}

lemma GraphSlab.wide_operationFamily (h : GraphSlab g l r v) :
    InsertionFamilyOn openUnitInterval (Icc l r) (operationFamily v) :=
  h.wide 1

abbrev affineTime (l r : OpenUnit) (q : I) := clipTime l r q.val

lemma affineTime_change (le : l ≤ r) :
    SmoothChangeOn (vec ℝ) openUnitInterval unitIntervalSet (Icc l r) (clipTime l r) :=
  (clipTime_change le).comp intervalChange

lemma affineTime_mem (le : l ≤ r) (q : I) : affineTime l r q ∈ Icc l r :=
  (affineTime_change le).maps q.prop

lemma affineTime_zero (l r) : affineTime l r 0 = l := clipTime_zero l r

lemma affineTime_one (l r) : affineTime l r 1 = r := clipTime_one l r

lemma InnerFamily.localizeScale {k : OpenUnit → MountedWindow s t.site}
    (d : InnerFamily openUnitInterval (Icc l r) k) (le : l ≤ r) :
    PlacementPath (k ∘ affineTime l r) (restrictPath le d.wide) where
  mono q := d.mono _ (affineTime_mem le q)
  smoothFamily := d.plot (affineTime_change le)
  path _ := rfl

variable [CompactSpace Y.X] [HasMovieOperations] {K : BallOperations}

open Skein.BallGerm in
lemma GraphSlab.cleave (h : GraphSlab g l r v)
    {a : Movie K x y} {c : Movie K y z} {d : Movie K x z}
    (pa : RealizesMovie g l m v a) (pc : RealizesMovie g m r v c) (pd : RealizesMovie g l r v d) :
    Isotopic d (splice c a) := by
  obtain ⟨w, hm, e⟩ := (h.view K).cleave pd pa pc
  have pins : (splice c a).val.labeledGerms = [] := by
    simp only [(splice_spec _ _).pins, pa.nil, pc.nil,
      List.map_nil, List.append_nil]
  have eq : w.val.labeledGerms = (splice c a).val.labeledGerms := by
    have k := e.2.perm
    rw [pins] at k ⊢
    simpa using k
  have eq' : w.val = (splice c a).val := GermDiagram.ext e.1 eq
  rw [eq'] at hm
  exact hm

variable (B : Graph.MovieEvaluation K O) (T : TwistedTheory O)

def MountedLift (g : FramedInsertion.Graph Y.toOpenManifold) (l r : OpenUnit)
    (v : OpenUnit → MountedWindow s b.cylinderSite)
    (u : Arrow T.integral s.site) : Prop :=
  ∃ (x y : s.label) (a : Movie K x y), RealizesMovie g l r v a ∧ IntegralLift B T a u

lemma MountedLift.exists (h : StationarySlab g l r v)
    (le : l ≤ r) (cl : RegularTime g l) (cr : RegularTime g r) :
    ∃ u, MountedLift B T g l r v u := by
  obtain ⟨x, y, a, p⟩ := h.graphSlab.realizesMovie K le cl cr
  obtain ⟨u, c⟩ := IntegralLift.possible B T a p.nil (h.planarPair p)
  exact ⟨u, x, y, a, p, c⟩

variable {B T} {u w : Arrow T.integral s.site}

namespace MountedLift

lemma integralLift (hLift : MountedLift B T g l r v u) (h : GraphSlab g l r v)
    {a : Movie K x y} (p : RealizesMovie g l r v a) : IntegralLift B T a u := by
  obtain ⟨x', y', a', p', c⟩ := hLift
  obtain rfl : x = x' := p.left.unique p'.left
  obtain rfl : y = y' := p.right.unique p'.right
  obtain rfl : a = a' := p.unique p' h.wide_operationFamily
  exact c

lemma unique (hLift : MountedLift B T g l r v u) (other : MountedLift B T g l r v w)
    (h : StationarySlab g l r v) : u = w := by
  obtain ⟨_, _, _, p, c⟩ := hLift
  exact c.unique (other.integralLift h.graphSlab p) (h.planarPair p)

lemma le (hLift : MountedLift B T g l r v u) : l ≤ r := by
  obtain ⟨_, _, _, p, _⟩ := hLift
  exact p.le

lemma join (p : MountedLift B T g l m v u) (q : MountedLift B T g m r v w) :
    w.src = u.tgt := by
  obtain ⟨_, _, _, a, d⟩ := p
  obtain ⟨_, _, _, b', e⟩ := q
  obtain rfl := a.right.unique b'.left
  exact e.route.join d.route

lemma mul (p : MountedLift B T g l m v u) (q : MountedLift B T g m r v w)
    (h : GraphSlab g l r v) : MountedLift B T g l r v (w * u) := by
  obtain ⟨_, _, _, pa, ca⟩ := p
  obtain ⟨_, _, _, pb, cb⟩ := q
  obtain rfl := pa.right.unique pb.left
  obtain ⟨_, pd⟩ := (h.view K).carriesOn pa.low pb.high (pa.le.trans pb.le)
    pa.start pb.finish
  exact ⟨_, _, _, pd, (ca.splice cb).replays (h.cleave pa pb pd).symm⟩

lemma widen {k : OpenUnit → MountedWindow s t.site} {v' : OpenUnit → MountedWindow t b.cylinderSite}
    (p : MountedLift B T g l r v u) (h : GraphSlab g l r v')
    (d : InnerFamily openUnitInterval (Icc l r) k)
    (lined : NestedFamilies (Icc l r) v' k v) :
    MountedLift B T g l r v' ((T.transport false).carry ((d.localizeScale p.le).operationPath
          T.labels) u) := by
  obtain ⟨_, _, _, pa, ca⟩ := p
  exact ⟨_, _, _, pa.widen d.wide h.wide_operationFamily lined.nest_slot,
    (d.localizeScale pa.le).deploy ca (restrictPath_constantNearEnds ..)⟩

end MountedLift

end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
