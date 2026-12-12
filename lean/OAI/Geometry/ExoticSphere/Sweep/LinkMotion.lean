import OAI.Geometry.ExoticSphere.Sweep.IntegralTrace
import OAI.Geometry.ExoticSphere.Sweep.LocalSeries
import OAI.Geometry.FramedLink.LinkCharge
import OAI.Geometry.Skein.ColoredLinks

/-!
Prove that a link has a representative in the sweep region and that its local trace is invariant
under motion there.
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

open Skein.FramedCurve
open FramedLink (BasedLoopClass RepresentsLink)

private lemma proper {n : ℕ} {B : OpenManifold n} {s : Set B.X}
    {w : B.X → Frame (Inner M)} (h : CompactFamily B (Inner M) s w) :
    ProperFamily B M s (fun _ => BoundaryFrame (emptyBoundary M)) w := by
  have : T2Space M.bd.X := M.orientedBoundary.hausdorff
  obtain ⟨K, hk, sub⟩ := h.2
  refine ⟨constant_spot _, h.1,
    ⟨_, hk.image M.interiorInclusion_embedding.continuous, fun _ m => image_mono (sub _ m)⟩, ?_⟩
  obtain ⟨a, ha⟩ := M.avoid hk
  refine ⟨a, fun p hp x hx => ?_⟩
  have e : w p (M.body.innerCollar x) = 0 := by
    by_contra ne
    exact (ha _ (sub _ hp ne)).not_ge ((M.interiorDepth_innerCollar _ _).trans_le hx.le)
  rw [emptyTangle_boundaryFrame]
  unfold pullFrame
  rw [e]; rfl

open scoped Classical in
def linkWire (M : Manifold.Collars.CollaredPiece 2) (w : Frame (Inner M)) :
    DecoratedTangle (emptyBoundary M) :=
  if h : CompactFraming (Inner M) w then
    let a := proper (family_const (P := R) univ h)
    unphasedDecoratedTangle _ (ofRegularFrameAt h.frameRegularity
      (a.collar.imp fun _ k => k 0 trivial)
      (a.compact.imp fun _ k => ⟨k.1, k.2 0 trivial⟩))
  else Skein.WeightedTangle.emptyTangle M

lemma linkWire_lays {w : Frame (Inner M)} (h : CompactFraming (Inner M) w) :
    frame (linkWire M w) = w := by
  rw [linkWire, dite_eq_left h]; rfl

lemma linkWire_smoothFamily {w : ℝ → Frame (Inner M)}
    (h : CompactFamily R (Inner M) seg w) :
    DecoratedTanglePlot (fun p : Topology.Prism.interval => linkWire M (w p.val)) := by
  have b : DecoratedTangleFamilyOn R seg (fun p => linkWire M (w p)) :=
    .of_unphased ((proper h).congr (fun _ _ => rfl) (fun _ hp => (linkWire_lays (family_compactFraming h hp)).symm))
  have i : SmoothChangeOn (vec ℝ) R seg seg id :=
    ⟨fun _ h => h, fun _ _ => (smoothAt_of_global contDiff_id.contMDiff _).smoothGermWithin⟩
  exact (b.reparam i).family.plot

def linkTerm (X : Labels) (M : Manifold.Collars.CollaredPiece 2) (w : Frame (Inner M)) :
    ClosedTerm X True (vac M) :=
  weightedTerm X 1 (linkWire M w)

lemma linkTerm_coloredLink (X : Labels) {w : Frame (Inner M)} (h : CompactFraming (Inner M) w) :
    Sweep.ColoredLink (linkTerm X M w) 1 w :=
  Eq.mp (congrArg (Sweep.ColoredLink (linkTerm X M w) 1) (linkWire_lays h))
    (coloredLink_weightedTerm ..)

variable {s : Skein.WeightedTangle.Boundary M}

lemma TraceExists.invariant_under_link_motion {C : Interpretation X} {W : FunctorialAction C}
    {D : Transport W False}
    {a : DecoratedTangle s} {c : AnnularChart U M} (v : TraceExists D (blackSweepRegion X c a))
    {p q : P} (x : ClosedPath X False (fun _ => vacuumStrip U) p q)
    (m : ∀ r, (x.atP r).marks = ∅)
    (u : ∀ r, (x.atP r).profile 0 = 0) :
    sweepTrace D (blackSweepRegion X c a) x.lo = sweepTrace D (blackSweepRegion X c a) x.hi :=
  v.move (x := x) (black_safe_paths a c m u)

variable {A : OrdinaryTheory} {T : TwistedTheory A} (W : CollisionTransport T)

def linkTrace (c : AnnularChart U M) (a : DecoratedTangle s)
    (v : Frame (Inner U.cylinder)) : Endomorphism T a :=
  termTrace W c a (linkTerm T.labels U.cylinder v)

lemma linkTrace_eq (c : AnnularChart U M) (a : DecoratedTangle s)
    {v : Frame (Inner U.cylinder)} (h : CompactFraming (Inner U.cylinder) v)
    {z : ClosedTerm T.labels True (vacuumStrip U)} (k : Sweep.ColoredLink z 1 v) :
    linkTrace W c a v = termTrace W c a z :=
  congrArg (termTrace W c a) ((linkTerm_coloredLink _ h).eq k)

lemma IntegralDuals.linkTrace_moves (o : IntegralDuals T)
    {a : DecoratedTangle s} {c : AnnularChart U M} (e : c.Gap (frame a))
    {w : ℝ → Frame (Inner U.cylinder)}
    (h : CompactFamily R (Inner U.cylinder) seg w) :
    linkTrace W c a (w 0) = linkTrace W c a (w 1) :=
  (o.traceExists W e).invariant_under_link_motion (.reg (P := Topology.Prism.interval) 0 1
      (weightedTerm_smoothFamily T.labels 1 (linkWire_smoothFamily h)))
    (fun _ => rfl) (fun _ => (coloredLink_weightedTerm T.labels 1 _).alone 0 zero_ne_one)

omit [Nonempty U.X] in

lemma exists_coloredLink_centerLoop (k : FramedLink.LinkClassification) (X : Labels) (d : BasedLoopClass U.X) :
    ∃ (z : ClosedTerm X True (vacuumStrip U)), ∃ v,
      Sweep.ColoredLink z 1 v ∧ RepresentsLink U.cylinder.inside v [centerLoop d] :=
  let ⟨_, t⟩ := k.realize (centerLoop d)
  ⟨_, _, linkTerm_coloredLink X t.tidy, t⟩

end Sweep

end

end OAI.Geometry.ExoticSphere
