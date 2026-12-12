import OAI.Geometry.ExoticSphere.Sweep.RingBounds
import OAI.Geometry.Skein.SweepTrace
import OAI.Geometry.Skein.WeightedTangle.DiskComparison

/-!
Express the sweep of a torus ring in either orientation as a series of endomorphisms of the through
wire.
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

namespace PosedTrace
open FramedRing (tor)
open Skein.SpatialAlgebra Skein.SweepTrace
open Skein.CylinderMovie (applyUnary)

section
variable {I : Type} {A : Morita.IndexedCategory I} {i j : I}

/-- Ring version of `Morita.castEnd`. -/
def castEnd (e : i = j) : Morita.CohomologyEnd A i →ₐ[ℂ] Morita.CohomologyEnd A j := by
  subst j
  exact AlgHom.id ℂ _

lemma castEnd_apply (e : i = j) (x : Morita.CohomologyEnd A i) :
    (castEnd e x).val = Morita.castEnd e x.val := by
  subst j
  rfl

lemma castEnd_graded (e : i = j) {d} {x : Morita.CohomologyEnd A i}
    (h : Morita.Homogeneous d x.val) :
    Morita.Homogeneous d (castEnd e x).val := by
  subst j
  exact h

end

abbrev throughWireEnd (S : PhasePair) (p : Configuration tor) :=
  Morita.CohomologyEnd (actual (S.globalDiagram .bare) (edge p).signature) (throughWire p)

abbrev throughSite (p : Configuration tor) : Site :=
  ⟨tor.cylinder, p.ends p⟩

lemma through_eq (p : Configuration tor) :
    unphasedDecoratedTangle (unphased (throughSite p)) (throughWire p).tangle = throughWire p :=
  DecoratedTangle.unphased_ext rfl

def toThroughEnd (S : PhasePair) (p : Configuration tor) :
    Morita.CohomologyEnd (S.places.C (throughSite p)) (throughWire p).tangle →ₐ[ℂ] throughWireEnd S
      p :=
  castEnd (A := actual (S.globalDiagram .bare) (edge p).signature) (through_eq p)

lemma toThroughEnd_cls {S : PhasePair} {p : Configuration tor} (x) :
    (toThroughEnd S p x).val =
      Morita.castEnd (A := actual (S.globalDiagram .bare) (edge p).signature)
        (through_eq p) x.val :=
  castEnd_apply (A := actual (S.globalDiagram .bare) (edge p).signature) (through_eq p) _

lemma toThroughEnd_graded {S : PhasePair} {p : Configuration tor}
    {x : Morita.CohomologyEnd (S.places.C (throughSite p)) (throughWire p).tangle}
    {d} (h : Morita.Homogeneous d x.val) : Morita.Homogeneous d (toThroughEnd S p x).val :=
  castEnd_graded (A := actual (S.globalDiagram .bare) (edge p).signature) (through_eq p) (x := x) h

variable {S : PhasePair} (F : SweepTrace.Sweep S.places)

abbrev orientedCoreLoop (hand : Bool) :=
  if hand then generator else generator.symm

def theta (p : Configuration tor) (hand : Bool) :
    Algebra.LaurentSeriesAtInfinity (throughWireEnd S p) :=
  Algebra.LaurentSeriesAtInfinity.mapAlg (toThroughEnd S p)
    (F.trace (torusEmbedding AnnularWords.models _) (throughWire p).tangle (orientedCoreLoop hand))

lemma theta_graded (p : Configuration tor) (hand : Bool) (i) :
    Morita.Homogeneous (Morita.denominatorDegree i) (theta F p hand i).val :=
  toThroughEnd_graded (F.homogeneous ..)

lemma theta_comm (p : Configuration tor) (a b : Bool) (i j) :
    Commute (theta F p a i) (theta F p b j) :=
  (F.comm (torusEmbedding AnnularWords.models _) (throughWire p).tangle (orientedCoreLoop a)
      (orientedCoreLoop b) i j).map (toThroughEnd S p)

/-- The product of the two sweeps. -/
def pairedSeries (p : Configuration tor) : Algebra.LaurentSeriesAtInfinity (throughWireEnd S p) :=
  theta F p true * theta F p false

lemma pairedSeries_eq (p : Configuration tor) :
    pairedSeries F p = Algebra.LaurentSeriesAtInfinity.mapAlg (toThroughEnd S p)
      (F.torusTrace AnnularWords.models _ (throughWire p).tangle) :=
  (map_mul _ _ _).symm

lemma pairedSeries_apply (p : Configuration tor) (i : ℤ) :
    (pairedSeries F p i).val =
      Morita.castEnd (A := actual (S.globalDiagram .bare) (edge p).signature) (through_eq p)
        (F.torusTrace AnnularWords.models _ (throughWire p).tangle i).val := by
  rw [pairedSeries_eq]
  exact toThroughEnd_cls _

/-- Ring push for a unary chart. -/
def port (S : PhasePair) {p q : Configuration tor}
    (P : PhasedTangle.Unary (edge p).signature (edge q).signature)
    (h : applyUnary P (throughWire p) = throughWire q) :
    throughWireEnd S p →ₐ[ℂ] throughWireEnd S q :=
  (castEnd (A := actual (S.globalDiagram .bare) (edge q).signature) h).comp
    (((bareTheory (S.isLocal .bare)).unary P).onEnd (throughWire p))

lemma port_h {p q : Configuration tor}
    (P : PhasedTangle.Unary (edge p).signature (edge q).signature)
      (h : applyUnary P (throughWire p) = throughWire q)
    (x : throughWireEnd S p) :
    (port S P h x).val =
      Morita.castEnd (A := actual (S.globalDiagram .bare) (edge q).signature) h
        (((bareTheory (S.isLocal .bare)).unary P).mapCohomology x.val) :=
  castEnd_apply (A := actual (S.globalDiagram .bare) (edge q).signature) h _

lemma port_apply {p q : Configuration tor}
    (P : PhasedTangle.Unary (edge p).signature (edge q).signature)
      (h : applyUnary P (throughWire p) = throughWire q)
    (x : throughWireEnd S p) :
    (port S P h x).val =
      Morita.castEnd (A := actual (S.globalDiagram .bare) (edge q).signature) h
        (mapH ((push (S.globalDiagram .bare) P).map (throughWire p) (throughWire p)) x.val) := by
  rw [port_h]
  exact congrArg _ (Morita.toQuasiFunctor_cohomology (CategoryTheory.DG.toFun
        (push (S.globalDiagram .bare) P)) _ _ _)

def Chart : Prop :=
  ∀ {p q : Configuration tor} (P : PhasedTangle.Unary (edge p).signature (edge q).signature)
      (h : applyUnary P (throughWire p) = throughWire q)
      (f : tor.X → tor.X) (g : Band → Band)
      (_ : (P.placements ()).f = Prod.map f g) (_ : Bijective (P.placements ()).f)
      (hand : Bool) (i : ℤ),
    port S P h (theta F p hand i) = theta F q (switch g hand) i

lemma Chart.port_pairedSeries {F : SweepTrace.Sweep S.places} (c : Chart F)
    {p q : Configuration tor} (P : PhasedTangle.Unary (edge p).signature (edge q).signature)
    (h : applyUnary P (throughWire p) = throughWire q)
    (f : tor.X → tor.X) (g : Band → Band)
    (shape : (P.placements ()).f = Prod.map f g) (bij : Bijective (P.placements ()).f)
    (i : ℤ) :
    port S P h (pairedSeries F p i) = pairedSeries F q i := by
  have tv (a : Bool) :
      Algebra.LaurentSeriesAtInfinity.mapAlg (port S P h) (theta F p a) = theta F q (switch g a) :=
    Algebra.LaurentSeriesAtInfinity.ext (c P h f g shape bij a)
  have e :
      Algebra.LaurentSeriesAtInfinity.mapAlg (port S P h) (pairedSeries F p) =
        pairedSeries F q := by
    rw [pairedSeries, pairedSeries, map_mul, tv, tv]
    unfold switch
    dsimp only
    split_ifs
    · rfl
    · exact Algebra.LaurentSeriesAtInfinity.commute (theta_comm F q false true)
  exact congrArg (fun s : Algebra.LaurentSeriesAtInfinity (throughWireEnd S q) => s i) e

variable {O : OrdinaryTheory} {T : TwistedTheory O}
  {R : DenseEmbedding (bareTheory (S.isLocal .bare)) O}

structure TraceComparison (H : LaurentExpansion R T) (W : CollisionTransport T) where
  fn : TorusEndFamily T
  realizesTrace : RealizesTrace W fn
  coeff_eq p hand i : H.expand (fn p hand) i = (theta F p hand i).val

theorem expansion_adjust (H : LaurentExpansion R T)
    {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s}
    (h : x = y) {u : T.laurentHom x x} {v : T.laurentHom y y}
    (eq : T.arrow _ _ u = T.arrow _ _ v) (i : ℤ) :
    Morita.castEnd (A := actual (S.globalDiagram .bare) s) h (H.expand u i) = H.expand v i := by
  subst y
  cases (T.laurent.arrow_injective _ _ eq)
  rfl

theorem TraceComparison.chart {F : SweepTrace.Sweep S.places} {H : LaurentExpansion R T}
    {W : CollisionTransport T}
    (t : TraceComparison F H W) : Chart F := by
  intro p q P h f g map bij hand i
  have big : NondegenerateInputs (fun _ : Unit => tor.cylinder) tor.cylinder :=
    fun _ => Or.inl ⟨((1, 1), 0)⟩
  obtain ⟨v, e, r⟩ := H.push P big (t.fn p hand)
  rw [t.realizesTrace.chart P big h f g map bij] at e
  have l := expansion_adjust H h e.symm i
  rw [r, t.coeff_eq, t.coeff_eq] at l
  exact show (port S P h (theta F p hand i)).val = _
    from (port_h P h _).trans l

end PosedTrace
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace Sweep.Graph
open Manifold.Gluing _root_.Topology Filter Set Function
open scoped _root_.Manifold ContDiff
open Skein Skein.TangleCategory Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open FramedRing (ann tor)
open PosedTrace

namespace WidthReduction

open Skein.SpatialAlgebra Skein.SweepTrace

variable [CylinderReparam.IntervalOperations]

abbrev width (p : Configuration tor) : ℕ := p.sites.card

/-- Lower-factor test on modules at bare feet. -/
def KillsLowerWidth (p : Configuration tor) {A : Morita.IndexedCategory
      (DecoratedTangle (edge p).signature)} (N : Morita.RightModule A) :
    Prop :=
  ∀ (q : Configuration tor), WidthReduction.width q < WidthReduction.width p →
    ∀ (x : DecoratedTangle (Cylinder.Boundary.bare p q).signature)
      (y : DecoratedTangle (Cylinder.Boundary.bare q p).signature),
      Subsingleton (N.cohomology () (CylinderReparam.concat x y rfl .half))

/-- Empty or canonical positive even feet. -/
inductive StandardFeet : Configuration tor → Prop
  | vac : StandardFeet (emptyConfig tor)
  | pos (m : ℕ) [CrossingBounds.EvenSize m] : StandardFeet (CrossingBounds.feet AnnularWords.models m)

variable {S : PhasePair} (F : SweepTrace.Sweep S.places)

abbrev raw (S : PhasePair) (p : Configuration tor) :
    Morita.IndexedCategory (DecoratedTangle (edge p).signature) :=
  actual (S.globalDiagram .bare) _

/-- Pole bound input. -/
def Bounded : Prop :=
  ∀ p : Configuration tor, StandardFeet p → (theta F p true).Bound ((WidthReduction.width p : ℤ)/2)

/-- Reflection projective relation input, parametrized by the rotation of endomorphisms. -/
def MirrorInvariant (rev : ∀ p, throughWireEnd S p → throughWireEnd S p) : Prop :=
  ∀ p : Configuration tor, StandardFeet p →
    ∃ c : ℂ, ∀ i, rev p (theta F p true i) = c • theta F p true i

def LeadingCoeffBijective : Prop :=
  ∀ p : Configuration tor, StandardFeet p → 0 < WidthReduction.width p →
    ∀ N : Morita.RightModule (raw S p), KillsLowerWidth p N →
      Bijective (N.rightEndAction () (theta F p true ((WidthReduction.width p : ℤ)/2)).val)

def BareLeadingCoeffBijective : Prop :=
  ∀ d : MarkedTorus AnnularWords.models, 0 < WidthReduction.width d.points →
    ∀ N : Morita.RightModule (raw S d.points), KillsLowerWidth d.points N →
      Bijective (N.rightEndAction () (pairedSeries F d.points (WidthReduction.width d.points)).val)

end WidthReduction
end Sweep.Graph

end

end OAI.Geometry.ExoticSphere
