import OAI.Geometry.Skein.WeightedTangle.CentralPotential
import OAI.Geometry.Skein.WeightedTangle.Crossing.Model

/-!
Negative and positive resolutions determine the source and target of a crossing arrow. Pole orders
and reflection scalars constrain its localized transport.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Crossing OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.lazyProjDelta false

variable {X Y : Labels} {k : Bool → ℝ}

/-- The regular crossing term. -/
def Crossing.regularCrossingTerm (X : Labels) (k : Bool → ℝ) (m : Framing) (e : Offset)
    (n : e.val ≠ 0) :
    ClosedTerm X True (Crossing.crossingSite k m) :=
  ClosedTerm.of X (regularCrossing k m e n)

def Crossing.regularPath (X : Labels) (k : Bool → ℝ) {m : P → Framing} {e : P → Offset}
    (hm : FramingPlot m) (he : OffsetPlot e) (n : ∀ p, (e p).val ≠ 0) (p q : P) :
    ClosedPath X True (fun r => Crossing.crossingSite k (m r)) p q :=
  ⟨fun r => regularCrossingTerm X k (m r) (e r) (n r), .of _ (Crossing.crossingSite_plot k hm)
      (coloredCrossing_plot k hm he (fun p => .inr (n p))),
    (regularCrossing _ _ _ (n p)).disjointWeights, (regularCrossing _ _ _ (n q)).disjointWeights⟩

def Crossing.negativeTangle (m : Framing) := underlyingCrossing m minus minus_neg.ne

def Crossing.positiveTangle (m : Framing) := underlyingCrossing m plus plus_pos.ne'

lemma Crossing.negativeTangle_plot {m : P → Framing} (h : FramingPlot m) :
    DecoratedTanglePlot (fun p => negativeTangle (m p)) :=
  underlyingCrossing_plot h (e := fun _ => minus) (PlotVal.const _) _

lemma Crossing.positiveTangle_plot {m : P → Framing} (h : FramingPlot m) :
    DecoratedTanglePlot (fun p => positiveTangle (m p)) :=
  underlyingCrossing_plot h (e := fun _ => plus) (PlotVal.const _) _

/-- Negative-to-positive line with frame monodromy calibration. -/
structure CrossingArrow (A : OrdinaryTheory) where
  arrow (m : Framing) : A.interpretation.homology (ClosedTerm.weightZero A.labels (negativeTangle m)) (ClosedTerm.weightZero A.labels (positiveTangle m))
  grade m : Morita.Homogeneous 0 (arrow m)
  ne m : arrow m ≠ 0
  parallel {P : Topology.Prism} {m : P → Framing} (h : FramingPlot m) (p q : P) :
    A.transport.move (.weightZero A.labels (negativeTangle_plot h) p q) (.weightZero A.labels (positiveTangle_plot h) p q)
      (arrow (m p)) = arrow (m q)

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open Crossing OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
set_option backward.isDefEq.lazyProjDelta false

variable {X : Labels} {k : Bool → ℝ} {A : OrdinaryTheory} {T : TwistedTheory A}

def Crossing.sweep (X : Labels) (h : k false ≠ k true) (m : Framing)
    {e : P → Offset} (he : OffsetPlot e) {p q : P}
    (np : (e p).val ≠ 0) (nq : (e q).val ≠ 0) :
    ClosedPath X False (fun _ => crossingSite k m) p q :=
  ⟨_, .ofColoredTangle _ (SitePlot.const _) (coloredCrossing_plot _ (.const m) he (fun _ => .inl h))
    (fun _ => False.elim), (regularCrossing _ _ _ np).disjointWeights, (regularCrossing _ _ _ nq).disjointWeights⟩

def TwistedTheory.ExactPole (T : TwistedTheory A) {s : WeightedTangle.Site M}
    (x y : ClosedTerm T.labels True s) (n : ℤ) : Prop :=
  ∀ u : T.laurent.homology x y, Morita.Homogeneous 0 u → Morita.IsInvertible u →
    ∃ v, T.Clears n u v ∧ Morita.Homogeneous (Algebra.LaurentSeriesAtInfinity.degreeShift n) v ∧
      T.reduceHom v ≠ 0

/-- Crossing passage poles. -/
def CrossingPoleOrders (T : TwistedTheory A) : Prop :=
  ∀ (k : Bool → ℝ), k false ≠ k true →
    ∀ (m : Framing) (e d : Offset) (n : e.val < 0) (p : 0 < d.val),
      T.ExactPole (regularCrossingTerm T.labels k m e n.ne)
        (regularCrossingTerm T.labels k m d p.ne') 0 ∧
      T.ExactPole (regularCrossingTerm T.labels k m d p.ne')
        (regularCrossingTerm T.labels k m e n.ne) 1

/-- Crossing passage reflection scale. -/
def ReflectionScalar (W : CollisionTransport T) (F : ReflectionEquivalence T) : Prop :=
  ∀ {k : Bool → ℝ} (h : k false ≠ k true), ∃ c : ℂ, c ≠ 0 ∧
    ∀ (m : Framing) {P : Topology.Prism} {e : P → Offset} (he : OffsetPlot e) {p q : P}
      (np : (e p).val < 0) (nq : 0 < (e q).val),
      let x := sweep T.labels h m he np.ne nq.ne'
      F.map (W.transportArrow x) =
        c • W.transportArrow ((F.minus.termMap False).closedPath x).symm

end

end OAI.Geometry.Skein.WeightedTangle
