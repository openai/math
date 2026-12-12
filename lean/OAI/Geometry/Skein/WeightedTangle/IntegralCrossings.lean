import OAI.Geometry.Skein.WeightedTangle.CrossingTheory
import OAI.Geometry.Skein.WeightedTangle.CrossingTransport
import OAI.Geometry.Skein.WeightedTangle.CrossingTriangles

/-!
The integral image and the lifting properties of the central potential specify a regular crossing
theory.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

set_option backward.isDefEq.lazyProjDelta false

open Crossing SpatialAlgebra

variable {A B : OrdinaryTheory}

def CentralPotential.NonzeroAtCrossing (z : CentralPotential A) : Prop :=
  ∀ k : Bool → ℝ, k false ≠ k true →
    z.component (Crossing.crossingSite k standardFraming) (A.tangleObj straight) ≠ 0

structure IntegralImage {G : BareTheory} {R : DenseEmbedding G A} {T : TwistedTheory A}
    (H : LaurentExpansion R T) :
    Prop where
  into {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} (x y : DecoratedTangle s) :
    Injective (fun u : T.integralHom x y => T.localizeHom u)
  start {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Boundary M} {x y : DecoratedTangle s} (u : (G.dg s).cohomHom x y) :
    ∃ v : T.integralHom x y, T.localizeHom v = H.const u

variable {S : PhasePair}

structure RegularCrossingTheory (ρ : S.Reflection) extends ReflectedTheories ρ where
  potential : CentralPotential ordinary
  gradedPotential : CentralPotential graded
  fromModel : potential.FromModel twists.toTwistSystem
  liftCriterion : potential.LiftCriterion twists.toTwistSystem
  gradedLiftCriterion : gradedPotential.LiftCriterion gradedTwists.toTwistSystem
  compatible : potential.Compatible gradedPotential theoryMap
  laurentRetraction : LaurentRetraction twists gradedTwists weightGrading
  regularRescaling (k : ℝ) (h : 0 < k) : RegularRescaling expansion k h
  nonzeroAtCrossing : potential.NonzeroAtCrossing
  integralImage : IntegralImage expansion
  preservesIntegral {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x y : ClosedTerm twists.labels True s} (u : twists.integral.homology x y) :
    ∃ v, twists.localizeHom v = reflection.map (twists.localizeHom u)

variable {ρ : S.Reflection}

def Crossing.ConnectedFramings : Prop :=
  ∀ m n : Framing, ∃ (P : Topology.Prism) (p q : P) (w : P → Framing),
    FramingPlot w ∧ w p = m ∧ w q = n

end

end OAI.Geometry.Skein.WeightedTangle
