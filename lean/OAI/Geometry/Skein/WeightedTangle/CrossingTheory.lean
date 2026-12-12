import OAI.Geometry.Skein.WeightedTangle.BareReflection
import OAI.Geometry.Skein.WeightedTangle.CrossingArrows
import OAI.Geometry.Skein.WeightedTangle.ShiftedSplittings

/-!
A crossing theory combines graded and reflected twists with transport through double points,
prescribed pole orders and shifted splittings.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra
variable {S : PhasePair}

structure GradedTheories (S : PhasePair) where
  ordinary : OrdinaryTheory
  graded : OrdinaryTheory
  embedding : DenseEmbedding (bareTheory (S.isLocal .bare)) ordinary
  theoryMap : TheoryMap graded ordinary
  weightGrading : WeightGrading theoryMap

structure ReflectedTheories (ρ : S.Reflection) extends GradedTheories S where
  twists : TwistedTheory ordinary
  gradedTwists : TwistedTheory graded
  expansion : LaurentExpansion embedding twists
  reflection : ReflectionEquivalence twists
  mirror : reflection.PreservesExpansion expansion (mirrorFlip (S.isLocal .bare) (ρ.mirror .bare))
  enhanced : EnhancedComparison.LiftCompatibility (forgetEnhancement S) expansion
  tensorLifting : TensorLifting twists.toTwistSystem
  tensorLiftingU : TensorLifting gradedTwists.toTwistSystem

structure CrossingTheory (ρ : S.Reflection) extends ReflectedTheories ρ where
  collisions : CollisionTransport twists
  gradedCollisions : CollisionTransport gradedTwists
  retraction : CollisionRetraction collisions gradedCollisions
  rescalingInvariant : RescalingInvariant collisions expansion
  crossingPoleOrders : CrossingPoleOrders twists
  reflectionScalar : ReflectionScalar collisions reflection
  splitsCrossings : SplitsCrossings retraction

end

end OAI.Geometry.Skein.WeightedTangle
