import OAI.Geometry.Skein.WeightedTangle.BraidRelations
import OAI.Geometry.Skein.WeightedTangle.CircleSplitting
import OAI.Geometry.Skein.WeightedTangle.CrossingArrows
import OAI.Geometry.Skein.WeightedTangle.DiskComparison
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotAction

/-!
The hypotheses for a reflection-symmetric dot action include compatibility with the crossing
relations of the unweighted theory.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

open SpatialAlgebra PortAction

variable {S : PhasePair}

structure SymmetricActionExists (ρ : S.Reflection) : Prop where
  exists_symmetric_dot : ∃ a : StrandDot (S.globalDiagram .bare), a.Symmetric (ρ.mirror .bare) ∧ a.EvaluatesGenerators
  crossingTriangles {A : OrdinaryTheory} (R : DenseEmbedding (bareTheory (S.isLocal .bare)) A) : A.CrossingTriangles
  crossingArrow {A : OrdinaryTheory} (R : DenseEmbedding (bareTheory (S.isLocal .bare)) A) : Nonempty (CrossingArrow A)
  crossingRelations {A : OrdinaryTheory} (R : DenseEmbedding (bareTheory (S.isLocal .bare)) A) : A.CrossingRelations
  twistRelation {A : OrdinaryTheory} (R : DenseEmbedding (bareTheory (S.isLocal .bare)) A) : A.TwistRelation
  circleSplitting {A : OrdinaryTheory} (R : DenseEmbedding (bareTheory (S.isLocal .bare)) A) : A.CircleSplitting

end

end OAI.Geometry.Skein.WeightedTangle
