import OAI.Geometry.Manifold.Gluing.CollarShift

/-!
The restriction of an embedding to the interior collar gives coordinates for cutting inside the
rounded body.
-/

namespace OAI.Geometry.ExoticSphere.CollarCut

open Function Filter Set _root_.Topology TopologicalSpace _root_.Manifold ExoticSphere
  Manifold.Gluing Manifold.Gluing.CollarShift
open scoped ContDiff
noncomputable section

variable {O X : Type} [TopologicalSpace O] [TopologicalSpace X] {K : OpenManifold 3}
  {W : CollaredManifold O K} {B : SmoothStructure X 4} {f : O → X}

structure InteriorEmbedding (W : CollaredManifold O K) (B : SmoothStructure X 4) (f : O → X) :
    Prop where
  isClosedEmbedding : IsClosedEmbedding f
  localDiffeomorph : W.inner.domain.atlas.LocalDiffeo B (f ∘ W.inner.f)

variable (S : InteriorEmbedding W B f)

namespace InteriorEmbedding

def collarParam (x : K.X × OpenUnit) := f (W.collar.inside x)

local notation "strip" => collarParam (f:=f) (W:=W)

variable [Nonempty K.X]

private instance : Nonempty OpenUnit := ⟨⟨1/8, by norm_num, by norm_num⟩⟩

end InteriorEmbedding

end

end OAI.Geometry.ExoticSphere.CollarCut
