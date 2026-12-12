import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams
import OAI.Geometry.Manifold.Collars.CornerMaps

/-!
Partitions into collared pieces provide orientation-preserving maps on interiors and boundary faces.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Cutting
open Set Function Filter _root_.Topology

variable {n : ℕ} {ι : Type}

variable {X : Type} [TopologicalSpace X] {a : OpenManifold n}
variable {A : CollaredManifold X a} {M : CompactPiece n}

def Partition.bodyMap (p : Partition A M) : BodyMap A M.body where
  point := p.point
  edge := p.edge
  inside := p.regular.choose
  localDiffeo := p.localDiffeo
  regular := p.regular.choose_spec.1
  formula := p.regular.choose_spec.2
  collar := p.collar

def BodyMap.partition (p : BodyMap A M.body) : Partition A M where
  point := p.point
  edge := p.edge
  continuous := p.continuous
  localDiffeo := p.localDiffeo
  collar := p.collar
  regular := ⟨_, p.regular, p.formula⟩

def Split.bodyDecomposition (g : Split ι M) : BodyDecomposition ι M.body where
  part i := bodyWithBoundary (g.part i).body
  item i := (g.incl i).bodyMap
  union := g.union

def BodyDecomposition.split (g : BodyDecomposition ι M.body) : Split ι M where
  part := g.compactPiece M
  incl i := (g.item i).partition
  union := g.union
  extendsPart := g.interior

namespace Split
variable (g : Split ι M)

lemma positive_inside (i) :
    Orientation.PreservesOrientation (g.part i).cell.orientation M.cell.orientation
      (g.incl i).bodyMap.inside :=
  (g.incl i).bodyMap.positive_inside (M := g.part i) (N := M) (g.extendsPart i)

lemma positive_edge (i) :
    Orientation.PreservesOrientation (g.part i).outward M.outward (g.incl i).edge :=
  (g.incl i).bodyMap.positive_edge (A := (g.part i).cell.toRegionOver) (B := M.cell.toRegionOver)
    (g.positive_inside i)

end Split

variable {N : CompactPiece 2}

def CylinderDecomposition.bodyDecomposition (p : CylinderDecomposition ι N) :
    BodyDecomposition ι N.body where
  part _ := bodyWithBoundary (Cylinder.manifold TorusGluing.smoothTorus)
  item i := (p.component i).bodyMap
  union := p.union.comp (Equiv.sigmaEquivProd _ _).bijective

end

end OAI.Geometry.Manifold.Collars
