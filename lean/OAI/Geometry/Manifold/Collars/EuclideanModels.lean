import OAI.Geometry.Skein.TangleCategory.Framing

/-!
Euclidean spaces and open disks give oriented local models for collared pieces.
-/

namespace OAI.Geometry.Manifold.Collars

noncomputable section

open Gluing TangentOrientation Cutting TopologicalSpace
open Skein

variable {n : ℕ}

def euclidean (n : ℕ) : OrientedManifold n where
  toOpenManifold := TangleCategory.Euclidean n
  orientation := AtlasOrientation.VectorSpace.constant (TangleCategory.Euclidean n).atlas.dim (TangleCategory.standardOrientation n)
  hausdorff := inferInstanceAs (T2Space (Skein.Euclidean n))
  secondCountable := inferInstanceAs (SecondCountableTopology (Skein.Euclidean n))

def OrientedManifold.part (M : OrientedManifold n) (u : Opens M.X) : OrientedManifold n where
  toOpenManifold := M.toOpenManifold.restrict u
  orientation := AtlasOrientation.pullback (SmoothStructure.localDiffeoAt_inclusion (A := M.atlas) u) (M.atlas.restrict u).dim M.orientation
  hausdorff := inferInstanceAs (T2Space u)
  secondCountable := inferInstanceAs (SecondCountableTopology u)

def openDisk (n : ℕ) : OrientedManifold n :=
  (Collars.euclidean n).part ⟨disk n, (Metric.isOpen_ball (α := Skein.Euclidean n))⟩

abbrev planeDisk := openDisk 2

abbrev planeCylinder := planeDisk.cylinder

abbrev DiskPoint := (disk 2 : Type)

end

end OAI.Geometry.Manifold.Collars
