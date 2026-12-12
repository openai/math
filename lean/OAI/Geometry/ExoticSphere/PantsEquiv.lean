import OAI.Geometry.ExoticSphere.Lattice.AttachingRegions

/-!
Permutations of cuffs, changes of sign and fiber twists identify the marked circle products used in
the handle attachments.
-/

/-!
## Bar attachments along given product pants seams

Solve the height coboundaries really by using smooth maps on the sphere collars.
-/

namespace OAI.Geometry.ExoticSphere.Bars.PantsEquiv

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CollarWidth Manifold.Surface.Squaring Lattice.DoubleCover Manifold.TorusGluing
  Lattice.HorizontalFace Lattice.CircleProduct Lattice.FaceDecomposition
  Manifold.Surface.PolarCoordinates
open Lattice.AttachingRegions (shearCharts)
open scoped ContDiff
noncomputable section
variable (P Q : Manifold.Surface.DiskFamily smoothStructure (Fin 3)) (σ β : Bool)
  (r : Equiv.Perm (Fin 3))
open Manifold.Surface.Pants

def signMatrix (σ β : Bool) : TorusMatrix :=
  if σ then (if β then 1 else TorusMatrix.invertSecond) else
    (if β then TorusMatrix.invertFirst else TorusMatrix.invertBoth)

lemma signMatrix_apply (v u : Circle) :
    (signMatrix σ β).act (v, u) = (orientedEquiv σ v, orientedEquiv β u) := by
  cases σ <;> cases β <;> simp [signMatrix, TorusMatrix.act, TorusMatrix.invertSecond, TorusMatrix.invertFirst, TorusMatrix.invertBoth]

def boundaryMap := ChartExtension.CollarMatching.boundaryEquiv r fun _ => Pants.orientationMap β

lemma boundaryMap_apply (j) (u : Circle) :
    PantsEquiv.boundaryMap β r (j, u) = (r j, orientedEquiv β u) := by
  cases β; exact Prod.ext rfl (conjugation_on_circle _); rfl

variable (L : HolomorphicCharts P) (R : HolomorphicCharts Q)

def baseHomeomorph := (Pants.exists_collared_equiv L R (Equiv.refl _) r β).choose

lemma preservesCollar :
    P.collaredSurface.PreservesCollar Q.collaredSurface (PantsEquiv.boundaryMap β r)
      (baseHomeomorph P Q β r L R) :=
  (Pants.exists_collared_equiv L R (Equiv.refl _) r β).choose_spec

def productEquiv :
    MarkedEquiv (CircleProduct.body P) (CircleProduct.parametrization 3) (CircleProduct.body Q)
      (CircleProduct.parametrization 3) := by
  let A : ComponentMap (Fin 3) (Fin 3) := ⟨r, fun _ => signMatrix σ β⟩
  refine ⟨_, _, A, (preservesCollar P Q β r L R).prodLeft
      (show smoothCircle.atlas.Diffeo smoothCircle.atlas from orientedEquiv σ), ⟨?_⟩⟩
  rintro i ⟨v, u⟩; change (orientedEquiv σ v, PantsEquiv.boundaryMap β r (i, u)) = (CircleProduct.parametrization 3).chart (r i) ((signMatrix σ β).act (v, u)); erw [signMatrix_apply]; exact Prod.ext rfl (boundaryMap_apply ..)

variable (x : Fin 3 → ℤ)

def phase (h : ∑ i, x i = 0) := (BoundaryDegree.exists_realizes_of_sum_eq_zero L x h).choose

lemma phase_spec (h : ∑ i, x i = 0) : BoundaryDegree.Realizes P x (phase P L x h) :=
  (BoundaryDegree.exists_realizes_of_sum_eq_zero L x h).choose_spec

def twist (h : ∑ i, x i = 0) :
    MarkedEquiv (CircleProduct.body P) (CircleProduct.parametrization 3) (CircleProduct.body P)
      (CircleProduct.parametrization 3) := by
  refine ⟨_, _, ⟨id, fun i => TorusMatrix.shear (x i)⟩,
      (phase_spec P L x h).rotation_preservesCollar, ⟨?_⟩⟩
  rintro i ⟨u, v⟩; exact congrArg ((CircleProduct.parametrization 3).chart i) (TorusMatrix.shear_act (x i) u v).symm

def twistedEquiv (h : ∑ i, x i = 0) :
    MarkedEquiv (CircleProduct.body P) (CircleProduct.parametrization 3) (CircleProduct.body Q)
      (CircleProduct.parametrization 3) :=
  (twist P L x h).trans (productEquiv P Q σ β r L R)

private def removeShear :
    MarkedEquiv (CircleProduct.body P) (shearCharts x) (CircleProduct.body P)
      (CircleProduct.parametrization 3) :=
  { componentMap := ⟨id, fun i => TorusMatrix.shear (x i)⟩
    homeomorph := Homeomorph.refl _
    boundaryEquiv := Diffeomorph.refl ..
    preservesCollar := CollaredManifold.PreservesCollar.refl _
    realizes := ⟨fun _ _ => rfl⟩ }

variable (y : Fin 3 → ℤ) (p : ∑ i, y i = ∑ i, x i)

def handleEquiv :
    MarkedEquiv (CircleProduct.body P) (shearCharts x) (CircleProduct.body Q)
      (CircleProduct.parametrization 3) :=
   (removeShear P x).trans (twistedEquiv P Q σ β r L R (fun i => y i-x i)
       (by rw [Finset.sum_sub_distrib, p, sub_self]))

end

end OAI.Geometry.ExoticSphere.Bars.PantsEquiv
