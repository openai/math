import OAI.Geometry.ExoticSphere.HandlePage
import OAI.Geometry.ExoticSphere.Lattice.West

/-!
The attaching regions pair as 03, 12, 45 and 67. The first three bars have pages modeled on a circle
times a punctured torus, and the last identifies the two cable spaces.
-/

namespace OAI.Geometry.ExoticSphere.Bars.SolidTorusTwist

open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CollarWidth Lattice.CableFilling Manifold.TorusGluing Lattice.HorizontalFace
  Lattice.CircleProduct Lattice.FaceDecomposition Manifold.Surface.PolarCoordinates
open Lattice.SolidTorus (solid)
noncomputable section

-- Extension of ψ(fibre) translation across the whole solid.

abbrev shear : TorusMatrix := ⟨1, 0, -1, 1, rfl⟩

def rotate (x : CirclePlane) := (x.1, PolarCoordinates.rotate x.1 x.2)

def rotateInv (x : CirclePlane) := (x.1, PolarCoordinates.rotate x.1⁻¹ x.2)

lemma left_inv : LeftInverse SolidTorusTwist.rotate rotateInv :=
  fun x => Prod.ext rfl (show PolarCoordinates.rotate x.1 (PolarCoordinates.rotate x.1⁻¹ x.2) =
      x.2 by rw [rotate_rotate, mul_inv_cancel, rotate_one])

lemma right_inv : LeftInverse rotateInv rotate :=
  fun x => Prod.ext rfl (show PolarCoordinates.rotate x.1⁻¹ (PolarCoordinates.rotate x.1 x.2) =
      x.2 by rw [rotate_rotate, inv_mul_cancel, rotate_one])

lemma rotate_local :
    HorizontalFace.circlePlaneAtlas.LocalDiffeo HorizontalFace.circlePlaneAtlas rotate := by
  let e : planeStructure.Diffeo planeStructure := {
    toFun x := x-1
    invFun x := 1+x
    left_inv x := by apply add_sub_cancel
    right_inv x := by apply add_sub_cancel_left
    contMDiff_toFun := (show ContDiff ℝ ∞ (fun x : ℂ => x-1) from by fun_prop).contMDiff
    contMDiff_invFun := (show ContDiff ℝ ∞ (fun x : ℂ => 1+x) from by fun_prop).contMDiff }
  rw [show SolidTorusTwist.rotate = Prod.map id e ∘ CuspC.rotationEquiv from funext
      fun x => Prod.ext rfl (add_sub_cancel_left 1 _).symm]
  exact SmoothStructure.LocalDiffeo.comp CuspC.rotationEquiv.isLocalDiffeomorph
    (SmoothStructure.LocalDiffeo.prod circleStructure.id_local e.isLocalDiffeomorph)

lemma rotateInv_local :
    HorizontalFace.circlePlaneAtlas.LocalDiffeo HorizontalFace.circlePlaneAtlas rotateInv := by
  intro x; apply SmoothStructure.cancel_left (f := rotateInv) (rotate_local _) right_inv.injective
  rw [left_inv.comp_eq_id]; exact HorizontalFace.circlePlaneAtlas.id_local x

def rotateDisk (u : Circle) (x : closedUnitDisk) : closedUnitDisk :=
  ⟨PolarCoordinates.rotate u
      x.val, by rw [mem_closedUnitDisk, norm_rotate]; exact (mem_closedUnitDisk _).1 x.2⟩

private theorem continuous_rotateDisk (p : Circle → Circle) (h : Continuous p) :
    Continuous (fun x : Circle × closedUnitDisk => (x.1, rotateDisk (p x.1) x.2)) :=
  continuous_fst.prodMk (Continuous.subtype_mk (((ContMDiff.continuous smooth_circle_inclusion).comp
          (h.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)) _)

def homeomorph : SolidTorus.Space ≃ₜ SolidTorus.Space where
  toFun x := (x.1, rotateDisk x.1⁻¹ x.2)
  invFun x := (x.1, rotateDisk x.1 x.2)
  left_inv x := Prod.ext rfl (Subtype.ext <| congrArg Prod.snd (left_inv (x.1,x.2.val)))
  right_inv x := Prod.ext rfl (Subtype.ext <| congrArg Prod.snd (right_inv (x.1,x.2.val)))
  continuous_toFun := continuous_rotateDisk _ continuous_inv
  continuous_invFun := continuous_rotateDisk _ continuous_id

lemma rotate_radial (a : Circle) (x : Circle × Band) :
    PolarCoordinates.rotate a (thickness.outward x) = thickness.outward (a*x.1, x.2) :=
      rotate_logPolar a x.1 _

lemma homeomorph_collar (x : Manifold.TorusModel.Torus) (t : Half) :
    homeomorph (solid.collar.map (x, t)) = solid.collar.map (shear.act x, t) := by
  erw [show shear.act x = (x.1, x.1⁻¹*x.2) from by simp [TorusMatrix.act]]
  exact Prod.ext rfl (Subtype.ext (rotate_radial x.1⁻¹ (x.2, Band.neg t)))

def inclusion : SolidTorus.Space → CirclePlane := fun x => (x.1, x.2.val)

def equiv : MarkedEquiv solid Parametrization.single solid Parametrization.single := by
  have l (x) : homeomorph (solid.inner.f x) ∈ range solid.inner.f := by
    apply (solid.mem_inner_iff _).2; rintro ⟨t, h⟩; obtain ⟨t, rfl⟩ := shear.diffeomorph.surjective t
    exact solid.inner_not_boundary x ⟨t, homeomorph.injective ((homeomorph_collar t 0).trans h)⟩
  let g := solid.inner.pull (homeomorph ∘ solid.inner.f) l
  have e : ∀ x, solid.inner.f (g x) = homeomorph (solid.inner.f x) :=
    fun x => solid.inner.map_pull ..
  refine ⟨homeomorph, shear.diffeomorph, ⟨fun x => x, fun _ => shear⟩,
      CollaredManifold.PreservesCollar.certify (g := g) homeomorph_collar e ?_,
      ⟨fun (_ : Unit) (_) => rfl⟩⟩
  have k :
      solid.inner.domain.atlas.LocalDiffeo HorizontalFace.circlePlaneAtlas
        (SolidTorusTwist.inclusion ∘ solid.inner.f) :=
    SmoothStructure.LocalDiffeo.prod circleStructure.id_local
    (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) thickness.oneSidedRegion.inside)
  intro x; apply SmoothStructure.cancel_left (k (g x)) ((show Injective SolidTorusTwist.inclusion from injective_id.prodMap Subtype.val_injective).comp solid.inner.open_emb.injective)
  rw [show (SolidTorusTwist.inclusion ∘ solid.inner.f) ∘ g = rotateInv ∘ SolidTorusTwist.inclusion ∘
      solid.inner.f from funext fun x => congrArg SolidTorusTwist.inclusion (e x)]
  exact SmoothStructure.LocalDiffeo.comp k rotateInv_local _

end

end OAI.Geometry.ExoticSphere.Bars.SolidTorusTwist

namespace OAI.Geometry.ExoticSphere.Bars.Pairing

open Set Function _root_.Topology Filter TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.HorizontalFace Lattice.CircleProduct
  Lattice.FaceDecomposition Lattice.CableFilling Lattice.AttachingRegions
  Manifold.Surface.PolarCoordinates
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)

def perm67 : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2,
        0], by unfold LeftInverse; decide, by unfold RightInverse LeftInverse; decide⟩

def productEquiv67 :
    MarkedEquiv product6 (CircleProduct.parametrization 3) product7
      (CircleProduct.parametrization 3) :=
  PantsEquiv.twistedEquiv _ _ false true perm67 CuspB.cableProfile.regular CuspC.regular ![0, -1, 1]
    (by decide)

lemma slope_compatible :
    (productEquiv67.componentMap.matrix 1 * TorusMatrix.shear 1 : TorusMatrix) =
      TorusMatrix.shear 1 * negativeMatrix 1 := by
  decide

def fillingEquiv67 := productEquiv67.sum SolidTorusTwist.equiv

def free67 : ComponentMap (Fin 2) (Fin 2) := ⟨![1, 0], fun _ => negativeMatrix 1⟩

lemma free67_bijective : Bijective free67.index := by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide

def seamMap :=
  matching6.inducedMap matching7 fillingEquiv67.componentMap (fun _ => ()) (fun _ => false)

def boundaryEquiv := freeCharts.diffeomorph freeCharts free67 free67_bijective

lemma gluingEquiv :
    BoundaryPairing.Compatible seam6 seam7 fillingEquiv67.boundaryEquiv
      (Parametrization.single.diffeomorph Parametrization.single seamMap
        (by change Bijective (fun _ : Unit => ()); exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨x, Subsingleton.elim _ _⟩⟩))
      boundaryEquiv :=
  (realizes_seam6.transport_of_bijective realizes_seam7 fillingEquiv67.realizes (freeCharts.realizes_diffeomorph freeCharts free67 free67_bijective) _ (by decide))

def cableEquiv : MarkedEquiv body6 freeCharts body7 freeCharts where
  homeomorph := gluingEquiv.lift fillingEquiv67.preservesCollar quotient6 quotient7
  boundaryEquiv := boundaryEquiv
  componentMap := free67
  preservesCollar := gluingEquiv.lift_preservesCollar fillingEquiv67.preservesCollar quotient6 quotient7
  realizes := freeCharts.realizes_diffeomorph freeCharts free67 free67_bijective

lemma cableEquiv_mk (x) :
    cableEquiv.homeomorph (project6 x) = project7 (fillingEquiv67.homeomorph x) :=
  gluingEquiv.commutes fillingEquiv67.preservesCollar quotient6 quotient7 x

def p67 : ComponentMap (Fin 2) (PortPair 2) := ComponentMap.reindex inl

def q67 : ComponentMap (Fin 2) (PortPair 2) := ⟨inr ∘ free67.index, free67.matrix⟩

def matching67 : Matching (PortPair 2) (Fin 2) Empty := by
  refine ⟨p67, q67, ComponentMap.reindex Empty.elim, ?_⟩; constructor
  · unfold Injective; decide
  unfold Surjective; decide

def gluing67 := matching67.gluing charts67 freeCharts Parametrization.empty

abbrev cableEnds := tori (Fin 2)

abbrev reunion : BoundaryPairing (cableEnds.sum cableEnds) cableEnds (OpenManifold.empty 2) :=
  BoundaryPairing.double cableEnds

def cableEquivSymm : MarkedEquiv body7 freeCharts body6 freeCharts :=
  cableEquiv.symm free67.index (by
  change ∀ i, free67.index (free67.index i) = i; decide)

def identifyEnds := (MarkedEquiv.id body6 freeCharts).sum cableEquivSymm

lemma preservesSides :
    matching67.PreservesSides (Matching.double (Fin 2)) identifyEnds.componentMap
      (ComponentMap.id (Fin 2)) := by
  decide

lemma cylinder_compatible :
    (PairedCylinder.manifold gluing67).PreservesCollar (Cylinder.manifold cableEnds)
      identifyEnds.boundaryEquiv (Homeomorph.refl _) := by
  have h :
      (PairedCylinder.manifold gluing67).PreservesCollar (PairedCylinder.manifold reunion)
        identifyEnds.boundaryEquiv (Homeomorph.refl _) :=
     (matching67.realizes_gluing charts67 freeCharts Parametrization.empty).transport_preservingSides (Matching.realizes_double freeCharts) identifyEnds.realizes (g := reflDiffeo cableEnds) (Parametrization.Realizes.id freeCharts) preservesSides
  have k : PairedCylinder.boundaryDiffeo reunion = reflDiffeo (cableEnds.sum cableEnds) := by ext x; cases x <;> rfl
  have v := (PairedCylinder.preservesCollar reunion); rw [k] at v; exact h.trans v.symm

abbrev CableBar := Cable6 × ClosedBand

def bar67 : Corner CableBar pair67 (PairedCylinder.manifold gluing67) :=
  ((CollaredCylinder.corner region6).swap).changeFaces identifyEnds.preservesCollar
    cylinder_compatible

end

end OAI.Geometry.ExoticSphere.Bars.Pairing

/-! ## Table of handle bar pairings and seams -/

namespace OAI.Geometry.ExoticSphere.Bars.Pairing

open Set Filter Function Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.HorizontalFace Lattice.CircleProduct
  Lattice.FaceDecomposition Lattice.CableFilling Lattice.AttachingRegions
  Manifold.Surface.PolarCoordinates
open scoped ContDiff
noncomputable section
open Sum (inl inr)
open Transport (HandleIdentification)
open Manifold.Gluing.BoundaryPairing (SmoothGluing)
set_option synthInstance.maxSize 1024

-- Integer comparisons exactly the slope-matches, no computing heights outside kernel.

abbrev HandleMatch := Handle.Match

abbrev select {α : Type} (x y z : α) : HandleMatch → α :=
  Sum.elim (Sum.elim (fun _ => x) (fun _ => y)) (fun _ => z)

abbrev PortPair := AttachingRegions.PortPair 3

def p03 : ComponentMap HandleMatch PortPair := ComponentMap.reindex (select (inl 0) (inr 1) (inl 2))

def q03 : ComponentMap HandleMatch PortPair :=
  ⟨select (inl 1) (inr 2) (inr 0), select (positiveMatrix 2) (positiveMatrix 1) (positiveMatrix 1)⟩

def p12 : ComponentMap HandleMatch PortPair := ComponentMap.reindex (select (inl 0) (inr 0) (inl 2))

def q12 : ComponentMap HandleMatch PortPair :=
  ⟨select (inl 1) (inr 1) (inr 2), select (positiveMatrix 1) (positiveMatrix 0) (negativeMatrix 1)⟩

def p45 : ComponentMap HandleMatch PortPair := ComponentMap.reindex (select (inl 0) (inr 0) (inl 1))

def q45 : ComponentMap HandleMatch PortPair :=
  ⟨select (inl 2) (inr 2) (inr 1), select (positiveMatrix 1) (positiveMatrix 2) (negativeMatrix 0)⟩

def matching03 : Matching Pairing.PortPair HandleMatch Empty :=
  ⟨p03, q03, ComponentMap.reindex Empty.elim, by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide⟩

def matching12 : Matching Pairing.PortPair HandleMatch Empty :=
  ⟨p12, q12, ComponentMap.reindex Empty.elim, by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide⟩

def matching45 : Matching Pairing.PortPair HandleMatch Empty :=
  ⟨p45, q45, ComponentMap.reindex Empty.elim, by
  constructor
  · unfold Injective; decide
  unfold Surjective; decide⟩

def gluing03 := matching03.gluing charts03 Handle.matchCharts Parametrization.empty

def gluing12 := matching12.gluing charts12 Handle.matchCharts Parametrization.empty

def gluing45 := matching45.gluing charts45 Handle.matchCharts Parametrization.empty

def cyclePorts : Equiv.Perm (Fin 3) where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

def swapPorts45 : Equiv.Perm (Fin 3) where
 toFun := ![1, 0, 2]
 invFun := ![1, 0, 2]
 left_inv := by unfold LeftInverse; decide
 right_inv := by unfold RightInverse LeftInverse; decide

open PantsEquiv (handleEquiv)
-- Norm sections solved with orientation signs on second ends.

def assembly03 :
    HandleIdentification FourthHoleFilling.filledBody region3 (shearCharts height0)
      (shearCharts height3) matching03 where
  leftEquiv := handleEquiv FourthHoleFilling.pants (Handle.pants false) true true cyclePorts FourthHoleFilling.regular
    (Handle.regular false) height0 ![1, 1, 1] (by decide)
  rightEquiv := handleEquiv CuspA.pants (Handle.pants true) true false (Equiv.refl _) CuspA.profile.regular
    (Handle.regular true) height3 height3 rfl
  compatible := by decide

def assembly12 :
    HandleIdentification baseProduct baseProduct (shearCharts height1)
      (shearCharts height2) matching12 where
  leftEquiv := handleEquiv Pants.pants (Handle.pants false) true true cyclePorts Pants.regular
    (Handle.regular false) height1 height1 rfl
  rightEquiv := handleEquiv Pants.pants (Handle.pants true) false true cyclePorts Pants.regular
    (Handle.regular true) height2 height2 rfl
  compatible := by decide

def assembly45 :
    HandleIdentification region4 region5 (shearCharts height4) (shearCharts height5)
      matching45 where
  leftEquiv := handleEquiv CuspB.nodePants.pants (Handle.pants false) true true swapPorts45 CuspB.nodePants.regular
    (Handle.regular false) height4 ![0, 1, 1] (by decide)
  rightEquiv := handleEquiv CuspC.nodePants.pants (Handle.pants true) false true swapPorts45 CuspC.nodePants.regular
    (Handle.regular true) height5 ![0, -1, 2] (by decide)
  compatible := by decide

def bar03 : Corner Handle.Cylinder pair03 (PairedCylinder.manifold gluing03) := assembly03.corner

def bar12 : Corner Handle.Cylinder pair12 (PairedCylinder.manifold gluing12) := assembly12.corner

def bar45 : Corner Handle.Cylinder pair45 (PairedCylinder.manifold gluing45) := assembly45.corner

end

end OAI.Geometry.ExoticSphere.Bars.Pairing

/-! Includes specified handles as `Handle.Cylinder` at the first three bars with two cut frames
and reordering by the table. -/

namespace OAI.Geometry.ExoticSphere.Bars

open Set Function Filter Metric _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open scoped ContDiff
open _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.HorizontalFace Lattice.CircleProduct
  Lattice.FaceDecomposition Lattice.CableFilling Lattice.AttachingRegions
  Manifold.Gluing.PairedCylinder Pairing Manifold.Surface.PolarCoordinates
open Sum (inl inr)
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
noncomputable section
set_option synthInstance.maxSize 4096
abbrev Space := Handle.Cylinder ⊕ (Handle.Cylinder ⊕ (Handle.Cylinder ⊕ CableBar))

abbrev boundary :=
  Handle.matchTori.sum (Handle.matchTori.sum (Handle.matchTori.sum Pairing.cableEnds))

abbrev Match := HandleMatch ⊕ (HandleMatch ⊕ (HandleMatch ⊕ Fin 2))

abbrev gluing := sumPairing gluing03 (sumPairing gluing12 (sumPairing gluing45 gluing67))

def matching := matching03.closedSum (matching12.closedSum (matching45.closedSum matching67))

def charts := Handle.matchCharts.sum (Handle.matchCharts.sum (Handle.matchCharts.sum freeCharts))

lemma realizes_gluing :
    Bars.matching.Realizes AttachingRegions.charts Bars.charts Parametrization.empty gluing :=
  (Matching.realizes_gluing matching03 ..).closedSum
    ((Matching.realizes_gluing matching12 ..).closedSum
      ((Matching.realizes_gluing matching45 ..).closedSum (Matching.realizes_gluing matching67 ..)))

def corner : Corner Bars.Space AttachingRegions.body (manifold Bars.gluing) :=
  bar03.amalgam (bar12.amalgam (bar45.amalgam bar67))

namespace Attachment
-- Projections of the seam & crossings in coordinate computations are to the named bars.
lemma collar03 (x) (t : Half) : Bars.corner.red.map (inl x, t) = inl (bar03.red.map (x, t)) := rfl

lemma collar12 (x) (t : Half) :
    Bars.corner.red.map (inr (inl x), t) = inr (inl (bar12.red.map (x, t))) := rfl

lemma collar45 (x) (t : Half) :
    Bars.corner.red.map (inr (inr (inl x)), t) = inr (inr (inl (bar45.red.map (x, t)))) := rfl

lemma collar67 (x) (t : Half) :
    Bars.corner.red.map (inr (inr (inr x)), t) = inr (inr (inr (bar67.red.map (x, t)))) := rfl

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {f : SmoothStructure Y 3}
  {S : CollarGluing vertical.collar horizontal.collar Y}
  {D : S.Smooth f} {M : Type} [TopologicalSpace M] (P : Surgery.HandleAttachment D M Z)
variable (W K : Type) [TopologicalSpace W] [TopologicalSpace K]

abbrev BarAttachment :=
  CornerGluing (WestCorner.corner P).toCornerCollars Bars.corner.toCornerCollars W K

namespace BarAttachment
variable {P W K}
variable (L : BarAttachment P W K)

def boundaryAtlas : SmoothStructure K 3 := L.boundaryManifold.atlas

def exterior : CollaredManifold W (OpenManifold.mk K L.boundaryAtlas) := L.gluedManifold

def decomposition : CollarGluing corridors.collar (manifold Bars.gluing).collar K :=
  ⟨L.p, L.q, L.boundaryPushout⟩

lemma compatibleAtlas : L.decomposition.Smooth L.boundaryAtlas := L.decomposition.smooth_gluedAtlas

lemma collar_west (x) (t) :
    L.exterior.collar.map (L.p x, t) = L.i ((WestCorner.corner P).blue.map (x, t)) :=
  L.collarMap_left x t

lemma collar_bars (x) (t) : L.exterior.collar.map (L.q x, t) = L.j (Bars.corner.blue.map (x, t)) :=
  L.collarMap_right x t

end BarAttachment
end Attachment

namespace Exterior
open Attachment

abbrev Space := (West.corner.red.span Bars.corner.red).Pushout

abbrev Boundary := (corridors.collar.span (manifold Bars.gluing).collar).Pushout

instance : T2Space Bars.boundary.X :=
  inferInstanceAs (T2Space (Handle.matchTori.X ⊕ (Handle.matchTori.X ⊕
          (Handle.matchTori.X⊕ (Fin 2 × Manifold.TorusModel.Torus)))))

instance : CompactSpace Pairing.cableEnds.X :=
  ⟨by change IsCompact (Set.univ : Set (Fin 2 × Manifold.TorusModel.Torus))
      rw [← Set.univ_prod_univ]
      exact Set.finite_univ.isCompact.prod (show IsCompact (Set.univ : Set (Circle × Circle)) from isCompact_univ)⟩

instance : CompactSpace Handle.matchTori.X :=
  inferInstanceAs (CompactSpace ((Manifold.TorusModel.Torus ⊕ Manifold.TorusModel.Torus) ⊕
        Handle.pageBoundary.X))

instance : CompactSpace Bars.boundary.X :=
  inferInstanceAs (CompactSpace (Handle.matchTori.X ⊕ (Handle.matchTori.X ⊕
          (Handle.matchTori.X⊕ Pairing.cableEnds.X))))

def attachment : BarAttachment West.attachment Exterior.Space Boundary :=
  CornerGluing.canonical West.corner.toCornerCollars Bars.corner.toCornerCollars

end Exterior
end

end OAI.Geometry.ExoticSphere.Bars
