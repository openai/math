import OAI.Geometry.ExoticSphere.CableGluing
import OAI.Geometry.Manifold.Gluing.EulerCharacteristic

/-!
Removing disk neighborhoods and computing Euler characteristics across the glued boundaries gives
Euler characteristic two for the capped manifold over any field.
-/

/-! ## χ of sphere and hole charts in the piece topology -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace EulerCharacteristic
open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap Manifold.Surface
  Manifold.Surface.RiemannSphere Manifold.Gluing _root_.Manifold
open OAI.AlgebraicTopology.SingularHomology OAI.AlgebraicTopology.SingularHomology.Spheres
open Sum (inl inr)
universe u
variable {k : Type u} [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma puncturedPlane : HasProductEulerChar k (PuncturedSpace (0 : ℂ)) 0 := by
 let L : CoordSpace 2 ≃L[ℝ] ℂ :=
   ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex, CoordSpace])
 exact HasProductEulerChar.of_homeomorph (Spheres.punctureHomeomorph L.toHomeomorph (map_zero L))
   (k := k) HasProductEulerChar.punctured_plane

lemma circle : HasProductEulerChar k Circle 0 := by
 let H : (PuncturedSpace (0 : ℂ)) ≃ₕ Circle :=
   (logPolarEquiv.toHomeomorph.symm.trans (Homeomorph.prodComm Circle ℝ)).toHomotopyEquiv.trans
     (contractLeft _ _)
 exact EulerCharacteristic.puncturedPlane.of_homotopyEquiv H

lemma riemannSphere : HasProductEulerChar k RiemannSphere 2 := by
 let A := range ofComplex; let B := range ofReciprocal
 have p : Set.univ ⊆ interior A ∪ interior B := by
   rw [(show IsOpen A from isOpenEmbedding_ofComplex.isOpen_range).interior_eq,
       (show IsOpen B from isOpenEmbedding_ofReciprocal.isOpen_range).interior_eq]
   intro x _; rcases eq_infty_or_mem_range x with rfl|h; exacts [Or.inr ⟨0,ofReciprocal_zero⟩,Or.inl h]
 have w : A∩B = ofComplex '' (complementPoint (0 : ℂ)) := by
   ext x; constructor
   · rintro ⟨⟨x, rfl⟩, h⟩; exact ⟨x, (fun j => zero_not_mem_reciprocal_range (by rwa [(show x = 0 from j)] at h)), rfl⟩
   rintro ⟨x, h, rfl⟩; exact ⟨mem_range_self x, _, (ofComplex_eq_ofReciprocal_inv x h).symm⟩
 have g :=
   HasProductEulerChar.inclusion_exclusion p (HasProductEulerChar.of_homeomorph
       isOpenEmbedding_ofComplex.isEmbedding.toHomeomorph (k := k) HasProductEulerChar.contractible)
   (HasProductEulerChar.of_homeomorph isOpenEmbedding_ofReciprocal.isEmbedding.toHomeomorph (k := k) HasProductEulerChar.contractible) (show HasProductEulerChar k ↥(A∩B) 0 by
     rw [w]; exact HasProductEulerChar.of_homeomorph (isOpenEmbedding_ofComplex.isEmbedding.homeomorphImage _) EulerCharacteristic.puncturedPlane)
 exact (show HasProductEulerChar k RiemannSphere (1+1-0) from @g)

private abbrev RadialInterval (r : ℝ) := (Set.Ioo (0 : ℝ) r)

def polarEquiv (r : ℝ) :
    Topology.DiscNeighborhood.PuncturedDisc r ≃ₜ Circle × RadialInterval r where
 toFun v := (Topology.DiscNeighborhood.direction v, ⟨‖(v.val : ℂ)‖, norm_pos_iff.mpr v.2, mem_openDisk.mp v.1.2⟩)
 invFun x := ⟨⟨x.2.val • (x.1 : ℂ), mem_openDisk.mpr ((norm_ray _ _).trans_lt ((abs_of_pos x.2.2.1).trans_lt x.2.2.2))⟩,
      ray_ne_zero x.1 x.2.val x.2.2.1.ne'⟩
 left_inv x := Subtype.ext (Subtype.ext (norm_smul_normalize _ x.2))
 right_inv x := Prod.ext (normalize_smul x.1 x.2.val x.2.2.1) (Subtype.ext ((norm_ray _ _).trans (abs_of_pos x.2.2.1)))
 continuous_toFun := by fun_prop
 continuous_invFun := by fun_prop

lemma disc : HasProductEulerChar k ↥closedUnitDisk 1 := by
 let _ : ContractibleSpace ↥closedUnitDisk :=
   (convex_closedBall ..).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
 exact HasProductEulerChar.contractible

lemma openDisc {r : ℝ} (h : 0 < r) : HasProductEulerChar k (openDisk r) 1 := by
 let _ : ContractibleSpace (openDisk r) := (convex_ball ..).contractibleSpace ⟨0, mem_ball_self h⟩
 exact HasProductEulerChar.contractible

lemma puncturedDisc {r : ℝ} (h : 0 < r) :
    HasProductEulerChar k (Topology.DiscNeighborhood.PuncturedDisc r) 0 := by
 obtain ⟨a, H⟩ := exists_between h
 let _ : ContractibleSpace (RadialInterval r) := (convex_Ioo (0 : ℝ) r).contractibleSpace ⟨a, H⟩
 exact HasProductEulerChar.of_homotopyEquiv
   (((Homeomorph.prodComm Circle (RadialInterval r)).toHomotopyEquiv.trans
       (contractLeft _ _)).symm.trans (polarEquiv r).symm.toHomotopyEquiv) circle

variable {e a : ℤ}
-- Removed hole for arbitrary parametrized sheets.
theorem removeDiscNeighborhood {r : ℝ} [CompactSpace Y] [T2Space X]
    (P : Topology.DiscNeighborhood Y X r) (p : HasEulerChar k X e) (q : HasEulerChar k Y a) :
   HasEulerChar k P.exterior (e-a) := by
 have V := lt_trans zero_lt_one P.one_lt_radius
 have E : Set.univ ⊆ interior P.punctured ∪ interior P.tube := by
   rw [P.isOpen_punctured.interior_eq, P.isOpenEmbedding.isOpen_range.interior_eq]; exact fun x _ => or_iff_not_imp_left.mpr (fun t => P.mem_tube_of_notMem_punctured t)
 have A : HasEulerChar k P.tube a :=
   HasEulerChar.of_homeomorph P.isOpenEmbedding.isEmbedding.toHomeomorph
     (by simpa using HasProductEulerChar.mul_right (openDisc V) q)
 have R :
     P.punctured ∩ P.tube = P.parametrization '' (univ ×ˢ Topology.DiscNeighborhood.PuncturedDisc
         r) := by
   ext x; constructor
   · rintro ⟨w, a, e⟩; subst x; exact ⟨a, ⟨mem_univ _, (P.mem_punctured_iff _).1 w⟩, rfl⟩
   rintro ⟨x, h, rfl⟩; exact ⟨(P.mem_punctured_iff _).2 h.2, mem_range_self _⟩
 have J : HasEulerChar k (↥(P.punctured∩P.tube)) 0 := by
   rw [R]; apply HasEulerChar.of_homeomorph (P.isOpenEmbedding.isEmbedding.homeomorphImage _)
   apply HasEulerChar.of_homeomorph ((Homeomorph.Set.prod ..).trans
       ((Homeomorph.Set.univ Y).prodCongr (Homeomorph.refl _))).symm
   simpa using HasProductEulerChar.mul_right (puncturedDisc V) q
 apply HasEulerChar.of_homotopyEquiv (show P.exterior ≃ₕ P.punctured from {
    toFun:=P.inclusion, invFun:=P.retract, left_inv := by rw [show P.retract.comp P.inclusion=ContinuousMap.id _ from ContinuousMap.ext P.retract_inclusion]
    right_inv := ⟨P.homotopy.symm⟩ }).symm
 simpa using HasEulerChar.of_union E A J p

theorem removeDiscs [T2Space X] {A : SmoothStructure X 2} [DiscreteTopology Y] [Fintype Y]
    (P : DiskFamily A Y) (p : HasEulerChar k X e) :
    HasEulerChar k P.complement (e-Fintype.card Y) := by
 rw [← Punctures.exterior_eq (Punctures.exists_uniform_radius P).choose_spec.1
     (Punctures.exists_uniform_radius P).choose_spec.2]
 exact removeDiscNeighborhood _ p HasProductEulerChar.finite_discrete.hasEulerChar

end EulerCharacteristic

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace EulerCharacteristic
open Function Metric Set Filter _root_.Topology TopologicalSpace ContinuousMap _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.Surface.RiemannSphere Manifold.TorusGluing
open OAI.AlgebraicTopology.SingularHomology OAI.AlgebraicTopology.SingularHomology.Spheres
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions Lattice.CircleProduct Lattice.CableFilling Bars Bars.Pairing
  Bars.Attachment CableGluing BoundaryFraming BoundaryFraming.AlternatingStrips CapGluing
open Manifold.Gluing.BoundaryPairing (SmoothGluing reflDiffeo)
open Sum (inl inr)
universe u
variable {k : Type u} [Field k]

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma sum_zero (u : HasEulerChar k X 0) (v : HasEulerChar k Y 0) : HasEulerChar k (X ⊕ Y) 0 := by
  simpa using u.sum v

lemma circle_prod {a : ℤ} (x : HasEulerChar k X a) : HasEulerChar k (Circle × X) 0 := by
  simpa using circle.mul_left x

lemma closedInterval : HasProductEulerChar k (ClosedBand : Type) 1 :=
  HasProductEulerChar.contractible

lemma prod_closedInterval (x : HasEulerChar k X 0) :
    HasEulerChar k (X × (ClosedBand : Type)) 0 := by
  simpa using closedInterval.mul_right x

end

lemma pairOfPants (x : DiskFamily RiemannSphere.smoothStructure (Fin 3)) :
    HasEulerChar k ↥x.complement (-1) := by
 simpa using removeDiscs x (HasProductEulerChar.hasEulerChar riemannSphere (k := k))

lemma upperSurface : HasEulerChar k CoveringSurface (-4) := by
 have q : HasEulerChar k DoubleCover.fourHoledSphere.complement (-2) := ?_
 · exact q.sum ((pairOfPants Pants.pants).sum (pairOfPants Pants.pants))
 convert removeDiscs DoubleCover.fourHoledSphere (HasProductEulerChar.hasEulerChar riemannSphere (k := k)) using 1; decide

lemma lattice_region : HasEulerChar k Lattice.Exterior 2 := by
 have k' : HasEulerChar k diskFamily.exterior ((-1)*2-(-4)) :=
   removeDiscNeighborhood discNeighborhood (riemannSphere.mul_right (pairOfPants Pants.pants))
     upperSurface
 exact k'

lemma solidTorus : HasEulerChar k SolidTorus.Space 0 := circle_prod disc.hasEulerChar

lemma torus : HasEulerChar k Manifold.TorusModel.Torus 0 := circle_prod circle.hasEulerChar

lemma torusCylinder : HasEulerChar k (Cylinder.Space smoothTorus) 0 := prod_closedInterval torus

lemma slab : HasEulerChar k Surgery.Handle 0 := prod_closedInterval solidTorus

lemma circleBundle (x : DiskFamily RiemannSphere.smoothStructure (Fin 3)) :
    HasEulerChar k (CircleProduct.Space x) 0 :=
  circle_prod (pairOfPants x)

lemma cable6 : HasEulerChar k Cable6 0 :=
  CollarGluing.eulerCharacteristic ⟨_, _, cable6_pushout⟩ torus
    (circleBundle CuspB.cableProfile.pants) solidTorus

lemma cable7 : HasEulerChar k Cable7 0 :=
  CollarGluing.eulerCharacteristic ⟨_, _, cable7_pushout⟩ torus (circleBundle CuspC.innerPants)
    solidTorus

lemma front : HasEulerChar k Unfilled.FilledSpace 0 :=
  sum_zero (sum_zero (circleBundle _) (circleBundle _))
  (sum_zero (sum_zero (circleBundle _) (circleBundle _))
      (sum_zero (sum_zero (circleBundle _) (circleBundle _)) (sum_zero cable6 cable7)))

lemma bar : HasEulerChar k Handle.Cylinder 0 :=
  prod_closedInterval (circle_prod (removeDiscs Handle.puncturedTorus torus))

lemma barUnion : HasEulerChar k Bars.Space 0 :=
  sum_zero bar (sum_zero bar (sum_zero bar (prod_closedInterval cable6)))

lemma capUnion : HasEulerChar k CapSpace 0 := by
 have h : HasEulerChar k Cap 0 := by simpa using disc.mul_right torus
 exact sum_zero h (sum_zero h (sum_zero h h))

lemma boundaryTori : HasEulerChar k (Quad ThreeTorus) 0 := by
 have h : HasEulerChar k ThreeTorus 0 := by simpa [ThreeTorus] using circle.mul_right torus (k:=k)
 exact sum_zero h (sum_zero h (sum_zero h h))

set_option synthInstance.maxSize 8192
variable {Y M Y' K W X : Type} [TopologicalSpace Y] {Z : SmoothStructure Y 3}
  {S : CollarGluing Lattice.vertical.collar Lattice.horizontal.collar Y}
 {D : S.Smooth Z} [TopologicalSpace M] [TopologicalSpace Y'] [TopologicalSpace W]
   [TopologicalSpace K]
 [TopologicalSpace X]
variable (F : Surgery.HandleAttachment D M Y')
include F
lemma westernPiece : HasEulerChar k M 2 :=
  CollarGluing.eulerCharacteristic (CollarGluing.mk _ _ F.pushout) torusCylinder lattice_region slab

variable {F} (J : BarAttachment F W K)
include J
lemma exterior : HasEulerChar k W 2 :=
  CollarGluing.eulerCharacteristic (CollarGluing.mk _ _ J.pushout) EulerCharacteristic.front
    (westernPiece F) barUnion

theorem capped (t : Presentation J X) : HasEulerChar k X 2 :=
  CollarGluing.eulerCharacteristic t EulerCharacteristic.boundaryTori (exterior J) capUnion

end EulerCharacteristic

end

end OAI.Geometry.ExoticSphere
