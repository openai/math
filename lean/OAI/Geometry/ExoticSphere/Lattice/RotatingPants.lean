import OAI.Geometry.ExoticSphere.Lattice.HorizontalFace

/-!
Coordinates for the half-turns over the cuffs A and B identify the rotating regions with products of
a circle and a pair of pants.
-/

namespace OAI.Geometry.ExoticSphere.Lattice

open Set Filter Metric Function _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
open Pants CollarWidth HorizontalFace Manifold.Surface.PolarCoordinates Manifold.TorusGluing
open scoped ContDiff
noncomputable section

lemma epsilon_pos : 0 < epsilon := punctureDisk.scale_pos

namespace CircleProduct
variable {n : ℕ} (P : Manifold.Surface.DiskFamily smoothStructure (Fin n))

abbrev Space (P : Manifold.Surface.DiskFamily smoothStructure (Fin n)) := Circle × P.complement

abbrev boundary (n : ℕ) := smoothCircle.prod (DiskFamily.boundaryCircles (Fin n))

abbrev parametrization (n : ℕ) : Parametrization (boundary n) (Fin n) :=
  Parametrization.meridian (Fin n)

def body : CollaredManifold (Space P) (boundary n) := P.collaredSurface.prodLeft smoothCircle

def collar (i : Fin n) (x : Manifold.TorusModel.Torus) (v : Half) :=
  (body P).collar.map ((CircleProduct.parametrization n).chart i x, v)

def planeInclusion (x : Space P) : CirclePlane := (x.1, P.planeCoord x.2)

variable (h : infty ∉ P.complement)
include h
lemma planeCoord_mem (x : P.complement) : ofComplex (P.planeCoord x) ∈ P.complement :=
  (P.ofComplex_planeCoord h x).symm ▸ x.2

lemma mem_range_iff (x : CirclePlane) :
    x ∈ range (planeInclusion P) ↔ ofComplex x.2 ∈ P.complement :=
  ⟨by rintro ⟨u, rfl⟩; exact planeCoord_mem P h u.2, fun H => ⟨(x.1, ⟨ofComplex x.2, H⟩), Prod.ext rfl (affineCoord_ofComplex _)⟩⟩

lemma planeInclusion_closedEmbedding : IsClosedEmbedding (planeInclusion P) :=
  IsClosedEmbedding.id.prodMap (P.isClosedEmbedding_planeCoord h)

lemma planeInclusion_local :
    (body P).inner.domain.atlas.LocalDiffeo HorizontalFace.circlePlaneAtlas (planeInclusion P ∘
        (body P).inner.f) :=
   SmoothStructure.LocalDiffeo.prod circleStructure.id_local (P.localDiffeomorph_planeCoord h)

lemma planeInclusion_collar (i : Fin n) (x : Manifold.TorusModel.Torus) (v : Half) :
    ofComplex (planeInclusion P (collar P i x v)).2 = (P.chart i).collar (x.2, Band.pos v) :=
      P.ofComplex_planeCoord h (collar P i x v).2

end CircleProduct
end

end OAI.Geometry.ExoticSphere.Lattice

/-! ## Stationary outside the rotating disk -/

namespace OAI.Geometry.ExoticSphere.Lattice

open Set Filter Metric Function _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct
noncomputable section

abbrev nodeRadius : ℝ := 1/2

abbrev nodeDisk := CollarWidth.round nodeRadius (by norm_num [nodeRadius])

structure NodePants where
  fixedCenter : ℂ
  nodeCenter : ℂ
  norm_fixed_le : ‖fixedCenter‖ ≤ 2
  norm_node_le : ‖nodeCenter‖ ≤ 2
  separated : 1 ≤ ‖fixedCenter-nodeCenter‖

namespace NodePants
variable (P : NodePants)

private lemma disjoint_fixed_node :
    Disjoint (range (punctureDisk.affineChart P.fixedCenter).map)
      (range (nodeDisk.affineChart P.nodeCenter).map) :=
  punctureDisk.disjoint_affine nodeDisk P.fixedCenter P.nodeCenter (le_trans (show punctureDisk.scale*punctureDisk.radius + nodeDisk.scale*nodeDisk.radius ≤ 1 from by dsimp only [punctureDisk, nodeDisk, CollarWidth.round, nodeRadius, epsilon, chartRadius]; norm_num) P.separated)

private lemma disjoint_node_infinity (t : ℂ) (h : ‖t‖ ≤ 2) :
    Disjoint (range (nodeDisk.affineChart t).map) (range infinityDisk.infinityChart.map) := by
  apply nodeDisk.disjoint_affine_infinity; dsimp only [nodeDisk, chartRadius, CollarWidth.round, infinityDisk, nodeRadius]; norm_num; linarith

def pants : Manifold.Surface.DiskFamily smoothStructure (Fin 3) where
  chart := ![punctureDisk.affineChart P.fixedCenter, infinityDisk.infinityChart, nodeDisk.affineChart P.nodeCenter]
  pairwise_disjoint := by
    have a := P.disjoint_fixed_node; have b := disjoint_infinity P.fixedCenter (P.norm_fixed_le.trans (by norm_num)); have c := disjoint_node_infinity _ P.norm_node_le
    intro i j h; fin_cases i <;> fin_cases j <;> first
    | exact a | exact a.symm | exact b | exact b.symm | exact c | exact c.symm | exact (h rfl).elim

lemma regular : Pants.HolomorphicCharts P.pants := by
  intro i; fin_cases i; exact punctureDisk.holomorphic_affineChart _; exact infinityDisk.holomorphic_infinityChart; exact nodeDisk.holomorphic_affineChart _

lemma infinity_notMem : infty ∉ P.pants.complement :=
  fun h => h (mem_iUnion.2 ⟨(1 : Fin 3), infinityDisk.infty_mem_openImage⟩)

def region : Set CirclePlane := {x | epsilon ≤ ‖x.2-P.fixedCenter‖ ∧ ‖x.2‖ ≤ 16 ∧ nodeRadius ≤ ‖x.2-P.nodeCenter‖}

lemma mem_region (x : CirclePlane) : x ∈ P.region ↔ ofComplex x.2 ∈ P.pants.complement := by
  have k : ofComplex x.2 ∈ infinityDisk.infinityChart.openImage ↔ 16 < ‖x.2‖ := (infinityDisk.mem_infinity_openImage x.2).trans (by dsimp only [infinityDisk, CollarWidth.round]; norm_num)
  constructor
  · rintro ⟨a, b, c⟩ h; obtain ⟨i, t⟩ := mem_iUnion.mp h; fin_cases i
    · exact a.not_gt ((punctureDisk.mem_affine_openImage ..).1 t)
    · exact b.not_gt (k.mp t)
    exact c.not_gt ((nodeDisk.mem_affine_openImage ..).1 t)
  intro h; have L (i) : ofComplex x.2 ∉ (P.pants.chart i).openImage := fun t => h (mem_iUnion.2 ⟨_, t⟩)
  exact ⟨le_of_not_gt (L 0 ∘ (punctureDisk.mem_affine_openImage ..).2), le_of_not_gt (L 1 ∘ k.mpr),
      le_of_not_gt (L 2 ∘ (nodeDisk.mem_affine_openImage ..).2)⟩

lemma mem_range_iff (x : CirclePlane) : x ∈ range (planeInclusion P.pants) ↔ x ∈ P.region :=
  (CircleProduct.mem_range_iff _ P.infinity_notMem x).trans (P.mem_region x).symm

-- Actual twist formulas sector shell for this coordinate.
variable (t : Half) (x : Manifold.TorusModel.Torus)

theorem fixed_collar :
    planeInclusion P.pants (collar P.pants 0 x t) = (x.1, finiteCoord P.fixedCenter x.2
        (Band.pos t)) :=
  Prod.ext rfl (isOpenEmbedding_ofComplex.injective
      ((planeInclusion_collar _ P.infinity_notMem 0 x t).trans
        (affine_collar punctureDisk P.fixedCenter _ _)))

theorem infinity_collar :
    planeInclusion P.pants (collar P.pants 1 x t) = (x.1, infinityCoord x.2 (Band.pos t)) := by
  refine Prod.ext rfl (isOpenEmbedding_ofComplex.injective
      ((planeInclusion_collar _ P.infinity_notMem 1 x t).trans
        ((reciprocal_collar infinityDisk ..).trans ?_)))
  exact congrArg ofComplex (inv_scaledCollar thickness (1/16) x.2 (Band.pos t)).symm

def nodeBicollar (x : Manifold.TorusModel.Torus × Band) : CirclePlane :=
  (x.1.1, P.nodeCenter + scaledCollar thickness nodeRadius x.1.2 x.2)

lemma nodeBicollar_local :
    (torusAtlas.prod bandAtlas).LocalDiffeo HorizontalFace.circlePlaneAtlas P.nodeBicollar :=
  SmoothStructure.LocalDiffeo.comp
  (SmoothStructure.prodAssoc circleStructure circleStructure bandAtlas).isLocalDiffeomorph
    (SmoothStructure.LocalDiffeo.prod circleStructure.id_local
    (SmoothStructure.LocalDiffeo.comp thickness.localDiffeomorph_outward (show planeStructure.LocalDiffeo planeStructure (nodeDisk.affineEquiv P.nodeCenter) from (realDiffeomorph (nodeDisk.affineEquiv P.nodeCenter)).isLocalDiffeomorph)))

lemma node_boundary_iff (x : CirclePlane) :
    x ∈ range (fun w => P.nodeBicollar (w, 0)) ↔ ‖x.2-P.nodeCenter‖ = nodeRadius := by
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩; change ‖P.nodeCenter + nodeRadius • thickness.outward (v, 0)-P.nodeCenter‖ = _
    rw [add_sub_cancel_left, thickness.outward_zero, Manifold.Surface.norm_ray,
        abs_of_pos (show 0 < nodeRadius from nodeDisk.scale_pos)]
  intro h; have t : x.2-P.nodeCenter ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le nodeDisk.scale_pos h.symm.le)
  let y := normalize _ t
  refine ⟨(x.1, y), Prod.ext rfl ?_⟩
  change P.nodeCenter + nodeRadius • thickness.outward (y, 0) = x.2
  rw [thickness.outward_zero, ← h, show ‖x.2-P.nodeCenter‖ • (y : ℂ) = _ from norm_smul_normalize
      (x.2-P.nodeCenter) t, add_sub_cancel]

theorem node_collar :
    planeInclusion P.pants (collar P.pants 2 x t) = P.nodeBicollar (x, Band.pos t) :=
  Prod.ext rfl (isOpenEmbedding_ofComplex.injective
      ((planeInclusion_collar _ P.infinity_notMem 2 x t).trans
        (affine_collar nodeDisk P.nodeCenter ..)))

end NodePants

namespace SolidTorus
-- The solid torus used at the exceptional-fibre ends, with (α,μ) angular convention.
abbrev Space := Circle × closedUnitDisk

def solid : CollaredManifold SolidTorus.Space smoothTorus :=
  thickness.collaredDisk.prodLeft smoothCircle

def inclusion : SolidTorus.Space → CirclePlane := fun x => (x.1, epsilon • (x.2 : ℂ))

lemma radial_apply (z : closedUnitDisk) :
    punctureDisk.affineEquiv 0 (z : ℂ) = epsilon • (z : ℂ) := zero_add _

lemma inclusion_eq : inclusion = Prod.map id ((punctureDisk.affineEquiv 0) ∘ Subtype.val) :=
  funext fun x => Prod.ext rfl (radial_apply x.2).symm

lemma inclusion_closedEmbedding : IsClosedEmbedding inclusion := by
  rw [inclusion_eq]; exact IsClosedEmbedding.id.prodMap ((punctureDisk.affineEquiv 0).toHomeomorph.isClosedEmbedding.comp (isClosed_closedBall.isClosedEmbedding_subtypeVal))

lemma inclusion_local :
    solid.inner.domain.atlas.LocalDiffeo HorizontalFace.circlePlaneAtlas (inclusion ∘
        solid.inner.f) := by
  -- Enter through chart of disk.
  rw [inclusion_eq]; exact SmoothStructure.LocalDiffeo.prod circleStructure.id_local (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) thickness.oneSidedRegion.inside)
    (show planeStructure.LocalDiffeo planeStructure (punctureDisk.affineEquiv 0) from (realDiffeomorph (punctureDisk.affineEquiv 0)).isLocalDiffeomorph))
lemma mem_range_iff (x : CirclePlane) : x ∈ range inclusion ↔ ‖x.2‖ ≤ epsilon := by
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩; change ‖epsilon • (v : ℂ)‖ ≤ _; rw [norm_smul, Real.norm_eq_abs, abs_of_pos epsilon_pos]
    exact mul_le_of_le_one_right epsilon_pos.le ((mem_closedUnitDisk _).mp v.2)
  intro h; refine ⟨(x.1, ⟨epsilon⁻¹ • x.2, (mem_closedUnitDisk _).mpr ?_⟩), Prod.ext rfl (smul_inv_smul₀ epsilon_pos.ne' x.2)⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr epsilon_pos), inv_mul_le_iff₀ epsilon_pos, mul_one]; exact h

def bicollar (x : Manifold.TorusModel.Torus × Band) : CirclePlane :=
  (x.1.1, scaledCollar thickness epsilon x.1.2 x.2)

lemma inclusion_collar (t : Half) (x : Manifold.TorusModel.Torus) :
    inclusion (solid.collar.map (x, t)) = bicollar (x, Band.neg t) := rfl

lemma bicollar_local :
    (torusAtlas.prod bandAtlas).LocalDiffeo HorizontalFace.circlePlaneAtlas bicollar := by
  let f : Circle × Band → ℂ := fun x => punctureDisk.affineEquiv 0 (thickness.outward x)
  have l : (circleStructure.prod bandAtlas).LocalDiffeo planeStructure f :=
    SmoothStructure.LocalDiffeo.comp thickness.localDiffeomorph_outward
      (realDiffeomorph (punctureDisk.affineEquiv 0)).isLocalDiffeomorph
  rw [show bicollar = (Prod.map (id (α := Circle)) f) ∘ SmoothStructure.prodAssoc circleStructure
      circleStructure bandAtlas from funext (fun x => Prod.ext rfl (zero_add _).symm)]
  exact SmoothStructure.LocalDiffeo.comp (SmoothStructure.prodAssoc circleStructure circleStructure
      bandAtlas).isLocalDiffeomorph (SmoothStructure.LocalDiffeo.prod circleStructure.id_local l)

lemma mem_boundary_iff (x : CirclePlane) :
    x ∈ range (fun w => bicollar (w, 0)) ↔ ‖x.2‖ = epsilon := by
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩; change ‖epsilon • thickness.outward (v, 0)‖ = _; rw [thickness.outward_zero, Manifold.Surface.norm_ray, abs_of_pos epsilon_pos]
  intro h
  have p : x.2 ≠ 0 := norm_pos_iff.mp (epsilon_pos.trans_le h.symm.le); let t := normalize x.2 p
  refine ⟨(x.1, t), Prod.ext rfl ?_⟩; change epsilon • thickness.outward (t, 0) = _; rw [thickness.outward_zero, ← h]; exact norm_smul_normalize ..

end SolidTorus
end

end OAI.Geometry.ExoticSphere.Lattice

/-!
## Deleting three disks in the orbit coordinate of a half-turn

The mark follows the *square* chart on the exchanged hole, making its lift in the physical
cusp chart precisely two round holes.
-/

namespace OAI.Geometry.ExoticSphere.Lattice.RotatingPants

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace
noncomputable section

structure Profile where
  d : ℝ
  R : ℝ
  lower_le_d : 1/8 ≤ d
  four_mul_le : 4*d ≤ R

namespace Profile
variable (P : Profile)

lemma d_pos : 0 < P.d := lt_of_lt_of_le (by norm_num) P.lower_le_d

lemma R_pos : 0 < P.R := (mul_pos (by norm_num) P.d_pos).trans_le P.four_mul_le

def puncturePoint (w : ℂ) := (P.d : ℂ) + epsilon • w

lemma puncture_re_lower (x : openDisk chartRadius) : (P.d / 2) < (P.puncturePoint x).re := by
  have k := (abs_lt.mp ((Complex.abs_re_le_norm x.val).trans_lt (mem_openDisk.mp x.2))).1
  simp only [puncturePoint, Complex.add_re, Complex.ofReal_re, real_smul_eq_mul, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  dsimp only [chartRadius] at k; unfold epsilon; linarith only [P.lower_le_d, k]

lemma puncture_ne_zero (x : openDisk chartRadius) : P.puncturePoint x ≠ 0 := by
  intro e; have I := P.puncture_re_lower x; rw [e, Complex.zero_re] at I; linarith [P.d_pos]

lemma puncture_norm_bounds (x : openDisk chartRadius) :
    P.d/2 < ‖P.puncturePoint x‖ ∧ ‖P.puncturePoint x‖ < 2*P.d := by
  have k := (P.puncture_re_lower x).trans_le <| (le_abs_self _).trans (Complex.abs_re_le_norm _)
  refine ⟨k, (norm_add_le ..).trans_lt ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos P.d_pos,
      abs_of_pos (by norm_num [epsilon] : 0 < epsilon)]
  unfold epsilon; linarith only [P.lower_le_d, show ‖x.val‖ < 3/2 from mem_openDisk.mp x.2]

lemma sq_puncture_local :
    IsLocalBiholomorph (fun x : openDisk chartRadius => square (P.puncturePoint x)) :=
  fun x => localBiholomorphAt_comp (f := fun x : openDisk chartRadius => P.puncturePoint x)
  (localBiholomorph_comp (localBiholomorph_open_inclusion (openDisk chartRadius))
      (punctureDisk.affineEquiv (P.d : ℂ)).isLocalDiffeomorph x)
  (localBiholomorphAt_square _ (P.puncture_ne_zero x))

lemma puncture_re_pos (x : openDisk chartRadius) : 0 < (P.puncturePoint x).re :=
  lt_trans (by linarith only [P.d_pos]) (P.puncture_re_lower x)

def punctureChart : DiskChart smoothStructure where
  collarWidth := thickness
  radius := chartRadius
  outerRadius_lt := diskWidth.breadth_lt
  map x := ofComplex (square (P.puncturePoint x.val))
  injective x y h := by
    rcases square_eq_iff.mp (isOpenEmbedding_ofComplex.injective h) with e|e
    · exact Subtype.ext ((punctureDisk.affineEquiv (P.d : ℂ)).injective e)
    have H := P.puncture_re_pos x; rw [e, Complex.neg_re] at H; linarith [P.puncture_re_pos y]
  localDiffeomorph := fun x => isLocalDiffeomorphAt_real (localBiholomorph_comp P.sq_puncture_local localBiholomorph_ofComplex x)

abbrev innerDisk := doubleRound (epsilon^2) (by norm_num [epsilon])

def outerDisk := doubleRound (P.R ^ 2)⁻¹ (by positivity [P.R_pos])

lemma sq_bounds (x : openDisk chartRadius) :
    (P.d/2)^2 < ‖square (P.puncturePoint x)‖ ∧ ‖square (P.puncturePoint x)‖ < (2*P.d)^2 := by
  rw [square, norm_pow]; obtain ⟨l, k⟩ := P.puncture_norm_bounds x; constructor <;> nlinarith only [l, k, P.d_pos]

lemma inner_lt : innerDisk.scale*innerDisk.radius < (P.d/2)^2 := by
  dsimp only [epsilon, innerDisk, doubleRound, chartRadius]; nlinarith only [P.lower_le_d]

lemma lt_outer : (2*P.d)^2 < (P.outerDisk.scale*P.outerDisk.radius)⁻¹ := by
  change _ < ((P.R^2)⁻¹*(3/2))⁻¹; rw [mul_inv_rev, inv_inv]; norm_num; nlinarith only [P.d_pos, P.four_mul_le]

def zeroChart := innerDisk.affineChart 0

def infinityChart := P.outerDisk.infinityChart

private lemma puncture_disjoint :
    Disjoint (range P.punctureChart.map) (range zeroChart.map) ∧
      Disjoint (range P.punctureChart.map) (range P.infinityChart.map) := by
  constructor <;> apply disjoint_left.mpr
  · rintro x ⟨u, rfl⟩ k; have H := (innerDisk.mem_range_affineChart _ 0).1 k; rw [sub_zero] at H; exact lt_asymm (H.trans P.inner_lt) (P.sq_bounds u).1
  rintro x ⟨u, rfl⟩ k; exact lt_asymm (P.sq_bounds u).2 (P.lt_outer.trans ((P.outerDisk.mem_range_infinityChart _).1 k))

private lemma ends_disjoint : Disjoint (range zeroChart.map) (range P.infinityChart.map) := by
  apply Pants.RoundDisk.disjoint_affine_infinity
  rw [norm_zero, zero_add]
  exact P.inner_lt.le.trans (le_trans (by nlinarith only [P.d_pos]) P.lt_outer.le)

def pants : Manifold.Surface.DiskFamily smoothStructure (Fin 3) where
  chart := ![P.punctureChart, zeroChart, P.infinityChart]
  pairwise_disjoint x y h := by fin_cases x <;> fin_cases y <;> first
    | exact P.puncture_disjoint.1 | exact P.puncture_disjoint.2 | exact P.puncture_disjoint.1.symm | exact P.puncture_disjoint.2.symm | exact P.ends_disjoint | exact P.ends_disjoint.symm | exact (h rfl).elim

lemma regular : Pants.HolomorphicCharts P.pants := by
  intro i; fin_cases i; exact (show IsLocalBiholomorph (ofComplex ∘ fun x : openDisk chartRadius => square (P.puncturePoint x)) from localBiholomorph_comp P.sq_puncture_local localBiholomorph_ofComplex); exact innerDisk.holomorphic_affineChart _; exact P.outerDisk.holomorphic_infinityChart

lemma infinity_notMem : infty ∉ P.pants.complement :=
  fun e => e (mem_iUnion.2 ⟨(2 : Fin 3), P.outerDisk.infty_mem_openImage⟩)

lemma mem_pants (z : ℂ) :
    ofComplex z ∈ P.pants.complement ↔ epsilon^2 ≤ ‖z‖ ∧ ‖z‖ ≤ P.R^2 ∧ ofComplex z ∉
      P.punctureChart.openImage := by
  have I : ofComplex z ∈ zeroChart.openImage ↔ ‖z‖ < epsilon^2 := (Pants.RoundDisk.mem_affine_openImage innerDisk 0 z).trans (by rw [sub_zero]; rfl)
  have J : ofComplex z ∈ P.infinityChart.openImage ↔ P.R^2 < ‖z‖ := (Pants.RoundDisk.mem_infinity_openImage P.outerDisk z).trans (by dsimp only [outerDisk, doubleRound]; rw [inv_inv])
  constructor
  · intro h
    have K (i) : ofComplex z ∉ (P.pants.chart i).openImage := fun E => h (mem_iUnion.2 ⟨i, E⟩)
    exact ⟨le_of_not_gt (K 1 ∘ I.mpr), le_of_not_gt (K 2 ∘ J.mpr), K 0⟩
  rintro ⟨a, b, c⟩ h; obtain ⟨i, k⟩ := mem_iUnion.mp h; fin_cases i
  · exact c k
  · exact a.not_gt (I.mp k)
  exact b.not_gt (J.mp k)

lemma planeCoord_ne_zero (x : P.pants.complement) : P.pants.planeCoord x ≠ 0 := norm_pos_iff.mp <| (by norm_num [epsilon] : 0<epsilon^2).trans_le
    ((P.mem_pants _).mp ((P.pants.ofComplex_planeCoord P.infinity_notMem x).symm ▸ x.2)).1

end Profile
end

end OAI.Geometry.ExoticSphere.Lattice.RotatingPants

/-! The chamber of the two lifted holes. -/

namespace OAI.Geometry.ExoticSphere.Lattice.RotatingPants

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates
noncomputable section
variable (b : Bool) (u : Circle)

def orbitCoord (x : CirclePlane) := rotate (orientedEquiv b x.1)⁻¹ (square x.2)

lemma norm_orbitCoord (x) : ‖orbitCoord b x‖ = ‖x.2‖^2 := by
  rw [orbitCoord, norm_rotate, square, norm_pow]

lemma orbitCoord_rotate (x : ℂ) :
    orbitCoord b (circleSquare u, rotate (orientedEquiv b u) x) = square x := by
  change rotate (orientedEquiv b (circleSquare u))⁻¹ (square (rotate (orientedEquiv b u) x)) = _
  rw [square_rotate, show circleSquare (orientedEquiv b u) = orientedEquiv b
      (circleSquare u) from (orientedEquiv_mul u u b).symm, rotate_rotate, inv_mul_cancel,
      rotate_one]

namespace Profile
variable (P : Profile) (z : ℂ)

lemma sq_mem_puncture (H : ‖z-(P.d : ℂ)‖ < epsilon) :
    ofComplex (square z) ∈ P.punctureChart.openImage := by
  obtain ⟨w, h, e⟩ := (punctureDisk.mem_plane_openImage (P.d : ℂ) z).2 H
  exact ⟨w, h, congrArg (ofComplex ∘ square) e⟩

-- Offset relative to the physical center in rotating coordinates depending on the lifted leg.
def center (u : Circle) : ℂ := P.d • (orientedEquiv b u : ℂ)

lemma dist_center (x : ℂ) : ‖rotate (orientedEquiv b u) x - P.center b u‖ = ‖x-(P.d : ℂ)‖ := by
  rw [show center b P u = rotate (orientedEquiv b u) (P.d : ℂ) from (rotate_real ..).symm,
      ← rotate_sub, norm_rotate]

lemma punctureChart_eq (u t z) :
    P.punctureChart.map t = ofComplex (orbitCoord b (circleSquare u, z)) ↔
    z = rotate (orientedEquiv b u) (P.puncturePoint t.val) ∨ z = rotate (orientedEquiv b (-u))
      (P.puncturePoint t.val) := by
  rw [orientedEquiv_neg, neg_rotate]
  change ofComplex (square (P.puncturePoint _)) = _ ↔ _; rw [isOpenEmbedding_ofComplex.injective.eq_iff, ← square_eq_iff]
  rw [← orbitCoord_rotate b u (P.puncturePoint t.val), orbitCoord, orbitCoord]
  rw [eq_comm]
  simp only [rotate]; exact mul_right_inj' (Circle.coe_ne_zero _)

lemma orbitCoord_mem_puncture (u z) : ofComplex (orbitCoord b (u, z)) ∈ P.punctureChart.openImage ↔
    ∃ l, circleSquare l = u ∧ ‖z-P.center b l‖ < epsilon := by
  constructor
  · rintro ⟨w, I, E⟩; obtain ⟨l, rfl⟩ := mem_range_circleSquare u
    have k : ‖P.puncturePoint w.val - (P.d : ℂ)‖ < epsilon :=
      (punctureDisk.mem_plane_openImage (P.d : ℂ) _).1 ⟨_, I, rfl⟩
    rcases (P.punctureChart_eq b l w z).1 E with h|h
    · subst z; exact ⟨l, rfl, (P.dist_center ..).trans_lt k⟩
    subst z; exact ⟨-l, circleSquare_neg l, (P.dist_center ..).trans_lt k⟩
  rintro ⟨l, rfl, H⟩
  let x := rotate (orientedEquiv b l)⁻¹ z
  have e : rotate (orientedEquiv b l) x = z := by rw [show rotate (orientedEquiv b l) x = _ from rotate_rotate ..,mul_inv_cancel,rotate_one]
  have k : ‖x-(P.d:ℂ)‖ < epsilon := by rw [← P.dist_center b l x,e]; exact H
  have L : orbitCoord b (circleSquare l, z) = _ :=
    (show orbitCoord b (circleSquare l, z) = square x from
    (congrArg (fun a => orbitCoord b (circleSquare l, a)) e.symm).trans (orbitCoord_rotate ..))
  rw [L]; exact P.sq_mem_puncture x k

def region : Set CirclePlane := {x | epsilon ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ P.R ∧ ∀ l, circleSquare l=x.1 → epsilon ≤ ‖x.2-center b P l‖ }

lemma mem_region_iff (v : CirclePlane) :
    v ∈ P.region b ↔ ofComplex (orbitCoord b v) ∈ P.pants.complement := by
  obtain ⟨u, z⟩ := v; change (epsilon ≤ ‖z‖ ∧ ‖z‖ ≤ P.R ∧ _) ↔ _
  rw [P.mem_pants, orbitCoord_mem_puncture, norm_orbitCoord]
  simp only [not_exists, not_and, not_lt]
  have H : 0 < epsilon := by norm_num [epsilon]
  refine and_congr ?_ (and_congr ?_ .rfl) <;> constructor <;> intro h <;> nlinarith only [H, P.R_pos, h, norm_nonneg z]

lemma coord_ne_zero {v : CirclePlane} (p : v ∈ P.region b) : v.2 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num [epsilon]) p.1)

end Profile
end

end OAI.Geometry.ExoticSphere.Lattice.RotatingPants

namespace OAI.Geometry.ExoticSphere.Lattice.RotatingPants

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates
noncomputable section
variable (b : Bool) (u v : Circle) (x : ℝ)

abbrev PuncturedProduct := Circle × puncturedPlane

abbrev puncturedAtlas := circleStructure.prod puncturedPlaneStructure

def inclusion : PuncturedProduct → CirclePlane := Prod.map id Subtype.val

lemma planeCoord_ne_zero (x : PuncturedProduct) : (inclusion x).2 ≠ 0 := puncturedPlane.ne_zero x.2

lemma inclusion_openEmbedding : IsOpenEmbedding inclusion :=
  IsOpenEmbedding.id.prodMap puncturedPlane.2.isOpenEmbedding_subtypeVal

lemma inclusion_local : puncturedAtlas.LocalDiffeo HorizontalFace.circlePlaneAtlas inclusion :=
  SmoothStructure.LocalDiffeo.prod circleStructure.id_local
    (SmoothStructure.localDiffeoAt_inclusion puncturedPlane)

def gluingMatrix : Bool → TorusMatrix
 | true => ⟨0,1,-1,2,rfl⟩
 | false => ⟨0,-1,1,2,rfl⟩

lemma gluingMatrix_apply :
    (gluingMatrix b).act (u, v) = (orientedEquiv b v, (orientedEquiv b u)⁻¹ * circleSquare v) := by
  cases b <;> simp [gluingMatrix, TorusMatrix.act, circleSquare] <;> rw [pow_two]

def logPolarEquiv : ((circleStructure.prod circleStructure).prod realLine).Diffeo puncturedAtlas :=
  (SmoothStructure.prodAssoc circleStructure circleStructure realLine).trans
  (SmoothStructure.prodCongr (P := circleStructure) (Q := circleStructure) (Diffeomorph.refl ..)
      (S := circleStructure.prod realLine) (T := puncturedPlaneStructure)
      Manifold.Surface.logPolarEquiv)

def rotationEquiv : puncturedAtlas.Diffeo puncturedAtlas :=
  RotatingPants.logPolarEquiv.symm.trans ((SmoothStructure.prodCongr
        (P := circleStructure.prod circleStructure) (Q := circleStructure.prod circleStructure)
        (gluingMatrix b).diffeomorph (S := realLine) (T := realLine)
        (Manifold.Gluing.affine 2 0 (by norm_num))).trans RotatingPants.logPolarEquiv)

def logPolar (u v : Circle) (t : ℝ) := RotatingPants.logPolarEquiv ((u, v), t)

lemma rotation_logPolar (x : ℝ) : inclusion (rotationEquiv b (RotatingPants.logPolar u v x)) =
    (orientedEquiv b v, orbitCoord b (inclusion (RotatingPants.logPolar u v x))) := by
  rw [RotatingPants.logPolar, show rotationEquiv b (RotatingPants.logPolarEquiv ((u, v), x)) =
      RotatingPants.logPolarEquiv (((gluingMatrix b).act (u, v)), (2*x+0)) from
    congrArg (fun z : (Circle×Circle)×ℝ => RotatingPants.logPolarEquiv ((gluingMatrix b).act z.1, (Manifold.Gluing.affine 2 0 (by norm_num)) z.2))
      (Diffeomorph.symm_apply_apply RotatingPants.logPolarEquiv ((u, v), x))]
  rw [gluingMatrix_apply]; change (orientedEquiv b v, Manifold.Surface.logPolar ((orientedEquiv b u)⁻¹*circleSquare v, 2*x+0)) =
    (orientedEquiv b v, rotate (orientedEquiv b u)⁻¹ (square (Manifold.Surface.logPolar (v, x))))
  rw [square_logPolar, rotate_logPolar, show x+x = 2*x+0 by ring]

lemma rotation_apply (a : PuncturedProduct) : inclusion (rotationEquiv b a) =
    (orientedEquiv b (normalize (inclusion a).2 (planeCoord_ne_zero a)),
        orbitCoord b (inclusion a)) := by
  obtain ⟨⟨⟨u, v⟩, x⟩, rfl⟩ := RotatingPants.logPolarEquiv.surjective a
  exact (rotation_logPolar b u v x).trans (Prod.ext ((congrArg (fun z : Circle => orientedEquiv b z)
          (normalize_smul v _ (Real.exp_pos x))).symm) rfl)

-- Correction supported near rotating hole.
namespace Profile
variable (P : Profile)

lemma smooth_puncturePhase :
    (planeStructure.restrict (openDisk chartRadius)).SmoothMap circleStructure
      (fun x => normalize (P.puncturePoint x.val) (P.puncture_ne_zero x)) := by
  let f (x : openDisk chartRadius) := ofComplex (P.puncturePoint x.val)
  have h : (planeStructure.restrict (openDisk chartRadius)).LocalDiffeo smoothStructure f :=
    (punctureDisk.affineChart ↑P.d).localDiffeomorph
  intro x; have k : ContMDiffAt smoothStructure.I circleStructure.I ∞ BoundaryDegree.longitude (f x) :=
    BoundaryDegree.contMDiffAt_longitude (ofComplex _) (ofComplex_ne_infty _) (fun e => P.puncture_ne_zero x (isOpenEmbedding_ofComplex.injective e))
  apply (k.comp (f := f) x (IsLocalDiffeomorphAt.contMDiffAt (h x))).congr_of_eventuallyEq
  exact Eventually.of_forall fun y => (BoundaryDegree.longitude_ofComplex (P.puncturePoint y.val)
      (P.puncture_ne_zero y)).symm

lemma exists_phase :
    ∃ Q : RiemannSphere → Circle, smoothStructure.SmoothMap circleStructure Q ∧
      (∀ x : openDisk chartRadius, ‖x.val‖ ≤ thickness.outerRadius →
    Q (P.punctureChart.map x) = normalize (P.puncturePoint x.val) (P.puncture_ne_zero x)) ∧ ∀ x ∉ range P.punctureChart.map, Q x = 1 :=
  BoundaryDegree.extend_on_disk P.punctureChart _ P.smooth_puncturePhase

def phase : RiemannSphere → Circle := P.exists_phase.choose

lemma smooth_phase : smoothStructure.SmoothMap circleStructure P.phase :=
  P.exists_phase.choose_spec.1

lemma phase_puncture :
    ∀ x : openDisk chartRadius, ‖x.val‖ ≤ thickness.outerRadius → P.phase (P.punctureChart.map x) =
      normalize (P.puncturePoint x.val) (P.puncture_ne_zero x) :=
  P.exists_phase.choose_spec.2.1

lemma phase_ends (i : Fin 3) (h : i ≠ 0) (x : openDisk (P.pants.chart i).radius) :
    P.phase ((P.pants.chart i).map x) = 1 := by
  apply P.exists_phase.choose_spec.2.2; rintro ⟨w, W⟩; exact h (P.pants.index_eq_of_map_eq i 0 W.symm)

def signedPhase (v : puncturedPlane) := orientedEquiv b (P.phase (ofComplex v.val))

lemma smooth_signedPhase : puncturedPlaneStructure.SmoothMap circleStructure (P.signedPhase b) :=
  ContMDiff.comp (Diffeomorph.contMDiff (orientedEquiv b)) (ContMDiff.comp P.smooth_phase
      (IsLocalDiffeomorph.contMDiff
    (SmoothStructure.LocalDiffeo.comp (SmoothStructure.localDiffeoAt_inclusion (A := planeStructure) puncturedPlane) localDiffeomorph_ofComplex)))

def adjustedEquiv : puncturedAtlas.Diffeo puncturedAtlas :=
  (rotationEquiv b).trans (BoundaryDegree.smoothFiberRotation (A := puncturedPlaneStructure)
      (P.signedPhase b) (P.smooth_signedPhase b)).symm

lemma adjustedEquiv_apply (a : PuncturedProduct) : inclusion (P.adjustedEquiv b a) =
    (orientedEquiv b (normalize (inclusion a).2 (RotatingPants.planeCoord_ne_zero a)) /
        orientedEquiv b (P.phase (ofComplex (orbitCoord b (inclusion a)))),
        orbitCoord b (inclusion a)) := by
  have k := rotation_apply b a
  change ((rotationEquiv b a).1 / orientedEquiv b
      (P.phase (ofComplex (inclusion (rotationEquiv b a)).2)), (inclusion (rotationEquiv b a)).2) =
    _
  rw [k]; exact Prod.ext (congrArg (· / orientedEquiv b (P.phase (ofComplex (orbitCoord b (inclusion a))))) (Prod.mk.inj k).1) rfl

end Profile
end

end OAI.Geometry.ExoticSphere.Lattice.RotatingPants

namespace OAI.Geometry.ExoticSphere.Lattice.RotatingPants.Profile

open Set Function Metric Filter _root_.Topology TopologicalSpace _root_.Manifold Manifold.Gluing
  Manifold.Surface Manifold.Surface.RiemannSphere Manifold.PuncturedBundle
  Manifold.Surface.Holomorphic
open scoped ContDiff
open Pants CollarWidth Manifold.Surface.Squaring DoubleCover PunctureCenters Manifold.TorusGluing
  HorizontalFace Manifold.Surface.PolarCoordinates CircleProduct
noncomputable section

variable (b : Bool) (P : Profile)

def puncturedInclusion (x : Space P.pants) : PuncturedProduct :=
  (x.1, ⟨P.pants.planeCoord x.2, P.planeCoord_ne_zero x.2⟩)

lemma mem_range_puncturedInclusion (x : PuncturedProduct) :
    x ∈ range P.puncturedInclusion ↔ ofComplex x.2.val ∈ P.pants.complement := by
  constructor
  · rintro ⟨u, rfl⟩; exact planeCoord_mem _ P.infinity_notMem _
  exact fun h => ⟨(x.1, ⟨_, h⟩), Prod.ext rfl (Subtype.ext (affineCoord_ofComplex _))⟩

lemma puncturedInclusion_embedding : IsEmbedding P.puncturedInclusion :=
  IsEmbedding.of_comp_iff inclusion_openEmbedding.1 |>.mp
    (CircleProduct.planeInclusion_closedEmbedding _ P.infinity_notMem).1

lemma puncturedInclusion_local :
    (body P.pants).inner.domain.atlas.LocalDiffeo puncturedAtlas (P.puncturedInclusion ∘
        (body P.pants).inner.f) :=
  fun x => SmoothStructure.cancel_left (inclusion_local _) inclusion_openEmbedding.injective
    (CircleProduct.planeInclusion_local _ P.infinity_notMem x)

def embed : Space P.pants → CirclePlane :=
  inclusion ∘ ((P.adjustedEquiv b).symm ∘ P.puncturedInclusion)

lemma mem_range_embed (x : CirclePlane) : x ∈ range (P.embed b) ↔ x ∈ P.region b := by
  have H (x : PuncturedProduct) :
      P.adjustedEquiv b x ∈ range P.puncturedInclusion ↔ inclusion x ∈ P.region b := by
    rw [P.mem_range_puncturedInclusion, P.mem_region_iff, show (↑((P.adjustedEquiv b x).2) : ℂ) =
        orbitCoord b (inclusion x) from congrArg Prod.snd (P.adjustedEquiv_apply b x)]
  constructor
  · rintro ⟨u, rfl⟩; apply (H ((P.adjustedEquiv b).symm (P.puncturedInclusion u))).mp; rw [Diffeomorph.apply_symm_apply]; exact ⟨_, rfl⟩
  intro k; let v : PuncturedProduct := (x.1, ⟨x.2, P.coord_ne_zero b k⟩)
  obtain ⟨u, e⟩ := (H v).2 k
  exact ⟨u, by unfold embed; rw [comp_apply, comp_apply, e, Diffeomorph.symm_apply_apply]; rfl⟩

lemma embed_mem (u) : P.embed b u ∈ P.region b := (P.mem_range_embed b _).1 (mem_range_self u)

theorem embed_closedEmbedding : IsClosedEmbedding (P.embed b) := by
  have h :=
    inclusion_openEmbedding.1.comp ((P.adjustedEquiv b).symm.toHomeomorph.isEmbedding.comp
        P.puncturedInclusion_embedding)
  have e : IsEmbedding (embed b P) := h
  exact e.continuous.isClosedEmbedding e.injective

theorem embed_local :
    (body P.pants).inner.domain.atlas.LocalDiffeo HorizontalFace.circlePlaneAtlas
      (P.embed b ∘ (body P.pants).inner.f) :=
  SmoothStructure.LocalDiffeo.comp (SmoothStructure.LocalDiffeo.comp P.puncturedInclusion_local
      (P.adjustedEquiv b).symm.isLocalDiffeomorph) inclusion_local

theorem embed_eq (x : CirclePlane) (k : x.2 ≠ 0) (u : Space P.pants)
    (s : ofComplex (orbitCoord b x) = u.2.val) (t : orientedEquiv b (normalize x.2 k) /
        orientedEquiv b (P.phase u.2.val) = u.1) :
    P.embed b u = x := by
  let a : PuncturedProduct := (x.1, ⟨x.2, k⟩); have A : inclusion a = x := rfl
  have I : P.adjustedEquiv b a = P.puncturedInclusion u := by
    apply inclusion_openEmbedding.injective; rw [P.adjustedEquiv_apply]
    apply Prod.ext
    · change orientedEquiv b (normalize x.2 k) / orientedEquiv b (P.phase (ofComplex (orbitCoord b x))) = u.1; rw [s]; exact t
    exact isOpenEmbedding_ofComplex.injective
      (s.trans (P.pants.ofComplex_planeCoord P.infinity_notMem u.2).symm)
  exact congrArg inclusion ((congrArg (P.adjustedEquiv b).symm I).symm.trans
      (Diffeomorph.symm_apply_apply ..))

lemma embed_collar_eq (x : CirclePlane) (k : x.2 ≠ 0) (i u t)
    (s : ofComplex (orbitCoord b x) = (P.pants.chart i).collar (u.2, Band.pos t))
    (a : orientedEquiv b (normalize x.2 k) / orientedEquiv b
        (P.phase ((P.pants.chart i).collar (u.2, Band.pos t))) = u.1) :
    P.embed b (collar P.pants i u t) = x := P.embed_eq b x k _ s a

-- Direction and depth of q-wall. All tilt corrections exact over the chosen collars.
def punctureCoord (u : Manifold.TorusModel.Torus) (x : Band) :=
  rotate (orientedEquiv b u.1) (P.puncturePoint (diskWidth.annulusChart (u.2, x)).val)

lemma punctureCoord_eq (u : Manifold.TorusModel.Torus) (x : Band) :
    punctureCoord b P u x = finiteCoord (P.center b u.1) (u.2*orientedEquiv b u.1) x := by
  unfold punctureCoord puncturePoint; rw [rotate_add, rotate_real]; change P.center b u.1 + rotate _ (scaledCollar thickness epsilon u.2 x) = _
  rw [rotate_scaledCollar, mul_comm]; rfl

lemma embed_puncture (u : Manifold.TorusModel.Torus) (v : Half) :
    P.embed b (collar P.pants 0 u v) = (circleSquare u.1, finiteCoord (P.center b u.1)
        (u.2*orientedEquiv b u.1) (Band.pos v)) := by
  rw [← P.punctureCoord_eq]
  let x : openDisk chartRadius := diskWidth.annulusChart (u.2, Band.pos v); let y : puncturedPlane := ⟨P.puncturePoint x.val, P.puncture_ne_zero x⟩
  have t : ‖x.val‖ ≤ thickness.outerRadius := (thickness.norm_outward_lt (u.2, Band.pos v)).le
  refine P.embed_collar_eq b _ (rotate_ne_zero (orientedEquiv b u.1) y.val
      (puncturedPlane.ne_zero y)) 0 u v ?_ ?_
  · exact congrArg ofComplex (orbitCoord_rotate ..)
  change orientedEquiv b (normalize (rotate _ y.val) _) / orientedEquiv b
    (P.phase (P.punctureChart.map x)) = _
  rw [normalize_rotate (orientedEquiv b u.1) y, P.phase_puncture _ t]
  rw [orientedEquiv_mul, orientedEquiv_involutive, mul_div_cancel_right]

-- Away from q, no corrections. height functions.
def baseAngle (b : Bool) (th k : Circle) := orientedEquiv b (circleSquare th * k⁻¹)

lemma orbitCoord_radial (a r : Circle) (x : ℝ) (v : Band) :
    orbitCoord b (Profile.baseAngle b a r, scaledCollar thickness x a v) = scaledCollar double
      (x^2) r v := by
  have h :
      square (scaledCollar thickness x a v) = scaledCollar double (x^2) (circleSquare a) v := by
    change square (x • Manifold.Surface.logPolar (a, thickness.width*v.val)) =
      x^2 • Manifold.Surface.logPolar (_, _)
    have H : thickness.width*v.val+thickness.width*v.val = double.width*v.val := by dsimp only [double]; ring
    have k : square (Manifold.Surface.logPolar (a,thickness.width*v.val)) = double.outward (circleSquare a,v) := by unfold CollarWidth.outward; rw [square_logPolar]; exact congrArg Manifold.Surface.logPolar (Prod.ext rfl H)
    rw [real_smul_eq_mul, real_smul_eq_mul, Complex.ofReal_pow, square, mul_pow]; exact congrArg ((x : ℂ)^2*·) k
  change rotate (orientedEquiv b (Profile.baseAngle b a r))⁻¹ (square (scaledCollar ..)) = _
  rw [h, rotate_scaledCollar, Profile.baseAngle, orientedEquiv_involutive]; group

lemma phase_radial {x : RiemannSphere} (H : P.phase x = 1) (u : Circle) (t : Band) (r : ℝ)
    (h : 0 < r) :
    orientedEquiv b (normalize (scaledCollar thickness r (orientedEquiv b u) t)
        (scaledCollar_ne_zero _ _ _ _ h)) / orientedEquiv b (P.phase x) = u := by
  rw [normalize_scaledCollar thickness r (orientedEquiv b u) t h, orientedEquiv_involutive, H]; cases b <;> simp

lemma embed_inner (u : Manifold.TorusModel.Torus) (t : Half) :
    P.embed b (collar P.pants 1 u t) = (Profile.baseAngle b (orientedEquiv b u.1) u.2,
        scaledCollar thickness epsilon (orientedEquiv b u.1) (Band.pos t)) := by
  let v : Band := Band.pos t
  refine P.embed_collar_eq b _ (scaledCollar_ne_zero thickness epsilon _ v epsilon_pos) 1 u t ?_ ?_
  · exact (congrArg ofComplex (orbitCoord_radial b _ _ _ _)).trans
      (((affine_collar innerDisk 0 u.2 v).trans (congrArg ofComplex (zero_add _))).symm)
  exact P.phase_radial b (P.phase_ends 1 (by decide) ((P.pants.chart 1).annulusMap (u.2, v))) u.1 v
    epsilon epsilon_pos

lemma embed_outer (u : Manifold.TorusModel.Torus) (t : Half) : P.embed b (collar P.pants 2 u t) =
      (Profile.baseAngle b (orientedEquiv b u.1) u.2⁻¹, scaledCollar thickness P.R
          (orientedEquiv b u.1) (Band.neg t)) := by
  let v : Band := Band.pos t
  refine P.embed_collar_eq b _ (scaledCollar_ne_zero thickness P.R _ _ P.R_pos) 2 u t ?_ ?_
  · change ofComplex (orbitCoord b (Profile.baseAngle b (orientedEquiv b u.1) u.2⁻¹, _)) =
      P.outerDisk.infinityChart.collar (u.2, Band.pos t)
    rw [orbitCoord_radial, reciprocal_collar]; dsimp only [outerDisk, doubleRound]; rw [inv_inv]; rfl
  exact P.phase_radial b (P.phase_ends 2 (by decide) ((P.pants.chart 2).annulusMap (u.2, v))) u.1 _
    P.R P.R_pos

end

end OAI.Geometry.ExoticSphere.Lattice.RotatingPants.Profile
