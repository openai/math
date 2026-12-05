module

public import OAI.AlgebraicTopology.AugmentedSingular.TopDegree
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import OAI.AlgebraicTopology.AugmentedSingular.EulerOpenCover
public import OAI.AlgebraicTopology.AugmentedSingular.LowDegrees
public import OAI.AlgebraicTopology.FaceSystem.CoefficientChange

namespace OAI

@[expose] public section

/-!
Local orientation and homology of compact simply connected four-manifolds.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.LocalHomology
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension LinearMap Manifold OpenPartialHomeomorph
universe u
variable {k : Type u} [CommRing k] {X E H : Type*} [TopologicalSpace X] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ModelWithCorners ℝ E H) [I.Boundaryless] [ChartedSpace H X]
    [FiniteDimensional ℝ E] {n m : ℕ}
include I
lemma atlas_of_chartedSpace (e : Module.finrank ℝ E = m) : EuclideanAtlas X m := by
 intro x
 let L : OpenPartialHomeomorph X E := {
    __ := extChartAt I x
    open_source := isOpen_extChartAt_source x
    open_target := isOpen_extChartAt_target x
    continuousOn_toFun := continuousOn_extChartAt x
    continuousOn_invFun := continuousOn_extChartAt_symm x }
 have hx : x ∈ L.source := mem_extChartAt_source _
 obtain ⟨r, hr, t⟩ := Metric.mem_nhds_iff.mp (L.open_target.mem_nhds (L.map_source hx))
 let B := L x
 let P : OpenPartialHomeomorph E X := (univBall B r).trans L.symm
 have G : P.source = Set.univ := eq_univ_of_forall (fun y =>
     ⟨by simp, t ((univBall_target B hr) ▸ ((univBall B r).map_source (by simp)))⟩)
 let l : EuclideanSpaceModel m ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [e]; simp [EuclideanSpaceModel])
 have W : IsOpenEmbedding (P ∘ l) := (P.isOpenEmbedding G).comp l.toHomeomorph.isOpenEmbedding
 refine ⟨⟨P ∘ l, W.continuous⟩, W, 0,?_⟩; change L.symm (univBall B r (l 0)) = x; rw [map_zero, univBall_apply_zero, L.left_inv hx]
end AlgebraicTopology.AugmentedSingular.LocalHomology

end
end
end OAI

/-! A closed simply connected four-manifold of Euler characteristic two has the integral homology of a four-sphere. -/

namespace OAI

@[expose] public section

/-!
# Homology characterization

For χ=2, gives conditions on homology needed in the 4-manifold argument. All ordinary `homology`
degrees as in `OAI.AlgebraicTopology.AugmentedSingular.Complex`, including H₀ unreduced.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.FourManifold
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex LocalHomology Suspension LinearMap
open scoped unitInterval
universe u
variable {X : Type u} [TopologicalSpace X]
structure IntegralHomologySphere (X : Type u) [TopologicalSpace X] : Prop where
  zero : Nonempty (homology ℤ X 0 ≃ₗ[ℤ] ℤ)
  four : Nonempty (homology ℤ X 4 ≃ₗ[ℤ] ℤ)
  vanishes : ∀ n, n ≠ 0 → n ≠ 4 → Subsingleton (homology ℤ X n)
  orientation (p : X) : Bijective (show homology ℤ X 4 → (relativeComplex ℤ {p}).H 5 from (awayFrom ℤ {p}).quotientMap.homologyMap 5)

variable [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
variable (P : EuclideanAtlas X 4) (e : HasEulerCharacteristic ℚ X 2)
include P e
lemma rational_H2_vanishes : (chain ℚ X).Vanishes 3 := by
  let l := chain ℚ X; have V : l.HasEulerCharacteristic (-1) := e
  have h₀ (n) (v : l.Vanishes n) : Module.finrank ℚ (l.H n) = 0 := by let _ := vanishes_iff.mp v; exact Module.finrank_zero_of_subsingleton
  let _ := V.finite 3
  have a : ∀ i ≥ 6, l.Vanishes i := fun i h => vanishes_above_dimension P (by omega)
  have b : Module.finrank ℚ (l.H 5) = 1 := (Nonempty.some (top_homology_rank_one (k := ℚ) P (by omega))).finrank_eq.trans (Module.finrank_self ℚ)
  have W : l.partialEulerSum 5 = -(Module.finrank ℚ (l.H 3) : ℤ)-1 := by
    repeat rw [partialEulerSum]
    rw [h₀ 0 Suspension.vanishes_augmentation_of_nonempty, h₀ 1 Paths.vanishes_reduced_zero, h₀ 2 Paths.vanishes_first_homology, h₀ 4 (vanishes_below_top_degree P (by omega)), b]
    push_cast; ring
  apply vanishes_iff.mpr; apply (Module.finrank_zero_iff (R := ℚ) (M := l.H 3)).mp; have q := HasEulerCharacteristic.unique V (HasEulerCharacteristic.of_vanishing_above (n := 5) a V.finite); rw [W] at q; omega
lemma concentrated_degree_four : (chain ℤ X).RankOneAt 5 := by
 refine ⟨fun n h => ?_, top_homology_rank_one P (by omega)⟩
 rcases lt_or_gt_of_ne h with l|l
 · interval_cases n
   · exact Suspension.vanishes_augmentation_of_nonempty
   · exact Paths.vanishes_reduced_zero
   · exact Paths.vanishes_first_homology
   · exact (singular X).integral_vanishing (rational_H2_vanishes P e) (fun _ _ => vanishes_below_top_degree P (by omega))
   exact vanishes_below_top_degree P (by omega)
 exact vanishes_above_dimension P l

-- emit criterion with no classification theorem built in
theorem homology_sphere_of_euler_two : IntegralHomologySphere X where
 zero := Paths.hom0
 four := (concentrated_degree_four P e).rank_one
 orientation p := bijective_orientation_map P (by omega) p
 vanishes n h p := by
   cases n with
   | zero => contradiction
   | succ i => exact (vanishes_iff (n := i+2)).mp ((concentrated_degree_four P e).vanishes_elsewhere (i+2) (by omega))
end AlgebraicTopology.AugmentedSingular.FourManifold

end

end

end OAI
