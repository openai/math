module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.GeometricTopology.InvarianceOfDomain.AntipodalMaps

namespace OAI

@[expose] public section

/-!
Invariance of domain in Euclidean coordinates, using the obstruction to extending an odd map.
-/
namespace GeometricTopology.InvarianceOfDomain
open Function Set Topology TopologicalSpace Filter Metric ContinuousMap
open AlgebraicTopology AugmentedSingular AugmentedComplex AugmentedComplex.Subcomplex Suspension
open scoped unitInterval

set_option autoImplicit false
noncomputable section
variable {n : ℕ}

def differenceMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(I × X, Y))
    (t : I) : C(X, Y) :=
  ⟨fun x => f (t, x), by fun_prop⟩
theorem homotopic_endpoints {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(I × X, Y)) :
    Homotopic (differenceMap f 0) (differenceMap f 1) := ⟨ ⟨f, fun _ => rfl, fun _ => rfl⟩ ⟩

local notation "E"=> Suspension.EuclideanSpaceModel n
local notation "Y"=> Punct (0:E)
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 400000 in
/-- Directly in our standard coordinates. The center image contains a neighborhood. -/
theorem image_closedBall_mem_nhds (f : E → E) (x : E) (r : ℝ) (e : 0<r)
    (c : ContinuousOn f (closedBall x r))
    (u : InjOn f (closedBall x r)) : f '' closedBall x r ∈ 𝓝 (f x) := by
  let C := closedBall x r; let K := Metric.sphere x r
  have o : f x ∉ f '' K := by
    rintro ⟨y, t, v⟩; rw [u (sphere_subset_closedBall t) (mem_closedBall_self e.le) v] at t
    exact (ne_of_gt e) (by simpa using Eq.symm (mem_sphere.mp t))
  obtain ⟨s, w, i⟩ := Metric.mem_nhds_iff.mp ((((isCompact_sphere x r).image_of_continuousOn
    (c.mono sphere_subset_closedBall)).isClosed).compl_mem_nhds o)
  refine mem_of_superset (ball_mem_nhds _ w) (fun y l => ?_)
  by_contra a
  let z (y : Y) := (r/‖y.val‖) • y.val
  have h (y : Y) : ‖z y‖= r := by
    have t := norm_pos_iff.mpr (show y.val ≠ 0 from y.prop)
    exact (norm_smul_of_nonneg (div_nonneg e.le t.le) y.val).trans (div_mul_cancel₀ _ t.ne')
  have v : Continuous z := (continuous_const.div₀ (continuous_norm.comp continuous_subtype_val)
    (fun u : Y => norm_ne_zero_iff.mpr u.prop)).smul continuous_subtype_val
  let f0 (y : Y) := x+z y
  have Z (y) : f0 y∈ K := by rw [mem_sphere,dist_eq_norm]; simp [f0,h] -- let
  let A (t : I) (y : Y) := x - (t : ℝ) • z y
  have B (t : I) y : dist (A t y) x = t.val*r := by
    rw [dist_eq_norm, show A t y-x = -(t.val • z y) by unfold A; abel, norm_neg, norm_smul_of_nonneg t.prop.1, h]
  have D (t y) : A t y ∈ C := by apply le_trans (B t y).le; simpa using mul_le_mul_of_nonneg_right t.prop.2 e.le
  have U : Continuous (f ∘ f0) := c.comp_continuous (continuous_const.add v) fun y => sphere_subset_closedBall (Z y)
  let F1 : C(I × Y, Y) := {
    toFun q := ⟨f (f0 q.2)- f (A q.1 q.2), fun x_ => ?nn⟩
    continuous_toFun := ((U.comp continuous_snd).sub (c.comp_continuous (show
       Continuous (fun q : I × Y => A q.1 q.2) from by unfold A; fun_prop) (fun y => D ..))).subtype_mk _ }
  case nn =>
    have m := sub_eq_zero.mp (mem_singleton_iff.mp x_)
    have k := u (sphere_subset_closedBall (Z q.2)) (D ..) m
    replace k : (1+(q.1 : ℝ)) • z q.2 = 0 := by
      apply add_left_cancel (a := x); rw [add_smul, one_smul,← add_assoc]; change x+_ = _ at k; rw [k]; simp [A]

    exact (norm_ne_zero_iff.mp (by rw [h]; exact e.ne')) ((smul_eq_zero.mp k).resolve_left (add_pos_of_pos_of_nonneg zero_lt_one q.1.prop.1).ne')
  have other (x : Y) : z ((antipodal _).map x) = - z x := by change (r/‖-x.val‖) • (-x.val) = _; rw [norm_neg, smul_neg]
  obtain ⟨H, hH⟩ := odd_degree (differenceMap F1 1) (fun t => by
    apply Subtype.ext; change f (x+_) - f (x-(1 : I).val • _) = -(f (x+z t)- f (x-(1 : I).val • _)); rw [other]; simp; rw [← sub_eq_add_neg])
  let point (t : I) := t.val • (y-f x) + f x
  have inside (t : I) : point t ∈ ball (f x) s := by
    unfold point; rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul_of_nonneg t.prop.1, ← dist_eq_norm];
    apply lt_of_le_of_lt _ (mem_ball.mp l)
    simpa using mul_le_mul_of_nonneg_right t.prop.2 (show 0 ≤ dist y (f x) from dist_nonneg)
  let G : C(I × Y, Y) := {
    toFun q := ⟨f (f0 q.2)-point q.1, fun t => i (inside q.1) ⟨f0 q.2, Z q.2, sub_eq_zero.mp t⟩⟩
    continuous_toFun := ((U.comp continuous_snd).sub (show Continuous (fun q : I × Y => point q.1) from by unfold point; fun_prop)).subtype_mk _ }
  let T : C(Y, C) := ⟨fun y => ⟨f0 y, sphere_subset_closedBall (Z y)⟩, (continuous_const.add v).subtype_mk _⟩
  let R : C(↥C, Y) := {
    toFun q := ⟨f q.val-y, fun t => a ⟨q.val, q.prop, sub_eq_zero.mp t⟩⟩
    continuous_toFun := ((continuousOn_iff_continuous_domRestrict.mp c).sub continuous_const).subtype_mk _ }
  have k : (mapChains (differenceMap F1 1)).homologyMap (k:=ModTwo) n= (mapChains R).homologyMap n ∘ₗ (mapChains T).homologyMap n := by
    rw [← map_eq_of_homotopic (homotopic_endpoints F1), show differenceMap F1 0 = differenceMap G 0 from ContinuousMap.ext (fun t => ?_), map_eq_of_homotopic (homotopic_endpoints G),
      ← Hom.homologyMap_comp, map_comp, show differenceMap G 1 = R.comp T from ContinuousMap.ext (fun t => ?_)]
    · apply Subtype.ext; change f _-point 1 = f (f0 t)-y; congr; simp [point]
    · apply Subtype.ext; change f _-f (A 0 t) = f (f0 t)-point 0; simp [A, point]
  let _ : ContractibleSpace ↥C := (convex_closedBall x r).contractibleSpace
    ⟨x, mem_closedBall_self e.le⟩
  apply hH; rw [k, LinearMap.comp_apply, vanishes_iff_zero.mp Suspension.contractible_vanishes ((mapChains T).homologyMap n H), map_zero]

section
variable {X J : Type*} [NormedAddCommGroup X] [NormedAddCommGroup J]
  [NormedSpace ℝ X] [NormedSpace ℝ J] [FiniteDimensional ℝ X] [FiniteDimensional ℝ J]

/-- Invariance of domain, on any open set in E-coordinates. -/
theorem open_eqdim (d : Module.finrank ℝ X = Module.finrank ℝ J) {W : Set X} {f : X → J}
    (h : ContinuousOn f W) (i : InjOn f W)
    (o : IsOpen W) : IsOpen (f '' W) := by
  let n := Module.finrank ℝ X
  let U := (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ X = Module.finrank ℝ (Suspension.EuclideanSpaceModel n)
    from by simp [Suspension.EuclideanSpaceModel, n])).toHomeomorph
  let V := (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ J = Module.finrank ℝ (Suspension.EuclideanSpaceModel n)
    from by simp [Suspension.EuclideanSpaceModel, n, d])).toHomeomorph
  rw [← V.isOpen_image, isOpen_iff_mem_nhds]; rintro _ ⟨_, ⟨x, t, rfl⟩, rfl⟩
  let A := U.symm ⁻¹' W
  have v : A ∈ 𝓝 (U x) := ((o.preimage U.symm.continuous).mem_nhds (by simpa using t))
  obtain ⟨ε, e, b⟩ := Metric.mem_nhds_iff.mp v
  have c := (closedBall_subset_ball (half_lt_self e)).trans b
  let g := ⇑V ∘ f ∘ ⇑U.symm
  have k := image_closedBall_mem_nhds g (U x) (ε/2) (half_pos e) (V.continuous.comp_continuousOn
    (h.comp U.symm.continuous.continuousOn c)) (V.injective.injOn.comp
    (i.comp U.symm.injective.injOn c) (Set.mapsTo_univ ..))
  rw [show V (f x) = g (U x) by simp [g]]
  exact mem_of_superset k (image_subset_iff.mpr fun y m => mem_image_of_mem _ (mem_image_of_mem _ (c m)))
end

end
end GeometricTopology.InvarianceOfDomain

end

end OAI
