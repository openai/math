module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath -- internal
import Mathlib.Analysis.Normed.Affine.AddTorsor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Uniform bound for transport on a compact window
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Ray (Phase event)
open Set Filter Topology Metric
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L : LinearEq ι}

/-- On a fixed compact set of regular points, transport is uniformly
bounded for rays staying there. -/
public theorem weight_bounded {K : Set (X 4)}
    (hK : IsCompact K) (hr : COn 2 L K) (hg : ∀ x ∈ K, (L.prin x).Good)
    (j : ℝ) (e : Bool) :
    ∃ C, ∀ {s t : ℝ} {z : Phase 3}, Track L e s t z →
      (∀ r ∈ uIcc s t, event r (traj L.prin e s r z) ∈ K) →
      ‖weightedTransport L e j s t z‖ ≤ C := /-impl-/ by
  -- Uniform short-time bound from continuity at zero-length segments.
  have small : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ y ∈ K ×ˢ (sphere 0 1 : Set (X 3)),
      weightedTransport L e j (y.1 0) (y.1 0 + a) (y.1.tail, y.2) ∈ closedBall 1 1 := by
    apply eventually_all_compact (hK.prod (isCompact_sphere ..))
    rintro ⟨x, ξ⟩ ⟨hx, hξ⟩
    let z : Phase 3 := (x.tail, ξ)
    have hx' : event (x 0) z ∈ K := by simpa [Ray.event, z] using hx
    have hz : z.2 ≠ 0 := ne_of_mem_sphere hξ one_ne_zero
    have tr : Track L e (x 0) (x 0) z :=
      ⟨RayPath.self e hz (hr _ hx').fst (hg _ hx'),
        by simpa [traj_self] using! (hr _ hx').of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)⟩
    let p (a : ℝ × (X 4 × X 3)) := (a.2.1 0, a.2.1 0 + a.1, a.2.1.tail, a.2.2)
    have cp : Tendsto p (𝓝 (0, x, ξ)) (𝓝 (x 0, x 0, z)) := by
      rw [show (x 0, x 0, z) = p (0, x, ξ) by simp [p, z]]
      exact (show Continuous p by unfold p; fun_prop).continuousAt
    apply ((tr.weight_cAt tr.c2 tr.reg j).continuousAt.tendsto.comp cp).eventually
    rw [weight_self _ _ _ _ hz]
    exact closedBall_mem_nhds _ one_pos
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp small

  -- Iterate, splitting longer segments in half.
  have step (n : ℕ) :
      ∃ B, IsCompact B ∧ ∀ {s t : ℝ} {z : Phase 3}, Track L e s t z →
        (∀ r ∈ uIcc s t, event r (traj L.prin e s r z) ∈ K) →
        dist s t < 2^n * δ → weightedTransport L e j s t z ∈ B := by
    induction n with
    | zero =>
      refine ⟨_, isCompact_closedBall 1 1, fun {s t z} ht hstay hst => ?_⟩
      have hx : event s z ∈ K := by simpa [traj_self] using hstay s left_mem_uIcc
      have hpos := norm_pos_iff.mpr ht.start_ne
      have hn : ‖z.2‖⁻¹ • z.2 ∈ sphere 0 1 := by simp [norm_smul, hpos.ne']
      rw [← ht.weight_dil (inv_pos.mpr hpos)]
      have hd : dist (t-s) 0 < δ := by
        rw [dist_zero_right, ← dist_eq_norm_sub, dist_comm]
        simpa only [pow_zero, one_mul] using hst
      simpa [Ray.event] using! hb hd (event s z, ‖z.2‖⁻¹ • z.2) ⟨hx, hn⟩
    | succ n ih =>
      obtain ⟨B, hB, step⟩ := ih
      refine ⟨_, hB.mul hB, fun {s t z} ht hstay hst => ?_⟩
      have hw : midpoint ℝ s t ∈ uIcc s t :=
        (convex_Icc ..).midpoint_mem left_mem_uIcc right_mem_uIcc
      have hd : ‖(2 : ℝ)‖⁻¹ * dist s t < 2^n * δ := by
        rw [Real.norm_of_nonneg (by norm_num), inv_mul_lt_iff₀ (by norm_num)]
        rwa [pow_succ', mul_assoc] at hst
      have hs := ht.mono hw
      rw [← hs.weight_change ht]
      apply Set.mul_mem_mul
      · refine step (hs.change ht) (fun r hr => ?_) (by rwa [dist_midpoint_right])
        have hrs := uIcc_subset_uIcc hw right_mem_uIcc hr
        rw [hs.toRayPath.traj_change (ht.mono hrs).toRayPath]
        exact hstay r hrs
      · exact step hs (fun r hr => hstay _ (uIcc_subset_uIcc_left hw hr))
          (by rwa [dist_left_midpoint])
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (diam K / δ) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨B, hB, step⟩ := step n
  obtain ⟨C, _, hC⟩ := hB.isBounded.exists_pos_norm_le
  refine ⟨C, fun ht hstay => hC _ (step ht hstay (lt_of_le_of_lt ?_ ((div_lt_iff₀ hδ).mp hn)))⟩
  have hd := dist_le_diam_of_mem hK.isBounded
    (hstay _ left_mem_uIcc) (hstay _ right_mem_uIcc)
  exact ((dist_le_pi_dist _ _ 0).trans hd : _)

/-- For time-periodic equations, uniform over bounded nonnegative durations
and rays staying in a spatial window. -/
public theorem weight_bounded_periodic {K : Set (X 3)}
    (hK : IsCompact K) (hr : COn 2 L {x | x.tail ∈ K})
    (hg : ∀ x, x.tail ∈ K → (L.prin x).Good)
    {P : ℝ} (hP : 0 < P) (hp : Function.Periodic L (X.cons P 0)) (j d : ℝ) :
    ∃ C ≥ 0, ∀ {e : Bool} {s t : ℝ} {z : Phase 3}, Track L e s t z →
      (∀ r ∈ uIcc s t, (traj L.prin e s r z).1 ∈ K) →
      s ≤ t → t ≤ s+d → ‖weightedTransport L e j s t z‖ ≤ C := /-impl-/ by
  let U := (X.consEquiv 3) '' (Icc 0 (P+d) ×ˢ K)
  have hc : IsCompact U :=
    (isCompact_Icc.prod hK).image (X.consEquiv 3).continuous
  have hu {x} (hx : x ∈ U) : x.tail ∈ K := by
    obtain ⟨⟨t, y⟩, hy, rfl⟩ := hx
    change (X.cons t y).tail ∈ K
    simpa using hy.2
  choose C hb using weight_bounded hc (fun x hx => hr _ (hu hx)) (fun x hx => hg _ (hu hx)) j
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨max 0 B, le_max_left .., fun {e s t z} ht hstay hst hd => ?_⟩
  obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hP s 0).exists
  rw [zero_add] at hn
  let a := n • P
  have hp' : Function.Periodic L (X.cons a 0) := by
    have eq : X.cons a (0 : X 3) = n • X.cons P 0 := by
      simpa only [Prod.smul_mk, smul_zero] using! map_zsmul (X.consEquiv 3) n (P, 0)
    exact eq.symm ▸ hp.zsmul n
  rw [← (ht.period hp').2.2 j]
  refine (hb e (ht.period hp').1 ?_).trans (le_max_of_le_right (hB (mem_range_self _)))
  intro u
  obtain ⟨r, rfl⟩ : ∃ r, r+a = u := ⟨_, sub_add_cancel _ _⟩
  rw [uIcc_of_le (add_le_add_left hst _)]
  rintro ⟨h₁, h₂⟩
  have hr' : r ∈ uIcc s t := by simpa [uIcc_of_le hst] using And.intro h₁ h₂
  rw [((ht.mono hr').period hp').2.1]
  have hub : t+a ≤ P+d := by
    calc
      _ ≤ s+d+a := add_le_add_left hd a
      _ = s+a+d := add_right_comm ..
      _ ≤ _ := add_le_add_left hn.2.le d
  exact ⟨(_, _), ⟨⟨hn.1.trans h₁, h₂.trans hub⟩, hstay r hr'⟩, rfl⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
