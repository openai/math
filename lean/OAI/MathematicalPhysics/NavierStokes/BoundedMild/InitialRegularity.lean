module

public import OAI.MathematicalPhysics.NavierStokes.BoundedMild.SpatialIncrements
import OAI.Analysis.HeatKernel.KernelOperators.Anisotropic
import OAI.Analysis.Calculus.JetBounds.HolderComposition

/-!
# Propagation of spatial regularity to the initial slice

For data with bounded continuous derivatives through order k, the classical
velocity has uniformly bounded k-jets on every closed interval from zero
inside its lifespan. In the induction step the free heat increment is
uniformly Lipschitz at time zero. On a short interval the Duhamel increment
contributes at most half the proposed bound.
-/

open OAI.Analysis Calculus.JetBounds HeatKernel
open NormEstimates VectorCalculus

public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.BoundedMild

open Set _root_.MeasureTheory Filter
open scoped ContDiff Topology FastNormed FastVector FastLp

open Increments

attribute [local irreducible] oseen

local notation "J(" k ", " f ", " A ")" => JetBoundOn k 1 1 f univ A
local notation "χ" => (-1 / 2 : ℝ)

variable {k : ℕ} {ν A B T t : ℝ} {f : Leb ⊤ R3} {a : R3 → R3}

theorem velocity_zero (hν : 0 < ν) (ae : a =ᵐ[volume] f) (hc : Continuous a) :
    velocity ν f 0 = a := by
  unfold velocity
  rw [solution_zero hν]
  exact coe_contRep_eq ae.symm hc

theorem velocity_ae_nonneg (hν : 0 < ν) (ae : a =ᵐ[volume] f) (hc : Continuous a)
    (ht : 0 ≤ t) (hl : t < lifespan ν f) : velocity ν f t =ᵐ[volume] solution ν f t := by
  rcases ht.eq_or_lt with rfl | pos
  · rw [velocity_zero hν ae hc, solution_zero hν]
    exact ae
  · exact velocity_ae hν ⟨pos, hl⟩

lemma initial_step (hν : 0 < ν) (ae : a =ᵐ[volume] f) (hT : T < lifespan ν f)
    (hB : 0 ≤ B) (ha : J(k + 1, a, B))
    (jet : ∀ t ∈ Ioc 0 T, J(k, velocity ν f t, A)) :
    ∃ δ > 0, ∃ C, ∀ t ∈ Ioc 0 (min δ T), J(k + 1, velocity ν f t, C) := by
  let F := (k + 1 : ℝ) * B
  have hF : 0 ≤ F := by positivity
  obtain ⟨K, HK⟩ := duhamel k hν A
  obtain ⟨δ, cost, pos⟩ := (((tendsto_rpow_neg_nhdsGT_zero (by norm_num : χ < 0)).eventually
    (eventually_ge_atTop (2 * K))).and self_mem_nhdsWithin).exists
  have dp := Real.rpow_pos_of_pos pos χ
  have get {r} (hr : r ∈ Ioc 0 (min δ T)) := jet r ⟨hr.1, hr.2.trans (min_le_right ..)⟩
  have time {r} (hr : r ∈ Ioc 0 (min δ T)) : r ∈ positiveTimes ν f :=
    ⟨hr.1, (EReal.coe_le_coe_iff.mpr (hr.2.trans (min_le_right ..))).trans_lt hT⟩
  refine ⟨δ, pos, A + 2 * F, fun t ht => recover (get ht)
    ((slice hν (time ht)).of_le (nat_le_infty _)) (by positivity) fun h => ?_⟩
  let P (C) := ∀ s ∈ Ioc 0 (min δ T), J(k, delta h (velocity ν f s), C)
  have price : AbsorptionTest P := .all fun _ => .all fun _ => JetBoundOn.priceTest
  suffices ph : P (2 * (F * ‖h‖)) by rw [mul_assoc]; exact ph t ht
  refine price.absorb_half ⟨A + A, fun _ hs => ((get hs).shift h).sub (get hs)⟩ ?_
  intro C larger hp s hs
  have hC : 0 < C := lt_of_le_of_lt (by positivity) larger
  have bal := balance hν le_rfl hs.1 (time hs) ((solution_zero hν f).symm ▸ ae)
  rw [show velocity ν f s = heat (ν * (s - 0)) a -
    (fun x => ∫ r in Ioo 0 s, source ν (velocity ν f) s r x) from funext fun x => (bal x).eq,
    delta_sub]
  have bc : BoundedContDiff (k + 1) a := ⟨_, ha⟩
  have free : J(k + 1, heat (ν * (s - 0)) a, B) := by
    rw [← anisoHeat_scalar (bc.order (Nat.zero_le _)) (mul_pos hν (sub_pos.mpr hs.1)).le]
    exact anisoHeat_jetOn bc ha _
  refine (increment free h).sub
    ((HK hs.1 (fun x => (bal x).integrable) (B := C / δ ^ χ) ?_).weaken ?_)
  · intro r hr
    have hi : r ∈ Ioc 0 (min δ T) := ⟨hr.1, hr.2.le.trans hs.2⟩
    refine ⟨get hi, (hp r hi).weaken ?_⟩
    rw [sub_zero, div_mul_eq_mul_div, le_div_iff₀ dp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr.1
      (hi.2.trans (min_le_left ..)) (by norm_num)) hC.le
  · rw [← mul_div_assoc, div_le_div_iff₀ dp zero_lt_two, mul_right_comm, mul_comm C]
    exact mul_le_mul_of_nonneg_right (by rwa [mul_comm]) hC.le

/-- Persistence of bounded spatial derivatives. -/
theorem bc_velocity_initial (hν : 0 < ν) (ae : a =ᵐ[volume] f) (ha : BoundedContDiff k a)
    (hT : T < lifespan ν f) : ∃ C, ∀ t ∈ Icc 0 T, J(k, velocity ν f t, C) := by
  induction k with
  | zero =>
    obtain ⟨C, h⟩ := (solves hν hT).bdd
    refine ⟨C, fun t ht x _ => ⟨?_, ?_⟩⟩
    · exact (contDiff_zero.mpr (continuous_velocity ..)).contDiffAt
    · rw [jetNorm_zero_order]
      exact (norm_velocity_le ..).trans (h ht)
  | succ k ih =>
    obtain ⟨A, jet⟩ := ih (ha.order (Nat.le_succ _))
    obtain ⟨B, hb⟩ := ha
    obtain ⟨δ, pos, C, early⟩ := initial_step hν ae hT (abs_nonneg B)
      (hb.weaken (le_abs_self _)) (fun t ht => jet t (Ioc_subset_Icc_self ht))
    have times : Icc δ T ⊆ positiveTimes ν f := fun _ h =>
      ⟨pos.trans_le h.1, (EReal.coe_le_coe_iff.mpr h.2).trans_lt hT⟩
    obtain ⟨D, late⟩ := bc_velocity hν f (k + 1) times
    refine ⟨max B (max C D), fun t ht => ?_⟩
    rcases ht.1.eq_or_lt with rfl | lt
    · rw [velocity_zero hν ae hb.contDiff.continuous]
      exact hb.weaken (le_max_left ..)
    rcases le_total t δ with le | le
    · exact (early t ⟨lt, le_min le ht.2⟩).weaken ((le_max_left ..).trans (le_max_right ..))
    · exact (late t ⟨le, ht.2⟩).weaken ((le_max_right ..).trans (le_max_right ..))

end OAI.MathematicalPhysics.NavierStokes.BoundedMild
