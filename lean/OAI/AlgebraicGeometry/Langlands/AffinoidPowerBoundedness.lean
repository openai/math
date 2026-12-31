module

public import OAI.AlgebraicGeometry.Langlands.BerkMap
public import OAI.AlgebraicGeometry.Langlands.TateEval
public import Mathlib.Topology.Algebra.TopologicallyNilpotent

import OAI.AlgebraicGeometry.Langlands.BoundPoly
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Power-bounded iff bounded by one on the spectrum
-/

public section

namespace OAI.AlgebraicGeometry.Langlands

namespace PowerBounded

lemma le {A : Type*} [SeminormedCommRing A] {a : A} (ha : PowerBounded a)
    (x : Berk A) : x a ≤ 1 := by
  obtain ⟨C,hC⟩ := ha
  exact Berk.le_of_pow_bound zero_le_one C fun n _ => by
    simpa using (x.le_norm _).trans (hC n)

open Polynomial in
private lemma of_relation {R A : Type*} [NormedCommRing R] [NormOneClass R]
    [NormedCommRing A] [IsUltrametricDist A]
    (f : R →+* A) (hf : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (a : A) (p : R[X]) (hp : p.Monic) (hb : PolyBound p)
    (he : p.eval₂ f a = 0) : PowerBounded a := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := ((Set.finite_Iio p.natDegree).image (fun i => max C 0 * ‖a^i‖)).bddAbove
  refine ⟨max D 0, fun n => ?_⟩
  suffices ∀ x : R, ‖x‖ ≤ 1 → ‖f x * a^n‖ ≤ max D 0 by simpa using this 1 (by simp)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    obtain h | h := lt_or_ge n p.natDegree
    · have hfx : ‖f x‖ ≤ max C 0 := (hC x).trans (by
        simpa using mul_le_mul (le_max_left C 0) hx (norm_nonneg _) (le_max_right ..))
      calc
        _ ≤ ‖f x‖ * ‖a^n‖ := norm_mul_le ..
        _ ≤ _ := ((mul_le_mul_of_nonneg_right hfx (norm_nonneg _)).trans
          (hD ⟨n,h,rfl⟩)).trans (le_max_left ..)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
      add_comm, ← eq_neg_iff_add_eq_zero] at he
    rw [pow_add, he, neg_mul, mul_neg, norm_neg, Finset.sum_mul, Finset.mul_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_max_right ..) (fun i hi => ?_)
    rw [mul_assoc (f (p.coeff _)), ← pow_add, ← mul_assoc, ← map_mul]
    exact ih _ (Nat.add_lt_add_right (Finset.mem_range.mp hi) _) _
      ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans (hb i)))

end PowerBounded

namespace Affinoid

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
variable (K)
include K

lemma powerBounded_iff (a : A) : PowerBounded a ↔ ∀ x : Berk A, x a ≤ 1 := by
  refine ⟨PowerBounded.le, fun ha => ?_⟩
  obtain ⟨n,f,-,hs⟩ := presentation (K := K) (A := A)
  obtain ⟨p,hp,hb,he⟩ := bound_poly f (.of_surjective f hs) a ha
  exact PowerBounded.of_relation _ (bound f) a p hp hb he

open Filter Topology

lemma isTopologicallyNilpotent_iff (a : A) :
    IsTopologicallyNilpotent a ↔ ∀ x : Berk A, x a < 1 := by
  constructor
  · intro h x
    have ht : Tendsto (fun n : ℕ => x a ^ n) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (x.lipschitz.continuous.tendsto 0).comp h
    by_contra! h'
    exact not_lt.mpr (show 1 ≤ (0 : ℝ) from ge_of_tendsto' ht (fun _ => one_le_pow₀ h')) zero_lt_one
  intro ha
  obtain ⟨c,hc⟩ := NormedField.exists_one_lt_norm K
  have : ∃ n : ℕ, ∀ x : Berk A, ‖c‖ * x a ^ n ≤ 1 := by
    cases isEmpty_or_nonempty (Berk A) with
    | inl => exact ⟨0, isEmptyElim⟩
    | inr =>
      obtain ⟨x,-,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        (Berk.continuous_eval a).continuousOn
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg x a) (ha x)).const_mul ‖c‖
      rw [mul_zero] at ht
      obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
      exact ⟨n,fun y => (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (apply_nonneg y a) (hx (Set.mem_univ y)) _) (norm_nonneg c)).trans hn.le⟩
  obtain ⟨n,hn⟩ := this
  obtain ⟨C,hC⟩ := (powerBounded_iff K a).mpr (fun x => (ha x).le)
  obtain ⟨D,hD⟩ := (powerBounded_iff K (c • a ^ n)).mpr (by simpa [Algebra.smul_def])
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (D * C / ε) hc
  filter_upwards [eventually_ge_atTop (n*m)] with k hk
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dist_zero_right, ← mul_lt_mul_iff_right₀ (pow_pos (zero_lt_one.trans hc) m),
    ← norm_pow, ← norm_smul, pow_add, pow_mul, ← smul_mul_assoc, ← smul_pow, norm_pow]
  exact (norm_mul_le ..).trans_lt ((mul_le_mul (hD _) (hC _) (norm_nonneg _)
    ((norm_nonneg _).trans (hD m))).trans_lt ((div_lt_iff₀ hε).mp hm))

end Affinoid
end OAI.AlgebraicGeometry.Langlands
