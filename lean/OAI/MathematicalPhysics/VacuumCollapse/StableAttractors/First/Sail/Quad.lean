module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Ripple
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC -- internal
import Mathlib.Analysis.Normed.Module.HahnBanach

-- internal

/-!
# Exact quadrature

Scalar MVT gives exact tags for a derivative. We use this both to
compare tagged averages with integrals (Spindrift, transferring
the spectral tests), and to sum increments along rays (Sticks).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Quad

set_option autoImplicit false

open Extensions

open Set MeasureTheory

-- begin internal

lemma exact_tags {y g : ℝ → ℝ} {d : ℝ} {n : ℕ} (hn : 0 < n)
    (dy : ∀ t ∈ unitInterval, HasDerivWithinAt y (d * g t) unitInterval t) :
    ∃ q : Quad, q.n = n ∧ y 1 - y 0 = d * q.mean (fun t => g t) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let x (i : ℕ) := (i : ℝ) / n
  have one (i : Fin n) :
      ∃ t : I, (t : ℝ) ∈ Icc (x i) (x (i+1)) ∧
        y (x (i+1)) - y (x i) = d * (n : ℝ)⁻¹ * g t := by
    have le : x i ≤ x (i+1) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hp.le
    have sub : Icc (x i) (x (i+1)) ⊆ unitInterval :=
      Icc_subset_Icc (by unfold x; positivity)
        ((div_le_one hp).mpr (Nat.cast_le.mpr i.isLt))
    obtain ⟨t, ht, e⟩ := mvt_Icc_within le (fun t ht => (dy t (sub ht)).mono sub)
    exact ⟨⟨t, sub ht⟩, ht, e.trans (by simp only [x, Nat.cast_add, Nat.cast_one]; ring)⟩
  choose tag intr eq using one
  refine ⟨⟨n, hn, tag, by simpa [x] using intr⟩, rfl, ?_⟩
  have tel := Finset.sum_range_sub (fun i => y (x i)) n
  rw [← Fin.sum_univ_eq_sum_range] at tel
  simp only [eq, ← Finset.mul_sum] at tel
  simpa [x, hp.ne', mean, ← mul_assoc] using tel.symm

-- end internal

/-- Compare a tagged average with an integral, e.g. used when f is close
to g even across nearby points. Retag the cells by scalar MVT. -/
public theorem near_integral (q : Quad) (f : I → ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g unitInterval) :
    ∃ s t : I, ‖(s : ℝ) - t‖ ≤ (q.n : ℝ)⁻¹ ∧
      ‖q.mean f - ∫ t in (0 : ℝ)..1, g t‖ ≤ ‖f s - g t‖ := /-impl-/ by
  obtain ⟨⟨n, _, tag, intr⟩, hn, e⟩ := exact_tags (y := fun r => ∫ t in (0 : ℝ)..r, g t)
    (d := 1) (g := g) q.pos (fun t ht => (one_mul (g t)).symm ▸
      hg.integral_hasDerivWithinAt ordConnected_Icc unitInterval.zero_mem ht)
  change n = q.n at hn
  subst n
  obtain ⟨i, h⟩ := q.large (fun i => f (q.tag i) - g (tag i))
  simp only [intervalIntegral.integral_same, sub_zero, one_mul] at e
  rw [Finset.sum_sub_distrib, smul_sub] at h
  rw [e]
  refine ⟨q.tag i, tag i, ?_, h⟩
  refine (Real.dist_le_of_mem_Icc (q.intr i) (intr i)).trans ?_
  rw [add_div, one_div, add_sub_cancel_left]

/-- Vector version of exact quadrature: there are tags for which the mean
captures the total increment in norm. Project, then use scalar MVT per cell. -/
public theorem capture {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y g : ℝ → E} {d : ℝ} (hd : 0 ≤ d)
    (dy : ∀ t ∈ unitInterval, HasDerivWithinAt y (d • g t) unitInterval t) (C : ℝ) :
    ∃ q : Quad, C ≤ q.n ∧ ‖y 1 - y 0‖ ≤ d * ‖q.mean (fun t => g t)‖ := /-impl-/ by
  obtain ⟨L, hL, e⟩ := exists_dual_vector'' ℝ (y 1 - y 0)
  change L (y 1 - y 0) = ‖y 1 - y 0‖ at e
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have hn0 : 0 < n := Nat.cast_pos.mp ((le_max_right ..).trans_lt hn)
  obtain ⟨q, rfl, eq⟩ := exact_tags (y := fun t => L (y t)) (g := fun t => L (g t))
    (d := d) hn0 (fun t ht => by
      simpa using! L.hasFDerivAt.comp_hasDerivWithinAt t (dy t ht))
  refine ⟨q, (le_max_left ..).trans hn.le, ?_⟩
  rw [← e, map_sub, eq, mean_map]
  refine mul_le_mul_of_nonneg_left ?_ hd
  exact (le_abs_self _).trans ((L.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Sail.Quad
