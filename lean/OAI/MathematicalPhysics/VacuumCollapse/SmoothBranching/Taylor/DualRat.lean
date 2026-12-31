module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor

/-! # Rationality of multivariate interpolation weights

For the FEAS implementations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor

set_option autoImplicit false

public section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem mon_node_rat (s t : Multiset ι) : ∃ q : ℚ, (q : ℝ) = mon s (node t) := by
  refine ⟨(fact s : ℚ)⁻¹ * ∏ i, (t.count i : ℚ) ^ s.count i, ?_⟩
  rw [mon, powMon_eq_prod]
  push_cast
  rfl

theorem IsPoly.coeff_rat {f : (ι → ℝ) → ℝ} (hf : IsPoly n f)
    (h : ∀ t : Multiset ι, t.card ≤ n → ∃ q : ℚ, (q : ℝ) = f (node t))
    (s : Multiset ι) : ∃ q : ℚ, (q : ℝ) = coeff f s := by
  -- Project each coefficient onto ℚ. Values at nodes don't change.
  let i := Algebra.linearMap ℚ ℝ
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Rat.cast_injective)
  let p := i ∘ₗ r
  have e : f = poly (through ι n) (fun u => p (coeff f u)) := by
    apply hf.ext_node isPolyOn_poly
    intro t ht
    have e : f (node t) = p (f (node t)) := by
      obtain ⟨q, hq⟩ := h t ht
      rw [← hq]
      exact (congrArg i (LinearMap.congr_fun hr q)).symm
    rw [e, hf.eq_sum (node t), map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨q, hq⟩ := mon_node_rat u t
    rw [← hq, smul_eq_mul, smul_eq_mul, ← Rat.smul_def, ← Rat.smul_def, map_smul]
  rw [e, coeff_poly]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨0, Rat.cast_zero⟩

theorem dual_rat {t : Multiset ι} (h : t.card ≤ n) (s : Multiset ι) :
    ∃ q : ℚ, (q : ℝ) = dual n s t :=
  (isPoly_lagrange h).coeff_rat (by
    intro u hu
    rw [lagrange_node hu]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩) s

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor
