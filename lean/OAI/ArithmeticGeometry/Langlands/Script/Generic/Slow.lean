module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Slow growth of powers of a finite-dimensional space
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open Module Filter
open scoped Pointwise

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

omit [Field K] [Algebra K A] in
private theorem power_subset {I : Type*} [Fintype I] (g : I → A) (n : ℕ) :
    Set.range g ^ n ⊆ Set.range
      (fun e : I → Fin (n+1) => ∏ i, g i ^ (e i).val) := by
  classical
  induction n with
  | zero =>
    rw [pow_zero, show (1 : Set A) = {1} from rfl, Set.singleton_subset_iff]
    exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    rintro _ ⟨x,hx,_,⟨j,rfl⟩,rfl⟩
    obtain ⟨e,rfl⟩ := ih hx
    refine ⟨fun i => ⟨(e i).val + if i = j then 1 else 0, by split <;> omega⟩, ?_⟩
    simp only [pow_add, Finset.prod_mul_distrib]; simp

variable (V : Submodule K A) [Module.Finite K V]

theorem power_bound (n : ℕ) :
    Module.Finite K (V ^ n : Submodule K A) ∧
    finrank K (V ^ n : Submodule K A) ≤ (n+1) ^ finrank K V := by
  let g := V.subtype ∘ finBasis K V
  have e : Submodule.span K (Set.range g) = V := by
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq]; simp
  let h := fun a : Fin (finrank K V) → Fin (n+1) => ∏ i, g i ^ (a i).val
  let W := Submodule.span K (Set.range h)
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
  have le : V ^ n ≤ W := by
    rw [← e, Submodule.span_pow]
    exact Submodule.span_mono (power_subset g n)
  refine ⟨.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le),
    (Submodule.finrank_mono le).trans ?_⟩
  exact (finrank_range_le_card h).trans (by simp)

private theorem slow_seq (d : ℕ → ℕ) (k : ℕ) (h : ∀ n, d n ≤ (n+1)^k)
    {r : ℝ} (hr : 1 < r) :
    ∃ n, (d (n+1) : ℝ) ≤ r * d n := by
  have rp := zero_lt_one.trans hr
  by_contra! bad
  have e : ∀ n, r^n ≤ d (n+1) := by
    intro n; induction n with
    | zero =>
      have : (0 : ℝ) < d 1 := lt_of_le_of_lt (by positivity) (bad 0)
      rw [pow_zero]
      exact_mod_cast Nat.succ_le_of_lt (show 0 < d 1 by exact_mod_cast this)
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih rp.le).trans (bad _).le
  have hz : 0 < 1 / r ^ 2 := by positivity
  obtain ⟨m, hm, h2⟩ :=
    (((tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (gt_mem_nhds hz)).and (eventually_ge_atTop 2)).exists
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [div_lt_iff₀ (by positivity), pow_add, mul_left_comm, one_div, inv_mul_cancel₀ (by positivity),
    mul_one] at hm
  exact hm.not_ge ((e n).trans (by exact_mod_cast h (n+1)))
theorem slow_power {ε : ℝ} (hp : 0 < ε) :
    ∃ n : ℕ, (finrank K (V ^ (n+1) : Submodule K A) : ℝ) ≤
      (1 + ε) * finrank K (V ^ n : Submodule K A) :=
  slow_seq _ _ (fun n => (power_bound V n).2) (lt_add_of_pos_right _ hp)

end OAI.ArithmeticGeometry.Langlands.Script.Generic
