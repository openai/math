module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Zero drift from arbitrarily small upper speeds on short steps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter Topology

namespace FineWalk

variable {α : Type*} (v F : α → ℝ) (s : α → Prop)

theorem level (a : ℝ) (high : ∀ x, s x → a < v x)
    (same : ∀ x y, s x → s y → v x = v y → F x = F y)
    (step : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x, s x → a < v x - d →
      ∃ z, s z ∧ v z = v x - d ∧ |F x - F z| ≤ ε*d)
    {x y : α} (hx : s x) (hy : s y) : F x = F y := by
  wlog h : v y ≤ v x generalizing x y
  · exact (this hy hx (le_of_not_ge h)).symm
  rcases h.eq_or_lt with h|h
  · exact same x y hx hy h.symm
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply le_of_forall_pos_le_add
  intro δ p
  let D := v x - v y
  have m : 0 < D := sub_pos.mpr h
  let ε := δ/D
  have ep : 0 < ε := div_pos p m
  have t : Tendsto (fun n : ℕ => D/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat D, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n n0
    exact div_pos m (by exact_mod_cast n0)
  obtain ⟨n,go,hn⟩ := ((t.eventually (step ε ep)).and (eventually_gt_atTop 0)).exists
  let d := D/n
  have nd : n*d = v x - v y := mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have grow (k : ℕ) (z) (s' : s z) (eq : v z - k*d = v y) :
      |F z - F y| ≤ ε*(k*d) := by
    induction k generalizing z with
    | zero =>
      simp at eq
      simp [same z y s' hy eq]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at eq ⊢
      have lo : a < v z - d := by
        have p : 0 ≤ k*d := mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg m.le (Nat.cast_nonneg _))
        linarith [high y hy]
      obtain ⟨w,r,f,b⟩ := go z s' lo
      change v w = v z - d at f
      rw [mul_add, add_comm]
      exact (abs_sub_le _ (F w) _).trans (add_le_add b (ih w r (by linarith)))
  refine (grow n x hx (by linarith)).trans ?_
  rw [nd, zero_add]
  exact (div_mul_cancel₀ δ m.ne').le

end FineWalk
end OAI.NumberTheory.Langlands.BlochKato
