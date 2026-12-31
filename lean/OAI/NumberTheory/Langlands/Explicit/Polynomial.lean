module

public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
import Mathlib.Analysis.PSeries

/-!
# Polynomial growth of spectrum

Equivalence for P1 recurrence.
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.Explicit

/-- Polynomial bound (sum of nonnegative terms phrased as supremum over finite sets). -/
def PolyGrowth (w : ℝ → ℂ) : Prop :=
  ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ u in atTop, ∀ s : Finset ℝ,
    (∀ t ∈ s, |t| ≤ u) → ∑ t ∈ s, ‖w t‖ ≤ C * (1+u)^m

lemma polyGrowth_iff (w : ℝ → ℂ) :
    PolyGrowth w ↔ ∃ m : ℕ, Summable (fun t ↦ ‖w t‖ / (1+|t|)^m) := by
  constructor
  · rintro ⟨m,C,hC,h⟩
    obtain ⟨u,hu,hh⟩ := (eventually_ge_atTop (1:ℝ) |>.and (eventually_forall_ge_atTop.mpr h)).exists
    let D := C * (1+u)^m
    let b := fun n : ℕ ↦ D / (n+1 : ℝ)^2
    have hb : Summable b := by
      have hz : Summable (fun n : ℕ ↦ 1 / (n+1 : ℝ)^2) := by
        simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
          (by decide : 1 < 2))
      simpa [b,div_eq_mul_inv] using hz.mul_left D
    let f := fun t : ℝ ↦ ⌊|t|⌋₊
    refine ⟨m+2, summable_of_sum_le (c := ∑' n, b n)
      (fun _ ↦ by positivity) (fun s ↦ ?_)⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image f) (g := f)
      (fun _ hx ↦ Finset.mem_image_of_mem _ hx)]
    have hupos : 0 ≤ u := by linarith
    refine le_trans (Finset.sum_le_sum ?_) (hb.sum_le_tsum _ (fun _ _ ↦ by unfold b D; positivity))
    intro n _
    let v := (s.filter (fun t ↦ f t = n))
    have h1 := hh (n+u) (by simp) v (fun t ht ↦ by
      have he : ⌊|t|⌋₊ = n := (Finset.mem_filter.mp ht).2
      rw [← he]
      exact (Nat.lt_floor_add_one _).le.trans (by gcongr))
    calc
      _ ≤ ∑ t ∈ v, ‖w t‖ / (n+1 : ℝ)^(m+2) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [← (show ⌊|t|⌋₊ = n from (Finset.mem_filter.mp ht).2), add_comm 1 |t|]
        gcongr
        exact Nat.floor_le (abs_nonneg _)
      _ ≤ C * ((1+u) * (n+1))^m / (n+1 : ℝ)^(m+2) := by
        rw [← Finset.sum_div]
        gcongr
        refine h1.trans ?_
        gcongr
        nlinarith
      _ = b n := by
        unfold b D
        rw [pow_add,mul_pow]
        field_simp
  · rintro ⟨m,h⟩
    refine ⟨m,∑' t, ‖w t‖ / (1+|t|)^m,tsum_nonneg (fun _ ↦ by positivity),?_⟩
    filter_upwards [eventually_ge_atTop 0] with u hu s hs
    rw [← div_le_iff₀ (by positivity), Finset.sum_div]
    refine le_trans (Finset.sum_le_sum ?_) (h.sum_le_tsum s (fun _ _ ↦ by positivity))
    intro t ht
    gcongr
    exact hs t ht

end OAI.NumberTheory.Langlands.Explicit
