module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Thin frequency sets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)

/-- Poisson-damped count grows logarithmically. -/
def Thin (X : Set ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℝ), ↑S ⊆ X → ∀ t : ℝ,
    ∑ u ∈ S, 1 / (1+(t-u)^2) ≤ C * Real.log (2+|t|)

variable {X Y : Set ℝ}

theorem Thin.mono (h : Thin X) (s : Y ⊆ X) : Thin Y :=
  h.imp fun _ ⟨a, b⟩ => ⟨a, fun _ t => b _ (t.trans s)⟩

theorem Thin.empty : Thin ∅ :=
  ⟨0, le_rfl, by simp⟩

theorem Thin.union (h : Thin X) (g : Thin Y) : Thin (X ∪ Y) := by
  classical
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, g⟩ := g
  refine ⟨C+D, add_nonneg hC hD, fun S hs t => ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x ∈ X), add_mul]
  refine add_le_add (h _ (fun _ a => (Finset.mem_filter.mp a).2) _) (g _ ?_ _)
  intro x hx
  obtain ⟨a, b⟩ := Finset.mem_filter.mp hx
  exact (hs a).resolve_left b

theorem Thin.reflect (h : Thin X) : Thin {x | -x ∈ X} := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun S hs t => ?_⟩
  let S' := S.map (Equiv.neg ℝ).toEmbedding
  have hs' : ↑S' ⊆ X := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact hs hy
  have a := h S' hs' (-t)
  simpa only [S', Finset.sum_map, Equiv.coe_toEmbedding, Equiv.neg_apply,
    show ∀ x : ℝ, (-t - -x)^2 = (t-x)^2 by intro; ring, abs_neg] using a

theorem Thin.cost (h : Thin X) :
    ∃ D : ℝ, ∀ S : Finset ℝ, ↑S ⊆ X → ∑ u ∈ S, 1 / (1+u^2) ≤ D := by
  obtain ⟨C, _, h⟩ := h
  exact ⟨C * Real.log 2, fun S hs => by simpa using h S hs 0⟩

theorem Thin.locally (h : Thin X) (r : ℝ) : {x ∈ X | |x| ≤ r}.Finite := by
  by_contra h'
  obtain ⟨D, hD⟩ := h.cost
  obtain ⟨n, hn⟩ := exists_nat_gt (D * (1+r^2))
  obtain ⟨S, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h' n
  have he := Finset.sum_le_sum (s := S) (f := fun _ => 1 / (1+r^2)) (g := fun u => 1 / (1+u^2))
    (fun u hu => one_div_le_one_div_of_le (by positivity)
      (by have := (hs hu).2; nlinarith only [this, sq_abs u, abs_nonneg u]))
  have hb := he.trans (hD S (fun _ hu => (hs hu).1))
  rw [Finset.sum_const, hc, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hb
  exact hn.not_ge hb

theorem Thin.exhaust (h : Thin X) :
    ∃ S : ℕ → Finset ℝ, (∀ n, ↑(S n) ⊆ X) ∧
      ∀ u ∈ X, ∃ n, ∀ N ≥ n, u ∈ S N := by
  refine ⟨fun n => (h.locally n).toFinset, fun n _ hu => ?_, fun u hu => ?_⟩
  · exact ((h.locally n).mem_toFinset.mp hu).1
  · obtain ⟨n, hn⟩ := exists_nat_gt |u|
    exact ⟨n, fun N hN => (h.locally N).mem_toFinset.mpr ⟨hu, hn.le.trans (by exact_mod_cast hN)⟩⟩

theorem Thin.square (h : Thin X) :
    ∃ D : ℝ, ∀ S : Finset ℝ, ↑S ⊆ X → ∑ u ∈ S, 1 / u^2 ≤ D := by
  obtain ⟨C, hC⟩ := h.cost
  obtain ⟨b, hb⟩ := ((h.locally 1).image (fun x => (1+x^2)/x^2)).bddAbove
  let c := max 2 b
  have hc : 2 ≤ c := le_max_left ..
  refine ⟨c*C, fun S hs => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hC S hs) (by linarith : 0 ≤ c))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_div, ← div_eq_inv_mul]
  rcases le_total |u| 1 with h | h
  · exact (hb ⟨u, ⟨hs hu, h⟩, rfl⟩).trans (le_max_right ..)
  · have hh : 1 ≤ u^2 := by nlinarith only [h, sq_abs u]
    refine le_trans ((div_le_iff₀ (by linarith)).mpr ?_) hc
    linarith only [hh]

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
