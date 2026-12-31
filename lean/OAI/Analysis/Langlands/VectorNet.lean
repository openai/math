module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Elementary net bound in a real vector space

Standard volume argument; cf. `Besicovitch.card_le_of_separated` in Mathlib for fixed radii.
-/

public section

namespace OAI.Analysis.Langlands.VectorNet

open Metric Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (f : X → E) (a k : ℝ)

open MeasureTheory in
lemma card_le (ha : 0 < a) (hk : 0 ≤ k) (s : Finset X) (hs : ∀ x ∈ s, ‖f x‖ ≤ k * a)
    (hsep : (s : Set X).Pairwise fun x y => a ≤ dist (f x) (f y)) :
    (s.card : ℝ) ≤ (1 + 2 * k) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := .addHaar
  have hd : (s : Set X).PairwiseDisjoint (fun x => ball (f x) (a / 2)) :=
    fun _ hx _ hy hne => ball_disjoint_ball (by rw [add_halves]; exact hsep hx hy hne)
  have h : μ (⋃ x ∈ s, ball (f x) (a / 2)) ≤ μ (ball 0 ((1 + 2 * k) * (a / 2))) := by
    refine measure_mono (Set.iUnion₂_subset fun x hx => ball_subset_ball' ?_)
    rw [dist_zero_right]
    linarith [hs x hx]
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_mul_of_pos _ (show 0 < 1 + 2 * k by positivity)] at h
  simp_rw [μ.addHaar_ball_center (f _)] at h
  rw [Finset.sum_const, nsmul_eq_mul,
    ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ (half_pos ha)).ne'
      measure_ball_lt_top.ne] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_natCast]
  exact h

lemma exists_net (ha : 0 < a) (hk : 0 ≤ k) :
    ∃ s : Finset X, (∀ x ∈ s, ‖f x‖ ≤ k * a) ∧
      (s.card : ℝ) ≤ (1 + 2 * k) ^ finrank ℝ E ∧
      ∀ x, ‖f x‖ ≤ k * a → ∃ y ∈ s, dist (f x) (f y) < a := by
  classical
  let C := {n : ℕ | ∃ s : Finset X, s.card = n ∧
    (∀ x ∈ s, ‖f x‖ ≤ k * a) ∧
    (s : Set X).Pairwise fun x y => a ≤ dist (f x) (f y)}
  have hbd : BddAbove C := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * k) ^ finrank ℝ E)
    refine ⟨n, ?_⟩
    rintro _ ⟨s, rfl, hs, hsep⟩
    exact_mod_cast (card_le f a k ha hk s hs hsep).trans hn.le
  have hne : C.Nonempty := ⟨0, ∅, by simp⟩
  obtain ⟨s, hcard, hs, hsep⟩ := Nat.sSup_mem hne hbd
  refine ⟨s, hs, card_le f a k ha hk s hs hsep, fun x hx => ?_⟩
  by_contra! h
  have hxs : x ∉ s := fun hh => (h x hh).not_gt (by simpa using ha)
  have hc : (insert x s).card ≤ sSup C := by
    refine le_csSup hbd ⟨insert x s, rfl, by simpa [hx] using hs, ?_⟩
    rw [Finset.coe_insert, Set.pairwise_insert]
    exact ⟨hsep, fun y hy _ => ⟨h y hy, by rw [dist_comm]; exact h y hy⟩⟩
  rw [Finset.card_insert_of_notMem hxs, hcard] at hc
  exact (Nat.lt_succ_self _).not_ge hc

end OAI.Analysis.Langlands.VectorNet
