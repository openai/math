module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit.Growth
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Cutoff

Let (k_j) be cutoffs, i.e., for any fixed configuration of relative poses
not matched they vanish on all such tuples for large j.

If chart elements a_j satisfy growth bounds on MATCHED tuples with
positive costs c_j, then for suitable powers m_j, multiplying the powers
by k_j gives elements having uniform growth in the context, with costs
m_j c_j ≥ 1. Indeed, on matched tuples pay for k_j by enlarging m_j.
On any fixed unmatched configuration only finitely many survive.

In this manner, by scaling both numerator and denominator, we can take
advantage of the bound on matched tuples without having the chart mask
condition compromised on unmatched tuples. See FC §71 Cutoff lemma.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open TimeGroup Filter

namespace Bunch

variable {Z : Type} [Group Z] {n : ℕ} (b : Bunch Z n)

/-- Matched tuple in the full set of poses. -/
def Matched (y : b.c.Pose) : Prop :=
  ∀ i j, b.c.part.r i j → y i = y j

omit [Group Z] in
lemma matched_iff (x : b.c.Pose) :
    b.Matched x ↔ ∃ p, x = p ∘ b.idx := by
  constructor
  · intro h
    exact ⟨x ∘ b.rep, funext fun i => h i (b.rep (b.idx i)) (by simp [b.part_iff])⟩
  · rintro ⟨p,rfl⟩ i j h
    exact congrArg p (b.part_iff.mp h)

lemma matched_of_relative {x y} (h : b.Matched y) (hxy : b.c.Relative x y) :
    b.Matched x := fun i j hij => by
  rw [← div_eq_one, hxy i j hij, div_eq_one]; exact h i j hij

end Bunch

namespace Pairing.Kit

variable {k : Type} [Field k] {n : ℕ} (K : Kit k)

/-- Cutoff: eventually zero on unmatched configurations. -/
def Cutoff (b : Bunch K.G.Z n) (k : ℕ → K.A b) : Prop :=
  ∀ y, ¬ b.Matched y → ∀ᶠ j in atTop, ∀ x, b.c.Relative x y → K.g.read x (k j) = 0

theorem cutoff_ord (k : ℕ → K.A (K.ord n)) : K.Cutoff _ k :=
  fun y hy => (hy (((K.ord n).matched_iff _).mpr ⟨y,rfl⟩)).elim

variable {K} {b : Bunch K.G.Z n} (v : K.Valid)
include v

theorem Valid.uniform_of_cutoff
    (f : ℕ → K.A b) (h : K.Cutoff b f)
    (c : ℕ → ℝ) (hc : ∀ j, 1 ≤ c j)
    (B : ℝ) (hB : 0 ≤ B) (hg : ∀ j, K.Bound b (f j) (B * c j)) :
    K.g.Uniform K.s b.c f c := by
  have hc' (j) := zero_le_one.trans (hc j)
  intro y
  by_cases hy : b.Matched y
  · refine ⟨B,hB,fun x hxy j => ?_⟩
    obtain ⟨p,rfl⟩ := (b.matched_iff x).mp (b.matched_of_relative hy hxy)
    exact (hg j p).trans (mul_le_mul_of_nonneg_left (K.le_weight_diag b p)
      (mul_nonneg hB (hc' _)))
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (h y hy)
    choose C hC hG using fun j => v.growth b (f j) y
    let s := ∑ j ∈ Finset.range N, C j
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => hC _
    refine ⟨s,hs,fun x hxy j => ?_⟩
    have ht : 0 ≤ ∑ i, scale (x i) := Finset.sum_nonneg fun _ _ => (scale_pos _).le
    by_cases hj : j < N
    · refine (hG j x hxy).trans (mul_le_mul_of_nonneg_right ?_ ht)
      exact (Finset.single_le_sum (f := C) (fun _ _ => hC _)
        (Finset.mem_range.mpr hj)).trans (le_mul_of_one_le_right hs (hc j))
    · let := v.play
      dsimp only
      rw [hN j (le_of_not_gt hj) x hxy, K.s.height_zero]
      exact mul_nonneg (mul_nonneg hs (hc' _)) ht

/-- Powers for converting matched estimates into uniform ones. -/
theorem Valid.cutoff
    (k : ℕ → K.A b) (hk : K.Cutoff b k) (c : ℕ → ℝ) (hc : ∀ j, 0 < c j) :
    ∃ m : ℕ → ℕ, (∀ j, 0 < m j) ∧ (∀ j, 1 ≤ m j * c j) ∧
      ∀ f : ℕ → K.A b, (∀ j, K.Bound b (f j) (c j)) →
        K.g.Uniform K.s b.c (fun j => k j * f j ^ m j) (fun j => m j * c j) := by
  have h (j) : ∃ m : ℕ, 0 < m ∧ 1 ≤ m * c j ∧ K.Bound b (k j) (m * c j) := by
    obtain ⟨B,_,hB⟩ := v.bound b (k j)
    obtain ⟨m,hm⟩ := exists_nat_gt (max 1 B / c j)
    have hp : (0 : ℝ) < m := lt_trans (div_pos (by positivity) (hc _)) hm
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp ((div_le_iff₀ (hc j)).mp hm.le)
    exact ⟨m, by exact_mod_cast hp, h₁, hB.mono h₂⟩
  choose m hp hc' hk' using h
  refine ⟨m, hp, hc', fun f hf => v.uniform_of_cutoff _ ?_ _ hc' 2 (by norm_num) ?_⟩
  · intro y hy
    filter_upwards [hk y hy] with j hj x hx
    rw [map_mul, hj x hx, zero_mul]
  · intro j
    rw [two_mul]
    exact v.bound_mul (hk' j) (v.bound_pow (hf j) (m j))

end Pairing.Kit
end OAI.NumberTheory.Langlands.FundamentalCurve
