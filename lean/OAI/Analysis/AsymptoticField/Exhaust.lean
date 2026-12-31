module

public import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.StandardScale.ArchBase

/-!
# Upgrading sharp to order bounds

Cover by countably many `KSet`s ("compact" for nearly-internal
calculus), take maxima and use countable saturation to get uniform
bounds on the union (`SigmaK.bound` and `SigmaK.linear`).
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField

open Set Filter
open scoped FastCol

section

open Function

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]

/-- Countable union of "compact" shadows. -/
def SigmaK (S : Set X) : Prop := ∃ K : ℕ → Set X, (∀ n, KSet (K n)) ∧ S = ⋃ n, K n

namespace SigmaK

variable {S T : Set X}

theorem compact (h : KSet S) : SigmaK S :=
  ⟨fun _ => S, fun _ => h, (iUnion_const _).symm⟩

theorem cover {ι : Type} [Countable ι] {K : ι → Set X} (h : ∀ i, KSet (K i)) :
    SigmaK (⋃ i, K i) := by
  cases isEmpty_or_nonempty ι
  · simp; exact compact kSet_empty
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  exact ⟨fun n => K (f n), fun n => h (f n), (hf.iUnion_comp K).symm⟩

theorem union (hs : SigmaK S) (ht : SigmaK T) : SigmaK (S ∪ T) := by
  obtain ⟨K, h, rfl⟩ := hs
  obtain ⟨L, g, rfl⟩ := ht
  exact ⟨fun n => K n ∪ L n, fun n => (h n).union (g n), (iUnion_union_distrib K L).symm⟩

theorem many {ι : Type} [Countable ι] {K : ι → Set X} (h : ∀ i, SigmaK (K i)) :
    SigmaK (⋃ i, K i) := by
  choose L g e using h
  simp_rw [e]
  rw [← iUnion_prod' (fun p => L p.1 p.2)]
  exact cover (fun i => g i.1 i.2)

theorem prod {T : Set Y} (hs : SigmaK S) (ht : SigmaK T) : SigmaK (S ×ˢ T) := by
  obtain ⟨K, h, rfl⟩ := hs
  obtain ⟨L, g, rfl⟩ := ht
  simp_rw [iUnion_prod_const, prod_iUnion]
  exact many (fun n => cover (fun m => (h n).prod (g m)))

variable [Scale] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀]

theorem image (hs : SigmaK S) {f : X → Y} (hf : NearlyInternalOn f S) : SigmaK (f '' S) := by
  obtain ⟨K, h, rfl⟩ := hs
  rw [image_iUnion]
  exact cover (fun n => (h n).image (hf.mono (subset_iUnion K n)))

theorem vector {T : Set Y} (h : CSet T) : SigmaK T := by
  have get (n : ℕ) := h.truncate (Metric.isBounded_closedBall (x := (0 : Y)) (r := n))
  choose K g a b using get
  refine ⟨K, g, subset_antisymm ?_ (iUnion_subset b)⟩
  intro y hy
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  exact mem_iUnion.mpr ⟨n, a n ⟨hy, by simpa using hn.le⟩⟩

theorem ambient : SigmaK (Set.univ : Set Y) := vector cSet_univ

end SigmaK
end

variable [Scale]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
variable {ι : Type} [Countable ι]

/-- Sharp bounds to a uniform order bound. Maximize each function on each compactum
and bound the countable family of maxima. -/
theorem SigmaK.bound (hs : SigmaK S) {f : ι → X → 𝓡}
    (hf : ∀ j, NearlyInternalOn (f j) S) (h : ∀ j x, x ∈ S → ‖f j x‖ ≤ 1) :
    ∃ K : 𝓡, 1 ≤ K ∧ ‖K‖ = 1 ∧ ∀ j x, x ∈ S → f j x ≤ K := by
  obtain ⟨C, hc, rfl⟩ := hs
  choose y hy hm using fun p : ι × {i // (C i).Nonempty} =>
    (hc p.2).exists_isMaxOn p.2.property ((hf p.1).mono (subset_iUnion _ _))
  obtain ⟨K, h1, h2, hK⟩ := countable_bound fun p => h p.1 _ (mem_iUnion.mpr ⟨_, hy p⟩)
  refine ⟨K, h1, h2, fun j x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact (hm (j, ⟨i, ⟨x, hi⟩⟩) hi).trans (hK _)

/-- Uniform order version of a sharp inequality, for nearly-internal data.
Maximize the ratio with regularized denominator. -/
theorem SigmaK.linear (hs : SigmaK S) {f g : ι → X → 𝓡}
    (hf : ∀ j, NearlyInternalOn (f j) S) (hg : ∀ j, NearlyInternalOn (g j) S)
    (nn : ∀ j x, 0 ≤ g j x) (h : ∀ j x, x ∈ S → ‖f j x‖ ≤ ‖g j x‖) :
    ∃ K : 𝓡, 1 ≤ K ∧ ‖K‖ = 1 ∧ ∀ j x, x ∈ S → f j x ≤ K * g j x := by
  obtain ⟨r, hr, hr'⟩ := NormedField.exists_norm_lt (α := 𝓡) zero_lt_one
  let ε (n : ℕ) := |r| ^ n
  have ep n : 0 < ε n := pow_pos (abs_pos.mpr (norm_pos_iff.mp hr)) _
  have elim : Tendsto ε atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rwa [norm_abs_eq_norm])
  have pos j x n := add_pos_of_nonneg_of_pos (nn j x) (ep n)
  have bd (j : ι × ℕ) x (hx : x ∈ S) :
      ‖f j.1 x / (g j.1 x + ε j.2)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (pos ..).ne')]
    exact (h _ _ hx).trans (norm_mono (nn _ _) (le_add_of_nonneg_right (ep _).le))
  obtain ⟨K, h1, h2, hK⟩ := hs.bound (fun j : ι × ℕ =>
    (hf j.1).div ((hg j.1).add (.const (ε j.2))) (fun _ _ => (pos ..).ne')) bd
  refine ⟨K, h1, h2, fun j x hx => ?_⟩
  rw [← add_zero (g j x)]
  exact ge_of_tendsto' ((tendsto_const_nhds.add elim).const_mul K)
    (fun n => (div_le_iff₀ (pos ..)).mp (hK (j, n) x hx))
end

end AsymptoticField

end

end OAI.Analysis
