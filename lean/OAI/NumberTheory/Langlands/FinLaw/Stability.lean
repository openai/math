module

public import OAI.NumberTheory.Langlands.FinLaw.MutualInfo
public import OAI.NumberTheory.Langlands.FinLaw.TV
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic.LinearCombination

/-!
# Entropy continuity and error bounds

Includes an inequality in the style of Fano (using log alphabet size,
rather than log of one less).
-/

public section

namespace OAI.NumberTheory.Langlands.FinLaw

open Real Filter Topology

variable {α β γ : Type*} (p : FinLaw α)

section Finite

lemma shannon_eq_sum [Fintype α] :
    p.shannon = ∑ a, negMulLog (p a) := by
  simp only [shannon, expect_univ, info, negMulLog_eq_neg, mul_neg]

lemma continuous_shannon [Finite α] :
    Continuous (fun p : FinLaw α => p.shannon) := by
  let := Fintype.ofFinite α
  simp only [shannon_eq_sum]
  exact continuous_finsetSum _ fun a _ =>
    continuous_negMulLog.comp (continuous_mass continuous_id a)

lemma continuous_entropy [Finite β] (X : α → β) :
    Continuous (fun p : FinLaw α => p.entropy X) :=
  continuous_shannon.comp (continuous_map continuous_id X)

lemma continuous_condEntropy [Finite β] [Finite γ] (X : α → β) (Y : α → γ)  :
    Continuous (fun p : FinLaw α => p.condEntropy X Y) :=
  (continuous_entropy (fun a => (X a,Y a))).sub (continuous_entropy Y)

lemma continuous_mutualInfo [Finite β] [Finite γ] (X : α → β) (Y : α → γ) :
    Continuous (fun p : FinLaw α => p.mutualInfo X Y) := by
  simp only [mutualInfo_eq]
  exact (continuous_entropy X).sub (continuous_condEntropy X Y)

end Finite

section Binary

lemma mass_false (q : FinLaw Bool) : q false = 1 - q true := by
  have h := q.sum_one_univ
  rw [Fintype.sum_bool, add_comm] at h
  exact eq_sub_iff_add_eq.mpr h

lemma shannon_bool (q : FinLaw Bool) : q.shannon = binEntropy (q true) := by
  rw [shannon_eq_sum, Fintype.sum_bool, mass_false]
  exact (binEntropy_eq_negMulLog_add_negMulLog_one_sub _).symm

lemma entropy_bool (E : α → Bool) :
    p.entropy E = binEntropy (p.prob {a | E a = true}) := by rw [entropy, shannon_bool, map_apply]

end Binary

lemma condEntropy_pair_ge {δ : Type*} (X : α → β) (Y : α → γ) (Z : α → δ) :
    p.condEntropy X Y ≤ p.condEntropy X (fun a => (Y a, Z a)) + p.entropy Z := by
  unfold condEntropy
  have h := p.entropy_pair_le Y Z
  have k := (p.refines_left (fun a => (X a,Y a)) Z).entropy_le
  rw [entropy_pair_assoc] at k
  linear_combination h + k

lemma condEntropy_le_log_card [Finite β] (X : α → β) (Y : α → γ) :
    p.condEntropy X Y ≤ Real.log (Nat.card β) :=
  (p.condEntropy_le X Y).trans (p.entropy_le_log_card X)

lemma condEntropy_congr {X X' : α → β} {Y Y' : α → γ} (hx : ∀ a ∈ p.support, X a = X' a)
    (hy : ∀ a ∈ p.support, Y a = Y' a) :
    p.condEntropy X Y = p.condEntropy X' Y' := by
  unfold condEntropy
  exact congrArg₂ _ (p.entropy_congr fun a ha => Prod.ext (hx a ha) (hy a ha)) (p.entropy_congr hy)

lemma condEntropy_sub_le [Finite β] {X X' : α → β} {Y Y' : α → γ} (s : Set α)
    (h : ∀ a ∈ p.support, a ∉ s → X a = X' a ∧ Y a = Y' a) :
    p.condEntropy X Y - p.condEntropy X' Y' ≤
      binEntropy (p.prob s) + p.prob s * Real.log (Nat.card β) := by
  classical
  let E (a : α) := decide (a ∈ s)
  have hm : p.map E true = p.prob s := by
    rw [map_apply]; exact p.prob_congr fun _ _ => decide_eq_true_iff
  have he : p.entropy E = binEntropy (p.prob s) := by rw [entropy, shannon_bool, hm]
  have hu := p.condEntropy_pair_ge X Y E
  have hl := (p.refines_left Y' E).condEntropy_le_right X'
  suffices p.condEntropy X (fun a => (Y a, E a)) - p.condEntropy X' (fun a => (Y' a, E a))
      ≤ p.prob s * Real.log (Nat.card β) by
    linear_combination hu + hl + this + he
  rw [condEntropy_pair_right, condEntropy_pair_right, ← expect_sub, expect_univ,
    Fintype.sum_bool, ← hm]
  refine (add_le_add ?_ ?_).trans_eq (add_zero _)
  · apply mul_le_mul_of_nonneg_left _ ((p.map E).nonneg true)
    exact (sub_le_self _ (condEntropy_nonneg ..)).trans (condEntropy_le_log_card ..)
  · by_cases hy : false ∈ (p.map E).support
    · have hh (a) (ha : a ∈ (p.given E false).support) : X a = X' a ∧ Y a = Y' a := by
        obtain ⟨ha,hE⟩ := (p.mem_support_given hy _).mp ha
        exact h a ha (of_decide_eq_false hE)

      rw [condEntropy_congr _ (fun a ha => (hh a ha).1) (fun a ha => (hh a ha).2), sub_self,
        mul_zero]
    · rw [(p.map E).eq_zero hy, zero_mul]

lemma fano [Finite β] (X : α → β) (Y : α → γ) (f : γ → β) :
    p.condEntropy X Y ≤
      binEntropy (p.prob {a | X a ≠ f (Y a)}) + p.prob {a | X a ≠ f (Y a)} * Real.log (Nat.card β) := by
  have h0 := (condEntropy_eq_zero_iff ..).mpr (p.refines_comp Y f)
  rw [← sub_zero (p.condEntropy X Y), ← h0]
  exact p.condEntropy_sub_le _ (fun _ _ h => ⟨not_not.mp h,rfl⟩)

lemma condEntropy_const (X : α → β) (y : γ) :
    p.condEntropy X (fun _ => y) = p.entropy X := by
  rw [condEntropy, entropy_const, sub_zero]
  exact (p.refines_comp X (fun _ => y)).entropy_pair

lemma entropy_le_err [Finite β] (X : α → β) (x : β) :
    p.entropy X ≤ binEntropy (p.prob {a | X a ≠ x}) + p.prob {a | X a ≠ x} * Real.log (Nat.card β) := by
  rw [← p.condEntropy_const X ()]
  exact p.fano X (fun _ => ()) (fun _ => x)

end OAI.NumberTheory.Langlands.FinLaw
