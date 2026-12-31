module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Arena
public import OAI.NumberTheory.Langlands.Length.EGap
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rank shortage is bounded by exactness defect

Also summing shortage bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
open Cube
open scoped Ac

variable {n : ℕ}

lemma shortage_nonneg (f) : 0 ≤ shortage f := le_max_left ..

lemma shortage_mul (f : Runway → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    shortage (fun t => a * f t) = a * shortage f := by
  rw [shortage, shortage, mul_max_of_nonneg _ _ ha, mul_zero, mul_sub, mul_add]

lemma shortage_sum {ι : Type} [Fintype ι] (f : ι → Runway → ℝ) :
    shortage (fun t => ∑ i, f i t) ≤ ∑ i, shortage (f i) := by
  apply max_le
  · exact Finset.sum_nonneg (fun _ _ => shortage_nonneg _)
  · rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun _ _ => le_max_right ..)

open scoped ENNReal
variable {C : Ac} [Abel C]
namespace Arena

lemma length_defect (ℓ : Length C ℝ≥0∞) {X} (S T : Sb X) :
    ℓ (S.defect T) = ℓ.eGap S T :=
  (ℓ.eGap_eq_sb ..).symm

private lemma inequality (ℓ : Length C ℝ≥0∞) {X Y Z : C}
    (H : Sb X) (M N : Sb Y) (L : Sb Z) (f : Mor X Y) (g : Mor Y Z) :
    ℓ.eGap M N ≤ ℓ.eGap (f.push H) N + ℓ.eGap (g.push M) L +
      ℓ.eGap (M ⊓ g.pull L) (N ⊔ f.push H) := by
  let R := M ⊓ g.pull L
  calc
    _ ≤ ℓ.eGap M R + (ℓ.eGap R (N ⊔ f.push H) + ℓ.eGap (N ⊔ f.push H) N) :=
       (ℓ.eGap_triangle ..).trans (add_le_add le_rfl (ℓ.eGap_triangle ..))
    _ = _ := by
      have e : ℓ.eGap (N ⊔ f.push H) N = ℓ.eGap (f.push H) N :=
        (congrArg (ℓ.eGap · N) (sup_comm ..)).trans (ℓ.eGap_sup_left _ le_rfl)
      have d : ℓ.eGap M R = ℓ.eGap M (g.pull L) := by
        unfold R
        rw [inf_comm]
        exact ℓ.eGap_inf_right _ le_rfl
      rw [e, d, ℓ.eGap_gc g, add_comm _ (ℓ.eGap (f.push H) N),
        ← add_assoc, add_comm (ℓ.eGap M _)]

theorem score_bound (x : Arena C n) (k : ℕ) (ℓ : Length C ℝ≥0∞) :
    ℓ (x.gauge k .mid) ≤ ℓ (x.gauge k .source) + ℓ (x.gauge k .target) + ℓ (x.hole k) := by
  have eqn : supply x.obj x.edge x.hi x.lo k =
      x.lower k ⊔ (Round.incoming x.obj x.edge k).push (x.upper _) := by
    cases k
    · simp [supply,Round.incoming,lower]
    · rfl
  simp only [gauge, hole, gap, eqn, length_defect, arrow, Runway.src, Runway.tgt]
  rw [Mor.aid_push]
  exact inequality ..

theorem cost_bound (x : Arena C n) (k) (ℓ : Length C ℝ) :
    x.cost ℓ k ≤ ℓ (x.hole k) := by
  apply max_le (ℓ.nonneg _)
  rw [sub_le_iff_le_add', ← ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (add_nonneg (ℓ.nonneg _) (ℓ.nonneg _)) (ℓ.nonneg _)),
    ENNReal.ofReal_add (add_nonneg (ℓ.nonneg _) (ℓ.nonneg _)) (ℓ.nonneg _),
    ENNReal.ofReal_add (ℓ.nonneg _) (ℓ.nonneg _)]
  exact x.score_bound k ℓ.en


end Arena
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream
