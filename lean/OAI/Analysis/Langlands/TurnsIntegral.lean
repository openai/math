module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.Analysis.Langlands.Turns

/-!
# Periodization

Unfolding a sum over integer turns onto the line.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open MeasureTheory Set

variable {P a b : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

lemma integral_eq_tsum_turns (h : 0 < P) (a : ℝ) (hf : Integrable f) :
    (∫ u, f u) = ∑' n : ℤ, ∫ u in Ioc a (a + P), f (u + n * P) := by
  let S (n : ℤ) := Ioc (a + n * P) (a + P + n * P)
  have uniq (x : ℝ) : ∃! n, x ∈ S n := by
    simpa only [S, mem_Ioc, zsmul_eq_mul, ← lt_sub_iff_add_lt, ← sub_le_iff_le_add]
      using existsUnique_sub_zsmul_mem_Ioc h x a
  have all : ⋃ n, S n = (univ : Set ℝ) := by
    exact eq_univ_of_forall fun x => mem_iUnion.mpr (uniq x).exists
  rw [← setIntegral_univ, ← all, integral_iUnion]
  · refine tsum_congr fun n => ?_
    unfold S
    rw [← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_add_right]
  · exact fun _ => measurableSet_Ioc
  · exact fun _ _ hn => Set.disjoint_left.mpr fun {x} hx hy => hn ((uniq x).unique hx hy)
  · exact hf.integrableOn

/-- Unfold a sum over turns. -/
lemma integral_sum_turns (h : 0 < P) (c : ℝ) (hf : IntegrableOn f (Ioc a b)) :
    IntegrableOn (fun u => ∑ n ∈ turns P a b u, f (u + n * P)) (Ioc c (c + P)) ∧
      (∫ u in Ioc c (c + P), ∑ n ∈ turns P a b u, f (u + n * P)) = ∫ x in Ioc a b, f x := by
  obtain ⟨s,hs⟩ := turns_bound h a b c (c + P)
  let g := (Ioc a b).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioc).mpr hf
  have hg' (n : ℤ) : IntegrableOn (fun u => g (u + n * P)) (Ioc c (c + P)) :=
    ((measurePreserving_add_right volume (n * P)).integrable_comp hg.1 |>.mpr hg).integrableOn
  have gz {u : ℝ} {n : ℤ} (hn : n ∉ turns P a b u) :
      g (u + n * P) = 0 := indicator_of_notMem (mt (mem_turns h).mpr hn) _
  have eq : EqOn (fun u => ∑ n ∈ turns P a b u, f (u + n * P))
      (fun u => ∑ n ∈ s, g (u + n * P)) (Ioc c (c + P)) := by
    intro u hu
    dsimp only
    rw [← Finset.sum_subset (hs u (Ioc_subset_Icc_self hu)) (fun _ _ => gz)]
    exact Finset.sum_congr rfl fun n hn => (indicator_of_mem ((mem_turns h).mp hn) _).symm
  constructor
  · exact IntegrableOn.congr_fun (integrable_finsetSum s fun n _ => hg' n) eq.symm measurableSet_Ioc
  · rw [setIntegral_congr_fun measurableSet_Ioc eq,
      integral_finsetSum s (fun n _ => hg' n)]
    have target : (∫ x in Ioc a b, f x) = ∫ x, g x := (integral_indicator measurableSet_Ioc).symm
    rw [target, integral_eq_tsum_turns h c hg]
    exact (tsum_eq_sum fun n hn => setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      gz fun hnu => hn (hs u (Ioc_subset_Icc_self hu) hnu)).symm

end OAI.Analysis.Langlands
