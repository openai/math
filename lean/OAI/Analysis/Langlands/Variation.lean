module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Variation estimates for monotone paths
-/

public section

namespace OAI.Analysis.Langlands.Variation

open Set

variable {α E : Type*} [LinearOrder α]

lemma upper [PseudoMetricSpace E] {f : α → E} (g : α → ℝ) {B : ℝ}
    (h : ∀ {a b}, a ≤ b → dist (f b) (f a) ≤ g b - g a)
    (hg : ∀ a, 0 ≤ g a) (hB : ∀ a, g a ≤ B) :
    eVariationOn f univ ≤ ENNReal.ofReal B := by
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  change ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤ _
  simp_rw [edist_dist, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.sum_le_sum (fun i _ => h (hu i.le_succ))).trans ?_
  rw [Finset.sum_range_sub (fun i => g (u i))]
  exact (sub_le_self _ (hg _)).trans (hB _)

lemma congr [PseudoEMetricSpace E] {f g : α → E} {s : Set α}
    (h : ∀ a ∈ s, ∀ b ∈ s, edist (f a) (f b) = edist (g a) (g b)) :
    eVariationOn f s = eVariationOn g s := by
  apply iSup_congr
  rintro ⟨_, _, _, hu⟩
  exact Finset.sum_congr rfl (fun i _ => h _ (hu (i + 1)) _ (hu i))

lemma split [SeminormedAddCommGroup E] (p : α) {f high low : α → E}
    (hh : ∀ a ≤ p, high a = high p)
    (hl : ∀ a, p ≤ a → low a = low p)
    (hf : ∀ a, f a = high a + low a) :
    eVariationOn f univ = eVariationOn high univ + eVariationOn low univ := by
  have left : eVariationOn f (Iic p) = eVariationOn low (Iic p) := by
    refine congr (fun a ha b hb => ?_)
    rw [hf, hf, hh a ha, hh b hb, edist_add_left]
  have right : eVariationOn f (Ici p) = eVariationOn high (Ici p) := by
    refine congr (fun a ha b hb => ?_)
    rw [hf, hf, hl a ha, hl b hb, edist_add_right]
  have zl : eVariationOn high (Iic p) = 0 := (eVariationOn.eq_zero_iff _).2
    (fun a ha b hb => by rw [hh a ha, hh b hb, edist_self])
  have zr : eVariationOn low (Ici p) = 0 := (eVariationOn.eq_zero_iff _).2
    (fun a ha b hb => by rw [hl a ha, hl b hb, edist_self])
  rw [← Iic_union_Ici (a := p)]
  simp only [eVariationOn.union _ isGreatest_Iic isLeast_Ici, left, right, zl, zr,
    add_zero, zero_add]
  exact add_comm ..

end OAI.Analysis.Langlands.Variation
