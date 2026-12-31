module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Counter.Cash
public import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

/-!
# Scalar price at zero width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Counter

open scoped Classical

open Sheet
namespace Cash
variable {k I : Type} [NormedField k]

def peak (x : Sheet k I) :=
  (insert 0 x.support).sup' (Finset.insert_nonempty _ _) (fun i => ‖x i‖)

lemma to_peak (x : Sheet k I) (i) : ‖x i‖ ≤ peak x := by
  by_cases h : x i = 0
  · rw [h, norm_zero]
    exact le_trans (norm_nonneg _) (Finset.le_sup' (fun i => ‖x i‖)
      (Finset.mem_insert_self _ _))
  exact Finset.le_sup' (fun i => ‖x i‖) (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr h))

lemma peak_le {x : Sheet k I} {a} (h : ∀ i, ‖x i‖ ≤ a) : peak x ≤ a :=
  Finset.sup'_le _ _ (fun i _ => h i)

lemma peak_nn (x : Sheet k I) : 0 ≤ peak x :=
  le_trans (norm_nonneg _) (to_peak x 0)

lemma peak_at (x : Sheet k I) : ∃ i, peak x = ‖x i‖ := by
  obtain ⟨i, _, e⟩ := Finset.exists_mem_eq_sup' (Finset.insert_nonempty 0 x.support) (fun i => ‖x i‖)
  exact ⟨i, e⟩

lemma peak_zero : peak (0 : Sheet k I) = 0 :=
  le_antisymm (peak_le (by simp)) (peak_nn _)

lemma peak_cross (x y : Sheet k I) :
    peak (cross x y) = peak x * peak y := by
  apply le_antisymm
  · apply peak_le
    intro m
    obtain ⟨i, j, rfl⟩ := zip_surj m
    rw [cross_val, norm_mul]
    exact mul_le_mul (to_peak ..) (to_peak ..) (norm_nonneg _) (peak_nn _)
  obtain ⟨i, hi⟩ := peak_at x
  obtain ⟨j, hj⟩ := peak_at y
  rw [hi, hj, ← norm_mul, ← cross_val]
  exact to_peak ..

lemma peak_cell (i : Mark I) : peak (cell i : Sheet k I) = 1 := by
  refine le_antisymm (peak_le fun j => ?_) ?_
  · rw [cell_apply]
    split <;> simp
  · simpa only [cell_self, norm_one] using to_peak (cell i : Sheet k I) i

lemma peak_smul (a : k) (x : Sheet k I) :
    peak (a • x) = ‖a‖ * peak x := by
  refine le_antisymm (peak_le fun i => ?_) ?_
  · rw [Finsupp.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (to_peak ..) (norm_nonneg _)
  · obtain ⟨i, e⟩ := peak_at x
    rw [e]
    simpa using to_peak (a • x) i

variable [IsUltrametricDist k] {s : Set I}

lemma peak_turn (i : I) (a) (x : Sheet k I) :
    peak (turn i a x) ≤ peak x := by
  apply peak_le
  intro j
  conv_lhs => rw [← cells_sum x, map_sum, Finsupp.finsetSum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (peak_nn _)
  intro m _
  rw [map_smul, turn_cell, Finsupp.smul_apply, smul_eq_mul, norm_mul, strip_val]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) _) (to_peak ..)
  split
  · exact (Mat.run a (cell (m i)) (j i)).property
  · simp

lemma peak_add (x y : Sheet k I) :
    peak (x+y) ≤ max (peak x) (peak y) :=
  peak_le fun i => (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans
    (max_le_max (to_peak ..) (to_peak ..))

lemma peak_tagged {m n : Mark I} (hne : m ≠ n) (x y : Sheet k I) :
    peak (cross (cell m) x + cross (cell n) y) = max (peak x) (peak y) := by
  apply le_antisymm
  · simpa only [peak_cross, peak_cell, one_mul] using
      peak_add (cross (cell m) x) (cross (cell n) y)
  refine max_le (peak_le fun i => ?_) (peak_le fun i => ?_)
  · simpa [cross_val, cell_apply, hne.symm] using
      to_peak (cross (cell m) x + cross (cell n) y) (zip m i)
  · simpa [cross_val, cell_apply, hne] using
      to_peak (cross (cell m) x + cross (cell n) y) (zip n i)

lemma peak_pair {p} (hp : Active s p) (x y : Sheet k s) :
    peak ((model k s).pair p x y) = soft 0 (peak x) (peak y) := by
  simp only [soft, ite_eq_left, Pre.pair, Pre.tag, Pre.label, model_mark]
  apply peak_tagged
  obtain ⟨i, hi⟩ := hp.1
  intro e
  have := DFunLike.congr_fun e ⟨i, hp.2 hi⟩
  simp [hi] at this

variable (k s) in
def flat : Charge (model k s) where
  h := peak
  nn := peak_nn
  zero := peak_zero
  unit := peak_cell _
  prod := peak_cross
  act := peak_turn
  tag hp := ⟨0, le_rfl, fun x y _ _ => peak_pair hp x y⟩

lemma flat_width {p} (hp : Active s p) : (flat k s).width p = 0 := by
  apply Charge.width_eq
  rw [← (flat k s).unit]
  exact peak_pair hp _ _

theorem zero_room :
    ∃ C : Room k s, (∀ p, Active s p → C.width p = 0) ∧
      (∀ x, ∃ a : k, C.h x = ‖a‖) ∧
      ∀ x, x ∈ Submodule.span k (C.toPre.mark '' {m | m.On s}) := by
  refine ⟨⟨_, flat k s, peak_smul⟩, fun _ h => flat_width h, ?_, spans⟩
  intro x
  obtain ⟨i, e⟩ := peak_at x
  exact ⟨_, e⟩

end Cash

end OAI.NumberTheory.Langlands.BlochKato.Price.Counter
