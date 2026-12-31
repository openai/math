module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Change
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Differentiability criterion via Euler equality
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open Set Filter Topology
variable {I : Type} [Fintype I]

namespace Shape
variable {H : (I → ℝ) → ℝ} (h : Shape H)
include h

lemma lipschitz : LipschitzWith ⟨H 1, h.nn _⟩ H := by
  have le x y : H x ≤ H y + H 1 * dist x y := by
    have b : x ≤ y + (dist x y) • (1 : I → ℝ) := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, dist_eq_norm]
      exact (sub_le_iff_le_add'.mp
        ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i)))
    exact (h.mono b).trans ((h.add ..).trans_eq (by rw [h.scale dist_nonneg, mul_comm]))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have b := le y x
  rw [dist_comm] at b
  rw [Real.dist_eq, abs_le]
  change - (H 1 * dist x y) ≤ _ ∧ _ ≤ H 1 * dist x y
  constructor <;> linarith [le x y]

lemma change_of_diff {z} {L : (I → ℝ) →L[ℝ] ℝ} (d : HasFDerivAt H L z) (v) :
    change H z v = L v :=
  rightD_eq (h.line ..)
    (HasDerivAt.hasDerivWithinAt (d.hasLineDerivAt v)) (fun _ => rfl)

lemma diff_of_change {z} {L : (I → ℝ) →L[ℝ] ℝ}
    (d : ∀ v, change H z v = L v) : HasFDerivAt H L z := by
  refine h.lipschitz.hasFDerivAt_of_hasLineDerivAt_of_closure
    (s := univ) (by simp) (fun v _ => ?_)
  have hr (w) : RightD (fun t : ℝ => H (z + t • w)) (L w) := by
    rw [← d]; exact h.line ..
  have hl : HasDerivWithinAt (fun t : ℝ => H (z + t • v)) (L v) (Iio 0) 0 := by
    have rr : HasDerivWithinAt (fun t : ℝ => H (z + t • -v)) (L (-v)) (Ioi 0) (-0) := by
      rw [neg_zero]; exact hr _
    simpa [Function.comp_def] using
      rr.comp 0 ((hasDerivAt_id' (0 : ℝ)).neg.hasDerivWithinAt (s := Iio 0))
        (fun _ ht => neg_pos.mpr ht)
  have hl' : HasDerivWithinAt (fun t : ℝ => H (z + t • v)) (L v) (Iic 0) 0 := by simpa using hl
  have d := hl'.union (hr v)
  rw [Iic_union_Ioi, hasDerivWithinAt_univ] at d
  exact d

/-- Euler criterion: if directional changes on basis directions match
a linear map and add to predict H at z, they are the derivative. -/
lemma diff_criterion [DecidableEq I] {z} (hz : ∀ i, 0 < z i)
    (L : (I → ℝ) →L[ℝ] ℝ)
    (he : ∀ i, change H z (Pi.single i (z i)) = L (Pi.single i (z i)))
    (euler : L z = H z) :
    HasFDerivAt H L z := by
  have pos (v) (hv : 0 ≤ v) : change H z v ≤ L v := by
    have row (i) : change H z (Pi.single i (v i)) = L (Pi.single i (v i)) := by
      rw [show Pi.single i (v i) = (v i / z i) • Pi.single i (z i) from ?_,
        h.change_scale z (div_nonneg (hv i) (hz i).le), he, map_smul]
      · rfl
      · ext j
        by_cases hj : j = i
        · subst j
          simp [(hz i).ne']
        simp [hj]
    rw [← Finset.univ_sum_single v]
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simp [h.change_zero]
    | @insert i s ne ih =>
      rw [Finset.sum_insert ne, map_add]
      exact (h.change_add ..).trans (add_le_add (row i).le ih)
  have le (v) : change H z v ≤ L v := by
    obtain ⟨c, hc⟩ := (finite_range (fun i => -v i / z i)).bddAbove
    have vp : 0 ≤ v + c • z := by
      intro i
      change 0 ≤ v i + c * z i
      have b := (div_le_iff₀ (hz i)).mp (hc (mem_range_self i))
      linarith
    have a := h.change_add z (v + c • z) ((-c) • z)
    rw [h.change_radial, neg_smul, add_neg_cancel_right] at a
    have b := pos _ vp
    rw [map_add, map_smul, euler, smul_eq_mul] at b
    linarith
  refine h.diff_of_change ?_
  intro v
  apply le_antisymm (le v)
  have a := h.change_add z v (-v)
  rw [add_neg_cancel, h.change_zero] at a
  have b := le (-v)
  rw [map_neg] at b
  linarith

variable {J : Type} [Fintype J]

lemma radial_of_diff {z} {L : (I → ℝ) →L[ℝ] ℝ} (d : HasFDerivAt H L z) :
    L z = H z := by
  rw [← h.change_of_diff d]
  simpa using h.change_radial z 1

lemma product_diff
    {H' : (J → ℝ) → ℝ} (h' : Shape H')
    {G : (I × J → ℝ) → ℝ} (g : Shape G)
    {z w} (hz : ∀ i, 0 < z i) (hw : ∀ j, 0 < w j)
    {L M} (d : HasFDerivAt H L z) (d' : HasFDerivAt H' M w)
    (prod : G (grid z w) = H z * H' w)
    (rect : ∀ x y, Binary x → Binary y →
      change G (grid z w) (grid z w * grid x y) =
        change H z (z * x) * change H' w (w * y)) :
    HasFDerivAt G (tensorD L M) (grid z w) := by
  classical
  refine g.diff_criterion (z := grid z w) (fun _ => mul_pos (hz _) (hw _)) _ ?_ ?_
  · rintro ⟨i, j⟩
    let x (i') : ℝ := if i' = i then 1 else 0
    let y (j') : ℝ := if j' = j then 1 else 0
    have e : Pi.single (i, j) (grid z w (i, j)) = grid z w * grid x y := by
      ext ⟨i', j'⟩
      by_cases hi : i'=i <;> by_cases hj : j'=j <;> simp [grid, x, y, hi, hj]
    rw [e, rect x y, h.change_of_diff d, h'.change_of_diff d', grid_mul_grid, tensorD_grid]
    · intro k; unfold x; split <;> simp
    · intro k; unfold y; split <;> simp
  · rw [tensorD_grid, h.radial_of_diff d, h'.radial_of_diff d', prod]

end Shape

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
