module

public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import Mathlib.Tactic.LinearCombination

/-!
# Elementary solar distances

The `Law` of a `Shade` gives a realization in a CAT(0) space at each
label. We mostly work with the resulting elementary metric inequalities.
In particular a heating line has exact solar distances and interacts
with *all* distances through the same shift law as in the source.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Shade.Law

open _root_.Filter EN Lab
open scoped Topology

variable {X : Geo finiteKit} {A : Lab finiteKit}
variable {d : Shade X} (h : d.Law)
include h

omit h in
/-- A bounded quantity cannot be positive if it can always be amplified. -/
lemma no_gain {α : Type*} (f : α → ℝ) (B : ℝ) (hb : ∀ i, f i ≤ B)
    {c : ℝ} (hc : 1 < c) (more : ∀ i, ∃ j, c * f i ≤ f j) (i : α) : f i ≤ 0 := by
  let s := sSup (Set.range f)
  have upper j : f j ≤ s := le_csSup ⟨B, Set.forall_mem_range.mpr hb⟩ ⟨_,rfl⟩
  have pos : 0 < c := one_pos.trans hc
  have : c * s ≤ s := by
    rw [← le_div_iff₀' pos]
    refine csSup_le ⟨_,i,rfl⟩ (Set.forall_mem_range.mpr fun j => ?_)
    obtain ⟨k,hk⟩ := more j
    exact (le_div_iff₀' pos).mpr (hk.trans (upper k))
  exact (upper i).trans (le_of_not_gt fun p => not_lt_of_ge this (by
    simpa using mul_lt_mul_of_pos_right hc p))

variable {x y z w : State X A}

theorem nonneg (x y : State X A) : 0 ≤ d.D x y := by
  obtain ⟨F⟩ := h.exists_image A
  rw [← F.dist_pt]
  exact dist_nonneg

theorem self (x : State X A) : d.D x x = 0 :=
  le_antisymm ((h.le ..).trans_eq (dist_self _)) (h.nonneg ..)

theorem symm (x y : State X A) : d.D x y = d.D y x := by
  obtain ⟨F⟩ := h.exists_image A
  rw [← F.dist_pt, ← F.dist_pt, dist_comm]

theorem triangle (x y z : State X A) : d.D x z ≤ d.D x y + d.D y z := by
  obtain ⟨F⟩ := h.exists_image A
  simpa only [F.dist_pt] using dist_triangle (F.pt x) (F.pt y) (F.pt z)

theorem quad (x y z w : State X A) :
    d.D x w ^ 2 + d.D y z ^ 2 - d.D x z ^ 2 - d.D y w ^ 2 ≤
      2 * d.D x y * d.D z w := by
  obtain ⟨F⟩ := h.exists_image A
  simpa only [F.dist_pt] using CAT0.quadrilateral (F.pt x) (F.pt y) (F.pt z) (F.pt w)

/-- A pair is exact if its bracket with another pair of the same target
separation reaches their target bound. -/
theorem exact_of_quad (z w : State X A) (hlen : dist z w = dist x y)
    (ht : 2 * dist x y ^ 2 ≤ d.D x w ^ 2 + d.D y z ^ 2 - d.D x z ^ 2 - d.D y w ^ 2) :
    d.D x y = dist x y := by
  apply le_antisymm (h.le ..)
  apply le_of_sq_le_sq _ (h.nonneg ..)
  linear_combination
    ht + h.quad x y z w + (pow_le_pow_left₀ (h.nonneg ..) ((h.le ..).trans_eq hlen) 2) +
      sq_nonneg (d.D x y - d.D z w)

theorem pt_interp (F : d.Image A) (eq : d.D x y = dist x y)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    F.pt (interp x y t) = interp (F.pt x) (F.pt y) t := by
  apply eq_interp ht ht' <;> rw [F.dist_pt, F.dist_pt, eq]
  · rw [← dist_interp_left _ _ ht ht']; apply h.le
  · rw [← dist_interp_right _ _ ht ht']; apply h.le

theorem half (eq : d.D x y = dist x y) (z : State X A) :
    d.D (interp x y (1/2)) z ^ 2 ≤ (d.D x z ^ 2 + d.D y z ^ 2)/2 - dist x y ^ 2/4 := by
  obtain ⟨F⟩ := h.exists_image A
  have aux := dist_interp_sq_le (F.pt x) (F.pt y) (F.pt z)
    (t := 1/2) (by norm_num) (by norm_num)
  rw [← h.pt_interp F eq (by norm_num) (by norm_num),
    F.dist_pt, F.dist_pt, F.dist_pt, F.dist_pt, eq] at aux
  linear_combination aux

theorem half_half (e : d.D x y = dist x y) (e' : d.D z w = dist z w) :
    d.D (interp x y (1/2)) (interp z w (1/2)) ≤ (d.D x z + d.D y w)/2 := by
  obtain ⟨F⟩ := h.exists_image A
  rw [← F.dist_pt, ← F.dist_pt, ← F.dist_pt,
    h.pt_interp F e (by norm_num) (by norm_num), h.pt_interp F e' (by norm_num) (by norm_num)]
  linear_combination dist_interp_interp_le (F.pt x) (F.pt y) (F.pt z) (F.pt w)
    (t := 1/2) (by norm_num) (by norm_num)

theorem le_sq (x y : State X A) : d.D x y ^ 2 ≤ dist x y ^ 2 :=
  pow_le_pow_left₀ (h.nonneg ..) (h.le ..) 2

/-! ## Heat -/

theorem D_anchor (x : State X A) (t : ℝ) :
    d.D x (anchor X A t) = dist x (anchor X A t) := by
  apply le_antisymm (h.le ..)
  apply le_of_sq_le_sq _ (h.nonneg ..)
  have aux := h.half (h.line A t (-t)) x
  rw [interp_anchor _ _ _ _ (by norm_num) (by norm_num),
    show (1 - 1/2)*t + _ = (0 : ℝ) by ring, anchor_zero, h.symm, h.norm,
    h.symm _ x, h.symm _ x, dist_anchor_sq, dist_anchor_zero_sq, lon_anchor] at aux
  have small := h.le_sq x (anchor X A (-t))
  rw [dist_anchor_sq] at small ⊢
  linear_combination 2 * aux + small

theorem D_warm_self (x : State X A) (t : ℝ) :
    d.D (warm x t) x = dist (warm x t) x := by
  apply h.exact_of_quad (anchor X A t) 0
  · apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_anchor_zero_sq, dist_warm_self_sq]
  · rw [h.D_anchor, h.D_anchor, h.norm, h.norm, dist_anchor_sq, dist_anchor_sq,
      lon_warm, dist_warm_self_sq]
    exact le_of_eq (by ring)

private theorem loss_warm (x y : State X A) (t : ℝ) :
    d.D (warm x t) y ^ 2 - dist (warm x t) y ^ 2 ≤ d.D x y ^ 2 - dist x y ^ 2 := by
  rw [← sub_nonpos]
  apply no_gain
    (fun s => (d.D (warm x s) y ^ 2 - dist (warm x s) y ^ 2) - (d.D x y ^ 2 - dist x y ^ 2))
    (-(d.D x y ^ 2 - dist x y ^ 2)) (c := 2) _ (by norm_num) _ t
  · intro s
    linear_combination h.le_sq (warm x s) y
  · intro s
    use 2*s
    have half : interp (warm x (2*s)) x (1/2) = warm x s := by
      have m := interp_warm x x (2*s) 0 (t := 1/2) (by norm_num) (by norm_num)
      rwa [interp_self, warm_zero, show (1 - 1/2) * (2*s) + _ = s by ring] at m
    have m := h.half (h.D_warm_self x (2*s)) y
    rw [half, dist_warm_self_sq] at m
    rw [dist_warm_sq, dist_warm_sq]
    linear_combination 2 * m

theorem D_warm_sq (x y : State X A) (t : ℝ) :
    d.D (warm x t) y ^ 2 =
      d.D x y ^ 2 + 2*t*(lon x - lon y) + t^2 * X.rate A := by
  have rev := h.loss_warm (warm x t) y (-t)
  rw [warm_warm, add_neg_cancel, warm_zero] at rev
  have eq := le_antisymm (h.loss_warm x y t) rev
  rw [dist_warm_sq] at eq
  linear_combination eq

end OAI.NumberTheory.Langlands.BlochKato.Shade.Law
