module

public import OAI.NumberTheory.Langlands.BlochKato.Shade.Law.Prism
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import Mathlib.Tactic.LinearCombination

/-!
# Solar interaction

Elementary properties of `Shade.j`: in any `Image` it's negative Busemann
of the direction represented by the first input, evaluated at the solar
image of the second. In particular we have the trap and Lipschitz estimates.
At the end we use the sector property to derive an interaction prism law.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Shade

open _root_.Filter EN Lab
open scoped Topology

variable {X : Geo finiteKit} {A B : Lab finiteKit} {d : Shade X}

def Image.dir (F : d.Image A) (x : State X A) : Tits F.Space :=
  titsEnd fun s => F.pt (dilate s x)

namespace Law

variable [IsCone X] (h : d.Law) {t : ℝ}
include h

section Tits

variable (F : d.Image A)

theorem ray (x : State X A) : IsGeoRay (fun t => F.pt (dilate t x)) := by
  refine IsGeoRay.of_dist (dist x 0) ?_
  intro s t hs ht
  apply le_antisymm
  · rw [F.dist_pt]
    exact (h.le ..).trans_eq (dist_dilate_dilate x hs ht)
  · have r := abs_dist_sub_le (F.pt (dilate s x)) (F.pt (dilate t x)) (F.pt 0)
    rw [F.dist_pt, h.norm, dist_dilate_zero _ hs, F.dist_pt, h.norm, dist_dilate_zero _ ht,
      ← sub_mul, abs_mul, abs_of_nonneg dist_nonneg] at r
    exact r

theorem dir_ray (x : State X A) (ht : 0 ≤ t) :
    (F.dir x).ray (F.pt 0) t = F.pt (dilate t x) := by
  simpa only [Image.dir, zero_dilate] using (h.ray F x).titsEnd_ray ht

theorem dir_speed (x : State X A) : dist (F.dir x) 0 = dist x 0 := by
  simpa only [Image.dir, zero_dilate, one_dilate, F.dist_pt, h.norm] using (h.ray F x).speed

theorem dir_le (x y : State X A) : dist (F.dir x) (F.dir y) ≤ dist x y := by
  apply le_of_tendsto (Tits.tendsto_ratio _ _ (F.pt 0) (F.pt 0))
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [h.dir_ray _ _ ht.le, h.dir_ray _ _ ht.le, F.dist_pt, div_le_iff₀' ht]
  exact (h.le ..).trans_eq (dist_dilate _ _ ht.le)

theorem dir_zero : F.dir 0 = 0 := by
  rw [← dist_eq_zero, h.dir_speed, dist_self]

private theorem neg_Q (x y : State X A) (ht : 0 ≤ t) :
    -(F.dir x).Q (F.pt 0) (F.pt y) t =
      ((t * dist x 0)^2 - d.D (dilate t x) y ^ 2) / (2 * t) := by
  rw [Tits.Q, h.dir_speed, h.dir_ray _ _ ht, dist_comm, F.dist_pt]
  ring

theorem j_eq (x y : State X A) :
    d.j x y = -(F.dir x).busemann (F.pt 0) (F.pt y) := by
  unfold j
  apply Tendsto.limUnder_eq
  apply (Tits.tendsto_Q ..).neg.congr'
  filter_upwards [eventually_ge_atTop 0] with t ht using h.neg_Q F x y ht

end Tits

/-- Trapping estimate: the approximation error in using radius t
is controlled by `dist y 0 ^ 2 / (2*t)`. -/
theorem trap (x y : State X A) (ht : 0 < t) :
    2*t*d.j x y + d.D (dilate t x) y ^ 2 - (t * dist x 0)^2 ∈ Set.Icc 0 (dist y 0 ^ 2) := by
  obtain ⟨F⟩ := h.exists_image A
  have l := neg_le_neg ((F.dir x).busemann_le_Q (F.pt 0) (F.pt y) ht)
  have r := neg_le_neg ((F.dir x).Q_le (F.pt 0) (F.pt y) ht)
  rw [h.neg_Q _ _ _ ht.le] at l r
  rw [dist_comm, F.dist_pt, h.norm] at r
  field_simp at l r
  rw [h.j_eq F]
  constructor
  · linear_combination l
  · linear_combination r


/-- Characterize interaction by any bounded-error trap. -/
theorem of_trap (x y : State X A) (z C : ℝ)
    (hz : ∀ s : ℝ, 0 < s →
      |2*s*z + d.D (dilate s x) y ^ 2 - (s * dist x 0)^2| ≤ C) :
    d.j x y = z := by
  by_contra ne
  obtain ⟨s,pos,big⟩ : ∃ s : ℝ, 0 < s ∧ C + dist y 0 ^ 2 < s * (2 * |d.j x y - z|) := by
    simp only [← div_lt_iff₀ (show 0 < 2 * |d.j x y - z| by
      have := sub_ne_zero.mpr ne
      positivity)]
    exact exists_gt (max _ _) |>.imp fun _ h => max_lt_iff.mp h
  obtain ⟨l,r⟩ := h.trap x y pos
  obtain ⟨l',r'⟩ := abs_le.mp (hz s pos)
  apply lt_irrefl (0 : ℝ)
  rcases abs_cases (d.j x y - z) with h | h <;> rw [h.1] at big
  · linear_combination big + r + l'
  · linear_combination big + l + r' + sq_nonneg (dist y 0)

theorem j_lim (x y : State X A) :
    Tendsto (fun t => ((t * dist x 0)^2 - d.D (dilate t x) y ^ 2) / (2 * t))
      atTop (𝓝 (d.j x y)) := by
  obtain ⟨F⟩ := h.exists_image A
  rw [h.j_eq F]
  apply (Tits.tendsto_Q ..).neg.congr'
  filter_upwards [eventually_ge_atTop 0] with t ht using h.neg_Q F x y ht

theorem j_zero_left (y : State X A) : d.j 0 y = 0 := by
  obtain ⟨F⟩ := h.exists_image A
  rw [h.j_eq F, h.dir_zero, Tits.zero_busemann, neg_zero]

theorem j_zero_right (x : State X A) : d.j x 0 = 0 := by
  obtain ⟨F⟩ := h.exists_image A
  rw [h.j_eq F, Tits.busemann_self, neg_zero]

theorem j_mixed (x y u v : State X A) :
    |(d.j x u - d.j x v) - (d.j y u - d.j y v)| ≤ dist x y * d.D u v := by
  obtain ⟨F⟩ := h.exists_image A
  simp only [h.j_eq F, neg_sub_neg, Tits.busemann_sub]
  apply (Tits.abs_busemann_sub ..).trans
  rw [F.dist_pt, mul_comm]
  exact mul_le_mul_of_nonneg_right (h.dir_le ..) (h.nonneg ..)

theorem abs_j (x y : State X A) :
    |d.j x y| ≤ dist x 0 * dist y 0 := by
  simpa only [h.j_zero_left, h.j_zero_right, h.norm, sub_zero] using h.j_mixed x 0 y 0

theorem j_gate (e : Gate A B) (x y : State X A) :
    d.j (push e x) (push e y) = d.j x y := by
  simp only [j, dist_push_zero, ← push_dilate, h.gate]

/-- Warming the observer translates interaction by expected longitude. -/
theorem j_warm (x y : State X A) (a : ℝ) : d.j x (warm y a) = d.j x y + a * lon x := by
  apply h.of_trap _ _ _ (dist y 0 ^ 2 + |2*a*lon y + a^2*X.rate A|)
  intro s pos
  rw [h.symm, h.D_warm_sq, h.symm, lon_dilate _ pos.le]
  obtain ⟨l,r⟩ := h.trap x y pos
  apply abs_le.mpr
  constructor
  · linear_combination l + sq_nonneg (dist y 0) + neg_le_abs (2*a*lon y + a^2*X.rate A)
  · linear_combination r + le_abs_self (2*a*lon y + a^2*X.rate A)

theorem j_warm_left (x y : State X A) (a : ℝ) :
    d.j (warm x a) y = d.j x y + a * lon y := by
  apply h.of_trap _ _ _ (dist y 0 ^ 2)
  intro s pos
  rw [dilate_warm _ _ pos.le, h.D_warm_sq, lon_dilate _ pos.le,
    mul_pow s (dist _ 0), dist_warm_zero_sq]
  obtain ⟨l,r⟩ := h.trap x y pos
  apply abs_le.mpr
  constructor
  · linear_combination l + sq_nonneg (dist y 0)
  · linear_combination r

theorem j_prism_zero (p : d.Prismatic)
    (x y : State X A) (z : State X B) :
    d.j (x ⊗ₑ z) (y ⊗ₑ 0) = d.j x y := by
  apply h.of_trap _ _ _ (dist y 0 ^ 2)
  intro s pos
  rw [dilate_tens, h.prism_sq p, dist_dilate_zero _ pos.le,
    mul_pow s (dist (x ⊗ₑ z) 0), dist_tens_zero_sq]
  obtain ⟨l,r⟩ := h.trap x y pos
  apply abs_le.mpr
  constructor
  · linear_combination l + sq_nonneg (dist y 0)
  · linear_combination r

theorem j_prism (p : d.Prismatic)
    (x y : State X A) (z : State X B) (a : ℝ) :
    d.j (x ⊗ₑ z) (y ⊗ₑ anchor X B a) = d.j x y + a * lon z := by
  have m := h.j_warm (x ⊗ₑ z) (warm y (-a) ⊗ₑ 0) a
  rw [h.j_prism_zero p, h.j_warm x, warm_tens, warm_warm, neg_add_cancel,
    warm_zero, lon_tens] at m
  rw [anchor, m]
  ring

end Law
end OAI.NumberTheory.Langlands.BlochKato.Shade
