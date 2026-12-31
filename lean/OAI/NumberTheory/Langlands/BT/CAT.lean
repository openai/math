module

public import OAI.NumberTheory.Langlands.AptMetric
import OAI.Geometry.Langlands.ClosedMidpointInduction
import OAI.NumberTheory.Langlands.Ramp.RampUncross
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# CAT(0) comparison in BT lattices

On any apartment and for a fixed outside point z, consider

    cost(w) = dist(w,z)^2 - dist(w,x)^2

where x is the origin of the apartment. This is affine along shifts.
It's submodular since squared distance is, and the subtracted term modular
on the apartment by the integral formula. Thus by uncrossing it is convex.
Comparison follows.
-/

noncomputable section

open MeasureTheory Set
namespace OAI.NumberTheory.Langlands.BT

open Geometry.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

section
variable [Charted X] [MetricSpace X] [BTMetric X] (x y z : X)

private def cost (f : Ramp) :=
  dist (apt x y f) z ^ 2 - dist (apt x y f) x ^ 2

private theorem cost_add (f : Ramp) (t : ℝ) :
    cost x y z (f.add t) = cost x y z f + 2 * t * (rk x - rk z) := by
  rw [cost, apt_add, BTMetric.dist_shift_left_sq, BTMetric.dist_shift_left_sq, cost]
  ring

private theorem cost_sort (f g : Ramp) :
    cost x y z (f ⊓ g) + cost x y z (f ⊔ g) ≤ cost x y z f + cost x y z g := by
  have hm : dist (apt x y (f ⊓ g)) x ^ 2 + dist (apt x y (f ⊔ g)) x ^ 2 =
      dist (apt x y f) x ^ 2 + dist (apt x y g) x ^ 2 := by
    have hi (a : Ramp) := (a.memLp_displacement x y).integrable_sq
    simp only [dist_apt_left_sq]
    rw [← integral_add (hi _) (hi _), ← integral_add (hi _) (hi _)]
    apply integral_congr_ae
    refine .of_forall (fun t => ?_)
    simp only [Ramp.inf_apply, Ramp.sup_apply]
    rcases le_total (f t) (g t) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have hs := BTMetric.dist_sup_add_dist_inf (apt x y f) (apt x y g) z z
  rw [sup_idem, inf_idem, ← apt_sup, ← apt_inf] at hs
  unfold cost
  linear_combination hs - hm

private theorem cost_mid (f g : Ramp) :
    cost x y z (f.mix g (1 / 2)) + cost x y z (f.mix g (1 / 2)) ≤
      cost x y z f + cost x y z g := by
  refine Ramp.midpoint_of_uncross
    (fun a b => cost x y z a + cost x y z b ≤ cost x y z f + cost x y z g)
    ?_ ?_ ?_ le_rfl
  · intro a b h t _
    have hs := cost_sort x y z a (b.add t)
    have he : a ⊔ b.add t = (b ⊔ a.add (-t)).add t := by
      ext
      dsimp
      rw [← max_add_add_right, neg_add_cancel_right, max_comm]
    rw [he, cost_add, cost_add] at hs
    linarith
  · exact fun a b h => (add_comm ..).trans_le h
  · intro a b c h ha hb
    refine le_of_tendsto' (x := Filter.atTop) ?_ h
    unfold cost
    have he : Continuous (fun w => dist w z ^ 2 - dist w x ^ 2) := by fun_prop
    exact (he.tendsto _ |>.comp (tendsto_apt x y ha)).add
      (he.tendsto _ |>.comp (tendsto_apt x y hb))

private theorem cost_mix (f g : Ramp) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cost x y z (f.mix g t) ≤ (1 - t) * cost x y z f + t * cost x y z g := by
  refine of_closed_midpoint (P := fun s =>
    cost x y z (f.mix g s) ≤ (1 - s) * cost x y z f + s * cost x y z g)
    (by simp) (by simp) ?_ ?_ ht ht'
  · intro a ha b hb _ h₁ h₂
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    have hm : f.mix g ((a + b) / 2) = (f.mix g a).mix (f.mix g b) (1 / 2) := by
      ext
      rw [Ramp.mix_apply _ _ (by linarith) (by linarith),
        Ramp.mix_apply _ _ (by norm_num) (by norm_num),
        Ramp.mix_apply _ _ ha ha', Ramp.mix_apply _ _ hb hb']
      ring
    rw [hm]
    linear_combination (cost_mid x y z (f.mix g a) (f.mix g b) + h₁ + h₂) / 2
  · refine isClosed_Icc.inter (isClosed_le ?_ (by fun_prop))
    unfold cost
    have := continuous_apt_mix x y f g
    fun_prop

private theorem comparison (f g : Ramp) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsComparisonPoint (apt x y f) (apt x y g) t (apt x y (f.mix g t)) := by
  intro z
  have hc := cost_mix x y z f g ht ht'
  unfold cost at hc
  have he := dist_apt_mix_sq x y f g 0 ht ht'
  rw [apt_zero] at he
  linear_combination hc + he

variable (X) in
private theorem charted_cat : CAT0 X where
  comparison x y _ ht ht' := ⟨_, by simpa using comparison x y 0 .id ht ht'⟩

end

public theorem flat_of_charted [h : Charted X] : Flat X where
  toCharted := h
  cat := charted_cat X
  apt_mix x y f g t := by
    have := charted_cat X
    let s := max 0 (min t 1)
    have hs : 0 ≤ s := le_max_left ..
    have hs' : s ≤ 1 := max_le zero_le_one (min_le_right ..)
    have hc := comparison x y f g hs hs'
    have hm : f.mix g t = f.mix g s := by
      ext
      rw [Ramp.mix_apply _ _ hs hs']
      rfl
    rw [hm, ← interp_clamp]
    exact eq_interp hs hs' (hc.dist_left hs hs').le (hc.dist_right hs hs').le

public instance aptAPI : AptAPI where
  flat X _ _ _ _ := by
    have := charted X
    exact flat_of_charted

end OAI.NumberTheory.Langlands.BT
