module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic
public import OAI.Analysis.AsymptoticField.StandardScale.Elem
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Speed grid and durations

Elementary consequences of `Basic`.

* `exists_grid`: we can center two separated speeds.
* Away from `join` on either side, track duration: always subpower and
  shrinking at unit speed. Its logarithm varies by a polylog, which will
  allow integration even with losses like `1 / h`.
* For geodesic regimes we must resolve even a hierarchy of subpower
  scales; e.g., `poly_gap` since `clog clogN` is small compared to `jump`.
-/

open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField Set Filter
open scoped Topology

variable [Scale]
variable {x y : 𝓡}

/-! ## Logarithmic comparisons -/

lemma jump_pos : 0 < jump := by unfold jump; ctrop

lemma one_small_jump : 1 ≺ₐ jump := by unfold jump; ctrop

/-- A norm gap is a definite fraction of `clogN` in log coordinates. -/
lemma clog_gap (hx : 0 < x) (hy : 0 < y) (hxy : ‖x‖ < ‖y‖) :
    clogN ≼ₐ clog y - clog x :=
  not_not.mp (fun h => hxy.ne ((norm_eq_iff_clog hx hy).mpr h))

lemma norm_eq_one_of_clog (hx : 0 < x) (h : clog x ≺ₐ clogN) : ‖x‖ = 1 := by
  rw [← norm_one (α := 𝓡), eq_comm, norm_eq_iff_clog zero_lt_one hx, clog_one, sub_zero]
  exact h

lemma exp_pos_of_arch (h : x ≼ₐ clogN) : 0 < cexp x :=
  cexp_pos (exp_ok_of_arch h) (exp_ok_of_arch (by ctrop [h]))

lemma log_exp_of_arch (h : x ≼ₐ clogN) : clog (cexp x) = x :=
  clog_cexp (exp_ok_of_arch h) (exp_ok_of_arch (by ctrop [h]))

lemma poly_gap (hx : 0 < x) (hy : 0 < y) (h : jump / 16 ≤ clog y - clog x) : x ≺ₚ y := by
  refine (polyLogLT_iff_clog hx hy).mpr ⟨by tiny_linarith only [h, jump_pos], ?_⟩
  have k : clog clogN ≺ₐ jump := clog_clogN_archLT (by norm_num)
  ctrop [h, jump_pos, k]

/-! ## Basic times -/

lemma budget_pos : 0 < budget := exp_pos_of_arch (by ctrop)

lemma clog_budget : clog budget = -crpow clogN 0.99 := log_exp_of_arch (by ctrop)

lemma norm_budget : ‖budget‖ = 1 :=
  norm_eq_one_of_clog budget_pos (by rw [clog_budget]; ctrop)

lemma budget_small : budget ≺ₚ 1 := by
  apply poly_gap budget_pos zero_lt_one
  rw [clog_budget, clog_one, zero_sub, neg_neg]
  unfold jump
  ctrop

lemma budget_le_h (t : 𝓡) : budget ≤ h t := le_max_left ..

lemma h_pos (t) : 0 < h t :=
  budget_pos.trans_le (budget_le_h t)

lemma budget_tenth : budget < 1 / 10 := by ctrop [budget_small]

lemma h_lt_one (t : 𝓡) : h t < 1 := by
  have hb := budget_tenth
  refine max_lt (by tiny_linarith) (min_lt_iff.mpr ?_)
  unfold diskH neckH entry calm
  by_cases ht : t ≤ 1 / 2
  · left; tiny_linarith
  · right; tiny_linarith

private lemma unit_of_range (lo : budget ≤ x) (hi : x ≤ 1) : ‖x‖ = 1 :=
  le_antisymm ((norm_mono (budget_pos.le.trans lo) hi).trans_eq norm_one)
    (norm_budget.symm.trans_le (norm_mono budget_pos.le lo))

lemma norm_h (t : 𝓡) : ‖h t‖ = 1 :=
  unit_of_range (budget_le_h t) (h_lt_one t).le

lemma start_pos : 0 < start :=
  sub_pos.mpr (by unfold entry; ctrop [budget_small])

lemma start_lt : start < entry := sub_lt_self _ budget_pos

lemma after_calm {t} (h : calm ≤ t) : calm - budget < t :=
  (sub_lt_self _ budget_pos).trans_le h

/-! ## Speed grid -/

lemma safe_open (G : Grid) : IsOpen {V | G.Safe V} := by
  apply isOpen_iff_mem_nhds.mpr
  intro V (hv : G.Safe V)
  obtain ⟨z, hz, hzv⟩ := hv.near
  filter_upwards [
    lt_mem_nhds hv.pos,
    (hasDerivAt_clog hv.pos.ne').continuousAt.eventually
      (Metric.ball_mem_nhds (clog V) zero_lt_one)]
    with U up ud
  rw [dist_eq_norm] at ud
  have he := (norm_eq_iff_clog hv.pos up).mpr (by ctrop (mode := fine) [ud])
  refine ⟨up, hv.norm_lower.trans_eq he, he.symm.trans_le hv.norm_upper, z, hz, ?_⟩
  rw [← sub_add_sub_cancel (clog U) (clog V) z]
  have hd : clog U - clog V ≺ₐ jump := by unfold jump; ctrop (mode := fine) [ud]
  ctrop [hd, hzv]

/-- Even with two prescribed speeds (separated in exponent), we can
put both log-speeds on the grid: round the number of spacings. -/
theorem exists_grid (hx : 0 < x) (hy : 0 < y) (hxy : ‖x‖ < ‖y‖) (top : ℝ) :
    ∃ G : Grid, G.Center (clog x) ∧ G.Center (clog y) ∧ G.top = top := by
  let D := clog y - clog x
  let w := crpow clogN 0.125
  let k := cceil (D / w)
  have dh : clogN ≼ₐ D := clog_gap hx hy hxy
  have dp : 0 < D := sub_pos.mpr (clog_lt_clog hx (col_lt hy.le hxy))
  have kl : D / w ≤ k := le_cceil _
  have ku : k < D / w + 1 := cceil_lt_add_one _
  have wp : 0 < w := by ctrop
  have kp := (div_pos dp wp).trans_le kl
  refine ⟨⟨clog x, D / k, top, div_pos dp kp,
    by ctrop [kl, dp], by ctrop [ku, kp, dh]⟩,
    ⟨0, zero_mem _, by simp⟩, ⟨k, cceil_mem _, ?_⟩, rfl⟩
  change clog y = clog x + k * (D / k)
  rw [mul_div_cancel₀ _ kp.ne']
  exact (add_sub_cancel _ _).symm

/-! ## Duration on outward segments -/

lemma regular_diskH : Regular diskH := by unfold diskH; fun_prop

lemma regular_neckH : Regular neckH := by unfold neckH; fun_prop

lemma deriv_diskH (t : 𝓡) : HasDerivAt diskH 1 t :=
  ((hasDerivAt_id' t).sub_const _).add_const _

lemma deriv_neckH (t : 𝓡) : HasDerivAt neckH (-1) t :=
  ((hasDerivAt_id' t).const_sub _).add_const _

lemma mono_diskH : Monotone diskH :=
  fun _ _ hxy => add_le_add_left (sub_le_sub_right hxy _) _

lemma anti_neckH : Antitone neckH :=
  fun _ _ hxy => add_le_add_left (sub_le_sub_left hxy _) _

lemma h_le_diskH (hx : budget ≤ diskH x) : h x ≤ diskH x :=
  max_le hx (min_le_left ..)

lemma h_le_neckH (hx : budget ≤ neckH x) : h x ≤ neckH x :=
  max_le hx (min_le_right ..)

lemma diskH_lower (hx : start ≤ x) : budget ≤ diskH x := by
  unfold diskH
  unfold start at hx
  tiny_linarith

private lemma match_join : diskH join = neckH join :=
  congrArg (· + 2 * budget) (by norm_num [join, entry, calm])

lemma h_disk (hx : x ∈ Icc start join) : h x = diskH x := by
  rw [h, min_eq_left
    ((mono_diskH hx.2).trans (match_join.trans_le (anti_neckH hx.2)))]
  exact max_eq_right (diskH_lower hx.1)

lemma h_neck (hx : x ∈ Icc join calm) : h x = neckH x := by
  rw [h, min_eq_right ((anti_neckH hx.1).trans (match_join.symm.trans_le (mono_diskH hx.1)))]
  exact max_eq_right (by unfold neckH; tiny_linarith [hx.2, budget_pos])

lemma diskH_pos (hx : start ≤ x) : 0 < diskH x :=
  budget_pos.trans_le (diskH_lower hx)

lemma norm_diskH (hx : x ∈ Icc start 1) : ‖diskH x‖ = 1 := by
  refine unit_of_range (diskH_lower hx.1) ?_
  unfold diskH entry
  tiny_linarith only [hx.2, budget_tenth]

/-- Duration suitable for estimates: subpower with unit absolute derivative. -/
structure Duration (I : Set 𝓡) (c : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn c I
  pos : ∀ u ∈ I, 0 < c u
  deriv : ∀ u ∈ I, ∃ v, HasDerivWithinAt c v I u ∧ |v| = 1
  unit : ∀ u ∈ I, ‖c u‖ = 1

lemma diskH_duration {I} (h : I ⊆ Icc start 1) : Duration I diskH where
  ni := regular_diskH.ni.mono (subset_univ _)
  pos _ hu := diskH_pos (h hu).1
  deriv u _ := ⟨_, (deriv_diskH u).hasDerivWithinAt, abs_one⟩
  unit _ hu := norm_diskH (h hu)

/-- On one side of the motion, endpoints in order outward from the join.
In this direction, the duration gauge is decreasing. -/
@[expose] def Outward (s t : 𝓡) : Prop :=
  (start ≤ t ∧ t ≤ s ∧ s ≤ join) ∨ (join ≤ s ∧ s ≤ t ∧ t ≤ calm)

namespace Outward

variable {s t u : 𝓡}

lemma split (out : Outward s t) (hu : u ∈ uIcc s t) : Outward s u ∧ Outward u t := by
  rcases out with ⟨l, m, r⟩ | ⟨l, m, r⟩
  · rw [uIcc_of_ge m] at hu
    exact ⟨.inl ⟨l.trans hu.1, hu.2, r⟩, .inl ⟨l, hu.1, hu.2.trans r⟩⟩
  · rw [uIcc_of_le m] at hu
    exact ⟨.inr ⟨l, hu.1, hu.2.trans r⟩, .inr ⟨l.trans hu.1, hu.2, r⟩⟩

lemma first (out : Outward s t) (hu : u ∈ uIcc s t) : Outward s u := (out.split hu).1

lemma tail (out : Outward s t) (hu : u ∈ uIcc s t) : Outward u t := (out.split hu).2

lemma decrease (out : Outward s t) : h t ≤ h s := by
  rcases out with ⟨hl, ht, hr⟩ | ⟨hl, ht, hr⟩
  · rw [h_disk ⟨hl, ht.trans hr⟩, h_disk ⟨hl.trans ht, hr⟩]
    exact mono_diskH ht
  · rw [h_neck ⟨hl.trans ht, hr⟩, h_neck ⟨hl, ht.trans hr⟩]
    exact anti_neckH ht

private lemma from_formula {I : Set 𝓡} {d : 𝓡 → 𝓡} {v} (r : Regular d)
    (hd : ∀ u, HasDerivAt d v u) (hv : |v| = 1) (e : EqOn h d I) : Duration I h where
  ni := (r.ni.mono (subset_univ _)).congr e
  pos u _ := h_pos u
  deriv u hu := ⟨v, (hd u).hasDerivWithinAt.congr e (e hu), hv⟩
  unit u _ := norm_h u

lemma duration (out : Outward s t) : Duration (uIcc s t) h := by
  rcases out with ⟨l, m, r⟩ | ⟨l, m, r⟩
  · rw [uIcc_of_ge m]
    exact from_formula regular_diskH deriv_diskH abs_one fun _ hu =>
      h_disk ⟨l.trans hu.1, hu.2.trans r⟩
  · rw [uIcc_of_le m]
    exact from_formula regular_neckH deriv_neckH (by simp) fun _ hu =>
      h_neck ⟨l.trans hu.1, hu.2.trans r⟩

end Outward
end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
