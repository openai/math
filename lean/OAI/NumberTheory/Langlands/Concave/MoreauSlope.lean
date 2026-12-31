module

public import OAI.NumberTheory.Langlands.Concave.MoreauLimit
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Ascending slopes

A point is regular (finite ascending slope) iff proximal speed stays bounded.
Then `ascSlope` gives the sharp value. Otherwise speeds tend to infinity.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X]
variable {f : Concave X} {x : X} {t r s : ℝ}

/-- Ascending slope, for use on the regular set. -/
noncomputable def ascSlope (f : Concave X) (x : X) : ℝ := sInf {s | f.SlopeLe x s}

lemma SlopeLe.mono (h : f.SlopeLe x r) (hrs : r ≤ s) : f.SlopeLe x s :=
  ⟨h.mem, h.nonneg.trans hrs, fun _ hy ↦
    (h.le hy).trans (mul_le_mul_of_nonneg_right hrs dist_nonneg)⟩

lemma SlopeLe.regular (h : f.SlopeLe x r) : f.Regular x := ⟨r, h⟩

lemma Regular.mem (h : f.Regular x) : x ∈ f.dom := h.choose_spec.mem

lemma SlopeLe.ascSlope_le (h : f.SlopeLe x r) : f.ascSlope x ≤ r :=
  csInf_le (s := {s | f.SlopeLe x s}) ⟨0, fun _ h ↦ h.nonneg⟩ h

variable [CAT0 X] [CompleteSpace X]
variable (f)

lemma M_rise (ht : 0 < t) (hx : x ∈ f.dom) :
    f x + dist x (f.prox t x)^2 / (2*t) ≤ f.M t x := by
  simpa [dist_comm (f.prox t x) x] using f.gap ht x hx

lemma slopeLe_prox (ht : 0 < t) (x : X) :
    f.SlopeLe (f.prox t x) (dist x (f.prox t x) / t) := by
  refine ⟨f.prox_mem ht x, by positivity, fun y hy ↦ ?_⟩
  have d := pow_le_pow_left₀ dist_nonneg (dist_triangle x (f.prox t x) y) 2
  field_simp
  linear_combination (f.gap' ht x hy + d) / 2

lemma regular_prox (ht : 0 < t) (x : X) : f.Regular (f.prox t x) :=
  (f.slopeLe_prox ht x).regular

variable {f}

lemma SlopeLe.M_le (h : f.SlopeLe x s) (ht : 0 < t) :
    f.M t x ≤ f x + t * s^2 / 2 := by
  rw [f.M_eq ht]
  field_simp
  linear_combination
    2*t * h.le (f.prox_mem ht x) + sq_nonneg (dist x (f.prox t x) - t*s)

lemma SlopeLe.speed_le (h : f.SlopeLe x s) (ht : 0 < t) :
    dist x (f.prox t x) / t ≤ s := by
  apply le_of_sq_le_sq _ h.nonneg
  have d := (f.M_rise ht h.mem).trans (h.M_le ht)
  field_simp at d ⊢
  linear_combination d

lemma slopeLe_iff :
    f.SlopeLe x s ↔ ∀ t, 0 < t → dist x (f.prox t x) / t ≤ s := by
  refine ⟨fun h _ ht ↦ h.speed_le ht, fun h ↦ ?_⟩
  have H (y) (hy : y ∈ f.dom) : x ∈ f.dom ∧ f y - f x ≤ s * dist x y := by
    rw [sub_le_comm]
    apply f.recover
    intro t ht
    rw [sub_le_comm]
    exact ((sub_le_sub_right (f.le_M_self ht hy) _).trans (f.M_space_le ht _ _)).trans
      (mul_le_mul_of_nonneg_right (h _ ht) dist_nonneg)
  obtain ⟨y, hy⟩ := f.nonempty
  exact ⟨(H y hy).1, le_trans (by positivity) (h _ zero_lt_one), fun z hz ↦ (H z hz).2⟩

lemma Regular.slopeLe (h : f.Regular x) : f.SlopeLe x (f.ascSlope x) :=
  slopeLe_iff.mpr fun _ ht ↦ le_csInf (s := {s | f.SlopeLe x s}) h (fun _ hs ↦ hs.speed_le ht)

lemma Regular.slopeLe_iff (h : f.Regular x) : f.SlopeLe x s ↔ f.ascSlope x ≤ s :=
  ⟨fun hs ↦ hs.ascSlope_le, h.slopeLe.mono⟩

lemma eventually_speed_gt (h : ¬ f.SlopeLe x s) :
    ∀ᶠ t in 𝓝[>] 0, s < dist x (f.prox t x) / t := by
  rw [slopeLe_iff] at h
  push Not at h
  obtain ⟨r, hr, hs⟩ := h
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)]
    with t (ht : 0 < t) (hlt : t < r)
  exact hs.trans_le (f.speed_anti ht hlt.le x)

lemma tendsto_speed_atTop (h : ¬ f.Regular x) :
    Tendsto (fun t ↦ dist x (f.prox t x) / t) (𝓝[>] 0) atTop :=
  tendsto_atTop.2 fun _ ↦ (eventually_speed_gt (fun hs ↦ h hs.regular)).mono
    (fun _ ht ↦ ht.le)

lemma Regular.tendsto_speed (h : f.Regular x) :
    Tendsto (fun t ↦ dist x (f.prox t x) / t) (𝓝[>] 0) (𝓝 (f.ascSlope x)) := by
  apply tendsto_order.mpr
  constructor
  · exact fun _ ha ↦ eventually_speed_gt (fun hs ↦ ha.not_ge hs.ascSlope_le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht using (h.slopeLe.speed_le ht).trans_lt hb

lemma Regular.tendsto_M_rise (h : f.Regular x) :
    Tendsto (fun t ↦ (f.M t x - f x) / t) (𝓝[>] 0) (𝓝 (f.ascSlope x ^ 2 / 2)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((h.tendsto_speed.pow 2).div_const 2) tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hr := f.M_rise ht h.mem
    field_simp at hr ⊢
    linear_combination hr
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [div_le_iff₀ ht]
    linear_combination h.slopeLe.M_le ht

lemma Regular.tendsto_val_rise (h : f.Regular x) :
    Tendsto (fun t ↦ (f (f.prox t x) - f x) / t) (𝓝[>] 0) (𝓝 (f.ascSlope x ^ 2)) := by
  have hl := h.tendsto_M_rise.add ((h.tendsto_speed.pow 2).div_const 2)
  rw [add_halves] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [f.M_eq ht]
  field_simp
  ring

lemma slopeLe_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → X} {v : ι → ℝ}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 s))
    (h : ∀ᶠ i in l, f.SlopeLe (u i) (v i)) : f.SlopeLe x s := by
  apply slopeLe_iff.mpr
  intro t ht
  apply le_of_tendsto_of_tendsto
    ((hu.dist (f.tendsto_prox ht tendsto_const_nhds hu)).div_const t) hv
  filter_upwards [h] with i hi using hi.speed_le ht

lemma slope_envelope (f : Concave X) (hs : 0 < s) (x : X) :
    (f.envelope hs).ascSlope x = dist x (f.prox s x) / s := by
  refine tendsto_nhds_unique (f.slopeLe_envelope hs x).regular.tendsto_speed ?_
  have z : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have z' := z.const_add s
  rw [add_zero] at z'
  refine ((tendsto_const_nhds.dist
    (f.tendsto_prox hs z' tendsto_const_nhds)).div z' hs.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hp := add_pos hs ht
  have hc : dist x ((f.envelope hs).prox t x) = t/(s+t) * dist x (f.prox (s+t) x) := by
    have h := abs_dist_sub_le ((f.envelope hs).prox t x)
      (interp x (f.prox (s+t) x) (t/(s+t))) x
    rw [f.dist_prox_envelope hs ht x,
      dist_interp_left _ _ (div_pos ht hp).le ((div_le_one hp).mpr (by linarith)),
      abs_nonpos_iff, sub_eq_zero] at h
    rw [dist_comm]
    exact h
  rw [hc, Pi.div_apply]
  field_simp

end OAI.NumberTheory.Langlands.Concave
