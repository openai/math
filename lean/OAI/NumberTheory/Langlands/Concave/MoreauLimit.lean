module

public import OAI.NumberTheory.Langlands.Concave.MoreauTime
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Short-time limits and recovery
-/

public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X] [CompleteSpace X]
variable (f : Concave X) {s t : ℝ} {x : X}

lemma M_le_val_prox (ht : 0 < t) (x : X) : f.M t x ≤ f (f.prox t x) := by
  rw [f.M_eq ht]
  exact sub_le_self _ (by positivity)

lemma tendsto_prox_of_bound {a : ℝ} (h : ∀ᶠ t in 𝓝[>] 0, a ≤ f.M t x) :
    Tendsto (fun t ↦ f.prox t x) (𝓝[>] 0) (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have z : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have z' := (z.const_mul 2).mul_const (f (f.prox 1 x) - a)
  rw [mul_zero, zero_mul] at z'
  filter_upwards [h, self_mem_nhdsWithin, z.eventually (gt_mem_nhds zero_lt_one),
    z'.eventually (gt_mem_nhds (pow_pos hε 2))]
    with t ht (hp : 0 < t) (hlt : t < 1) hb
  rw [dist_comm]
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  apply lt_of_le_of_lt _ hb
  rw [← div_le_iff₀' (by positivity : 0 < 2*t)]
  rw [f.M_eq hp] at ht
  linear_combination ht + f.val_prox_mono hp hlt.le x

lemma recover {a : ℝ} (h : ∀ t, 0 < t → a ≤ f.M t x) : x ∈ f.dom ∧ a ≤ f x := by
  have he : ∀ᶠ t in 𝓝[>] 0, a ≤ f.M t x := by
    filter_upwards [self_mem_nhdsWithin] with t ht using h t ht
  apply (f.isClosed a).mem_of_tendsto (f.tendsto_prox_of_bound he)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ⟨f.prox_mem ht _, (h t ht).trans (f.M_le_val_prox ht _)⟩

lemma recover_iff {a : ℝ} :
    (x ∈ f.dom ∧ a ≤ f x) ↔ ∀ t, 0 < t → a ≤ f.M t x :=
  ⟨fun h _ ht ↦ h.2.trans (f.le_M_self ht h.1), f.recover⟩

lemma tendsto_prox_zero (hx : x ∈ f.dom) :
    Tendsto (fun t ↦ f.prox t x) (𝓝[>] 0) (𝓝 x) :=
  f.tendsto_prox_of_bound (a := f x) (by
    filter_upwards [self_mem_nhdsWithin] with _ ht using f.le_M_self ht hx)

lemma tendsto_val_prox_zero (hx : x ∈ f.dom) :
    Tendsto (fun t ↦ f (f.prox t x)) (𝓝[>] 0) (𝓝 (f x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (ha.trans_le (f.le_M_self ht hx)).trans_le (f.M_le_val_prox ht x)
  · intro a ha
    have h := (f.tendsto_prox_zero hx).eventually
      ((f.isClosed a).isOpen_compl.mem_nhds (fun h ↦ ha.not_ge h.2))
    filter_upwards [h, self_mem_nhdsWithin] with t h (ht : 0 < t)
    exact lt_of_not_ge fun he ↦ h ⟨f.prox_mem ht _, he⟩

lemma tendsto_M_zero (hx : x ∈ f.dom) :
    Tendsto (fun t ↦ f.M t x) (𝓝[>] 0) (𝓝 (f x)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (f.tendsto_val_prox_zero hx)
  · filter_upwards [self_mem_nhdsWithin] with _ ht using f.le_M_self ht hx
  · filter_upwards [self_mem_nhdsWithin] with _ ht using f.M_le_val_prox ht x

lemma tendsto_displacement_sq_div_zero (hx : x ∈ f.dom) :
    Tendsto (fun t ↦ dist x (f.prox t x)^2 / t) (𝓝[>] 0) (𝓝 0) := by
  have h := ((f.tendsto_val_prox_zero hx).sub (f.tendsto_M_zero hx)).const_mul 2
  rw [sub_self, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [f.M_eq ht]
  field_simp
  ring

lemma tendsto_M_zero_of_notMem (hx : x ∉ f.dom) :
    Tendsto (fun t ↦ f.M t x) (𝓝[>] 0) atBot := by
  apply tendsto_atBot.mpr
  intro a
  have hn : ¬ ∀ t, 0 < t → a ≤ f.M t x := fun h ↦ hx (f.recover h).1
  push Not at hn
  obtain ⟨t, ht, ht'⟩ := hn
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)]
    with s (hs : 0 < s) (hst : s < t)
  exact (f.M_mono hs hst.le x).trans ht'.le

lemma recover_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {r a : ι → ℝ}
    {u : ι → X} {b : ℝ} (hr : Tendsto r l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 b))
    (hu : Tendsto u l (𝓝 x)) (h : ∀ᶠ i in l, a i ≤ f.M (r i) (u i)) :
    x ∈ f.dom ∧ b ≤ f x := by
  apply f.recover
  intro t ht
  apply le_of_tendsto_of_tendsto ha (f.tendsto_M ht tendsto_const_nhds hu)
  filter_upwards [h, hr.eventually self_mem_nhdsWithin,
    hr.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht))]
    with i hi (hp : 0 < r i) (hlt : r i < t)
  exact hi.trans (f.M_mono hp hlt.le _)

end OAI.NumberTheory.Langlands.Concave
