module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Crossing a level

For continuous functions on an interval that can only cross a particular
level strictly upwards (or strictly downwards). In particular this gives
uniqueness of reaching that level.

`OneWay.up`, `OneWay.down` assume derivative information just at the level.
`OneWay.deriv_up`, `OneWay.deriv_down` are for the common case of an available
derivative formula throughout. All four statements have strict conclusion
and so can also be used backwards from the other end.

For a non-strict conclusion from a local crossing hypothesis, see `pass`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay

set_option autoImplicit false

open Set Filter Topology

variable {f : ℝ → ℝ} {a b q : ℝ}

lemma right_le {t : ℝ} (ht : t ∈ Ico a b) : 𝓝[>] t ≤ 𝓝[Icc a b] t :=
  nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT ht.2)
    (fun _ h => ⟨ht.1.trans h.1.le, h.2⟩))

lemma pass (cont : ContinuousOn f (Icc a b))
    (out : ∀ t ∈ Ico a b, f t = q → ∀ᶠ u in 𝓝[>] t, f t ≤ f u)
    (ha : q ≤ f a) : ∀ ⦃x⦄, x ∈ Icc a b → q ≤ f x := by
  have closed : IsClosed (f ⁻¹' Ici q ∩ Icc a b) :=
    inter_comm _ _ ▸ cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  intro x hx
  refine closed.Icc_subset_of_forall_mem_nhdsWithin ha ?_ hx
  rintro t ⟨high, ht⟩
  rcases (show q ≤ f t from high).eq_or_lt with h | h
  · exact h.symm ▸ (out t ht h.symm)
  exact (right_le ht) ((cont _ ⟨ht.1, ht.2.le⟩) (le_mem_nhds h))

lemma rising {t d : ℝ} (der : HasDerivAt f d t) (pos : 0 < d) :
    (∀ᶠ u in 𝓝[<] t, f u < f t) ∧ (∀ᶠ u in 𝓝[>] t, f t < f u) := by
  have h : ∀ᶠ u in 𝓝[≠] t, 0 < slope f t u := der.tendsto_slope (lt_mem_nhds pos)
  constructor
  · filter_upwards [h.filter_mono (nhdsLT_le_nhdsNE t), self_mem_nhdsWithin] with u p l
    rw [slope_comm] at p
    exact (slope_pos_iff_of_le (le_of_lt l)).mp p
  · filter_upwards [h.filter_mono (nhdsGT_le_nhdsNE t), self_mem_nhdsWithin] with u p l
    exact (slope_pos_iff_of_le (le_of_lt l)).mp p

lemma falling {t d : ℝ} (der : HasDerivAt f d t) (neg : d < 0) :
    (∀ᶠ u in 𝓝[<] t, f t < f u) ∧ (∀ᶠ u in 𝓝[>] t, f u < f t) := by
  simpa only [Pi.neg_apply, neg_lt_neg_iff] using rising der.neg (neg_pos.mpr neg)

lemma up (ab : a < b) (cont : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, f x = q → ∃ d > 0, HasDerivAt f d x)
    (ha : q ≤ f a) : q < f b := by
  have ok : ∀ ⦃x⦄, x ∈ Icc a b → q ≤ f x := by
    refine pass cont ?_ ha
    intro t ht e
    obtain ⟨_, p, der⟩ := h t (Ico_subset_Icc_self ht) e
    exact (rising der p).2.mono fun _ l => l.le
  have hb := right_mem_Icc.mpr ab.le
  refine (ok hb).lt_of_ne (fun e => ?_)
  obtain ⟨_, p, der⟩ := h b hb e.symm
  obtain ⟨_, m, l⟩ := ((eventually_mem_set.mpr (Ico_mem_nhdsLT ab)).and (rising der p).1).exists
  exact l.not_ge (e ▸ ok (Ico_subset_Icc_self m))

lemma down (ab : a < b) (cont : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, f x = q → ∃ d < 0, HasDerivAt f d x)
    (ha : f a ≤ q) : f b < q := by
  refine neg_lt_neg_iff.mp (up (f := -f) ab cont.neg ?_ (neg_le_neg ha))
  intro x hx e
  obtain ⟨_, n, der⟩ := h x hx (neg_injective e)
  exact ⟨_, neg_pos.mpr n, der.neg⟩

variable {g : ℝ → ℝ}

lemma deriv_up (ab : a < b) (der : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (pos : ∀ x ∈ Icc a b, f x = q → 0 < g x)
    (ha : q ≤ f a) : q < f b :=
  up ab (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx e => ⟨_, pos x hx e, der x hx⟩) ha

lemma deriv_down (ab : a < b) (der : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (neg : ∀ x ∈ Icc a b, f x = q → g x < 0)
    (ha : f a ≤ q) : f b < q :=
  down ab (fun x hx => (der x hx).continuousAt.continuousWithinAt)
    (fun x hx e => ⟨_, neg x hx e, der x hx⟩) ha

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay
