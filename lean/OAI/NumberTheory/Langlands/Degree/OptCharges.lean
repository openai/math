module

public import OAI.NumberTheory.Langlands.Degree.OptInterval
public import OAI.NumberTheory.Langlands.Degree.CapacityPenalty
public import OAI.NumberTheory.Langlands.Degree.HNDefs
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Charged optimizers

If a closed sublattice retains unconstrained optimizers with all ordinary
charges incurred at its cuts, the same holds in intervals with endpoints
in the sublattice, by penalization.

Also proves upper semicontinuity in the domain cut of the capacity.
-/

public section

namespace OAI.NumberTheory.Langlands.Degree

open Filter
open scoped Topology NNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L) {a b x : L}

private lemma mem_opts_univ (v : ℝ) : x ∈ D.opts ⊥ ⊤ v ↔ D.IsOpt (-v) x := by
  simp [opts, IsOpt, reward_eq_net, optVal_bot]

lemma topOpt_univ (v : ℝ) : D.topOpt ⊥ ⊤ v = D.hn.ge (-v) :=
  le_antisymm ((D.mem_opts_univ v).mp (D.topOpt_mem bot_le v)).le_hn_ge
    (D.le_topOpt ((D.mem_opts_univ v).mpr (D.opt_hn_ge _)))

lemma botOpt_univ (v : ℝ) : D.botOpt ⊥ ⊤ v = D.hn.gt (-v) :=
  le_antisymm (D.botOpt_le ((D.mem_opts_univ v).mpr (D.opt_hn_gt _)))
    ((D.mem_opts_univ v).mp (D.botOpt_mem bot_le v)).hn_gt_le

lemma add_charges_reward (J : CutTilt L) (v : ℝ) (x : L) :
    (D + J.charges).reward v x = D.reward v x + ↑(-J.charge x) := by
  rw [reward, reward, add_apply, J.charges_apply, add_right_comm]

@[simp] lemma add_charges_eq_bot (J : CutTilt L) :
    (D + J.charges) x = ⊥ ↔ D x = ⊥ := by
  rw [add_apply, J.charges_apply, EReal.add_eq_bot_iff]
  simp

lemma add_charges_reward_eq_degree (J : CutTilt L) (v : ℝ) :
    (D + J.charges).reward v = (D + J.degree).reward (v - J.weightSum) := by
  funext x
  rw [reward, reward, CutTilt.charges, ← add_assoc, add_apply, flat_apply,
    add_assoc, ← EReal.coe_add]
  congr 2
  ring

lemma add_charges_penalize (J : CutTilt L) (a : L) (t : ℝ≥0) :
    D + CutTilt.charges ((t,a) :: J) = (D + J.charges).penalize a t := by
  rw [CutTilt.charges_cons, penalize]
  ac_rfl

lemma reward_fence_eq (a b : L) (v : ℝ) (t : ℝ≥0) (x : L) :
    D.reward v x + (↑(t:ℝ) : EReal) * fence a b x =
      ((D.penalize b t).penalize a t).reward (v + t) x + ↑(-(t * rk a)) := by
  rw [penalize_bonus, penalize_reward, fence, ← EReal.coe_mul,
    add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add, gap, inf_comm a x]
  congr 2
  ring

lemma charged_mem [MetricSpace L] [RankMetric L] {S : Set L} (hS : IsClosed S)
    (hin : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (hsu : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
    (h : ∀ J : CutTilt L, J.Uses (· ∈ S) → ∀ v,
      ∃ x ∈ S, x ∈ (D + J.charges).opts ⊥ ⊤ v)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) (hd : D a ≠ ⊥)
    (J : CutTilt L) (hJ : J.Uses (· ∈ S)) (v : ℝ) :
    (D + J.charges).topOpt a b v ∈ S ∧ (D + J.charges).botOpt a b v ∈ S := by
  let E := D + J.charges
  have hed : E a ≠ ⊥ := mt (D.add_charges_eq_bot _).mp hd
  refine E.extreme_opts_mem hS hed hab (fun w => E.opts_mem_of_penalty hS hin hsu hab
    (E.optVal_ne_bot ⟨le_rfl, hab⟩ hed w) ?_) v
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  let t : ℝ≥0 := ⟨r, hr⟩
  obtain ⟨x,hx,hx'⟩ := h ((t,a) :: (t,b) :: J) (by simpa [ha,hb]) (w + t)
  rw [D.add_charges_penalize, D.add_charges_penalize, mem_opts] at hx'
  refine ⟨x,hx,fun y => ?_⟩
  rw [show r = (t : ℝ) from rfl, E.reward_fence_eq a b w t, E.reward_fence_eq a b w t]
  exact add_le_add (hx'.2 y ⟨bot_le, le_top⟩) le_rfl

lemma tendsto_capacity_penalize_top (a : L) (v : ℝ) :
    Tendsto (fun t => (D.penalize a t).capacity ⊤ v) atTop (𝓝 (D.capacity a v)) := by
  rw [← EReal.tendsto_coe, ← D.optVal_bot]
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine ((D.tendsto_fence ⊥ a v).comp ht).congr' (.of_forall fun t => ?_)
  simp only [Function.comp_apply, coe_capacity, le_top, iSup_true]
  congr 1
  funext x
  rw [penalize_reward, fence, gap_eq_zero.mpr bot_le, zero_add, ← EReal.coe_mul, mul_neg]

lemma tendsto_capacity_penalize (a b : L) (v : ℝ) :
    Tendsto (fun t => (D.penalize a t).capacity b v) atTop (𝓝 (D.capacity (b ⊓ a) v)) := by
  have ht := ((D.tendsto_capacity_penalize_top a v).sub_const (D.capacity a v)).add_const
    (D.capacity (b ⊓ a) v)
  rw [sub_self, zero_add] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => D.le_capacity_penalize ..)
    (fun _ => sub_le_iff_le_add.mp (D.capacity_penalize_sub_le ..))

lemma capacity_le_of_penalty (a b : L) (v : ℝ) (t : ℝ≥0) :
    D.capacity b v ≤ (D.penalize a t).capacity ⊤ v + t * gap b a := by
  refine D.capacity_le_of_reward fun x hx d hd => ?_
  have : ↑(d + -(t * gap x a)) ≤ (D.penalize a t).reward v x := by
    rw [penalize_reward, EReal.coe_add]
    exact add_le_add hd le_rfl
  have h := EReal.coe_le_coe_iff.mp (this.trans (reward_le_capacity _ v le_top))
  rw [← sub_eq_add_neg, sub_le_iff_le_add] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (gap_mono_left hx _) t.2))

lemma capacity_lipschitz (a : L) :
    LipschitzWith ⟨rk a, rk_nonneg a⟩ (D.capacity a) := by
  erw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, Real.dist_eq, mul_comm]
  exact D.abs_capacity_sub_le ..

lemma capacity_continuous (a : L) : Continuous (D.capacity a) :=
  (D.capacity_lipschitz a).continuous

section
variable [MetricSpace L] [RankMetric L]

lemma upperSemicontinuous_capacity :
    UpperSemicontinuous (fun p : L × ℝ => D.capacity p.1 p.2) := by
  rintro ⟨a,v⟩ c hc
  obtain ⟨t,ht⟩ := ((D.tendsto_capacity_penalize_top a v).eventually (gt_mem_nhds hc)).exists
  have hf : Continuous (fun p : L × ℝ => (D.penalize a t).capacity ⊤ p.2 + t * gap p.1 a) :=
    ((capacity_continuous _ _).comp continuous_snd).add (continuous_const.mul
      (continuous_gap.comp (continuous_fst.prodMk continuous_const)))
  exact ((hf.tendsto (a,v)).eventually (gt_mem_nhds (by simpa using ht))).mono
    fun p h => lt_of_le_of_lt (D.capacity_le_of_penalty a p.1 p.2 t) h

lemma tendsto_capacity {ι : Type*} {l : Filter ι} {f : ι → L} {g : ι → ℝ} {v : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 v)) (hle : ∀ᶠ i in l, a ≤ f i) :
    Tendsto (fun i => D.capacity (f i) (g i)) l (𝓝 (D.capacity a v)) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [(((D.capacity_continuous a).tendsto _).comp hg).eventually (lt_mem_nhds hx),
      hle] with i hi hle
    exact lt_of_lt_of_le hi (D.capacity_mono hle _)
  · exact (hf.prodMk_nhds hg).eventually (D.upperSemicontinuous_capacity (a,v) x hx)

end

open scoped RankMetric in
lemma tendsto_capacity_iInf {ι : Type*} [Preorder ι] {f : ι → L} (hf : Antitone f) (v : ℝ) :
    Tendsto (fun i => D.capacity (f i) v) atTop (𝓝 (D.capacity (⨅ i, f i) v)) := by
  let := Ranked.metricSpace L
  exact D.tendsto_capacity (tendsto_atTop_iInf hf) tendsto_const_nhds (.of_forall (iInf_le f))

end OAI.NumberTheory.Langlands.Degree
