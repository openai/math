module
public import OAI.NumberTheory.BSD.Prob.Degree.Call
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Fee
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Tightness of energy tails

Definitions and analytic part (independent of energy). Tail area `tailEnergy`
is used when `HasTail`, i.e. integrability, equivalent to finite energy.
`TailLimit` is convergence of the integrand. `Safe` is tightness without
requiring convergence. This file proves finite area and lower semicontinuity
in limits with bounded area; and exact area convergence iff tightness.
Also transfer under adding fees.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR Filter Topology MeasureTheory Set

variable {L : Type*} [RankLat L] (D : Degree L)

def tailDensity (s : ℝ) : ℝ := D.call s + D.put (-s)

def tailPart (t u : ℝ) : ℝ := ∫ s in Ioc t u, D.tailDensity s

def tailEnergy (t : ℝ) : ℝ := ∫ s in Ioi t, D.tailDensity s

def HasTail : Prop := IntegrableOn D.tailDensity (Ioi 0)

lemma tailDensity_nonneg (s : ℝ) : 0 ≤ D.tailDensity s :=
  add_nonneg (D.call_nonneg s) (D.put_nonneg (-s))

lemma antitone_tailDensity : Antitone D.tailDensity :=
  fun _ _ h => add_le_add (D.antitone_call h) (D.monotone_put (neg_le_neg h))

lemma continuous_tailDensity : Continuous D.tailDensity :=
  D.continuous_call.add (D.continuous_put.comp continuous_neg)

variable {s t u c : ℝ}

lemma tailPart_nonneg (t u : ℝ) : 0 ≤ D.tailPart t u := integral_nonneg D.tailDensity_nonneg

lemma tailEnergy_nonneg (t : ℝ) : 0 ≤ D.tailEnergy t := integral_nonneg D.tailDensity_nonneg

lemma integrable_tailPart (t u : ℝ) : IntegrableOn D.tailDensity (Ioc t u) :=
  D.continuous_tailDensity.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma tailPart_anti (hst : s ≤ t) (u : ℝ) : D.tailPart t u ≤ D.tailPart s u :=
  setIntegral_mono_set (D.integrable_tailPart ..) (.of_forall D.tailDensity_nonneg)
    (.of_forall fun _ hx => Ioc_subset_Ioc_left hst hx)

lemma tendsto_tailEnergy_zero : Tendsto D.tailEnergy atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_id

private lemma integrable_tail_of (h : IntegrableOn D.tailDensity (Ioi t)) (s : ℝ) :
    IntegrableOn D.tailDensity (Ioi s) :=
  ((D.integrable_tailPart s t).union h).mono_set fun x hx =>
    (le_or_gt x t).imp (fun g => ⟨hx, g⟩) id

namespace HasTail
variable {D} (h : D.HasTail)
include h

lemma int (t : ℝ) : IntegrableOn D.tailDensity (Ioi t) :=
  D.integrable_tail_of h t

lemma split (hst : s ≤ t) : D.tailEnergy s = D.tailPart s t + D.tailEnergy t := by
  unfold tailEnergy tailPart
  rw [← Ioc_union_Ioi_eq_Ioi hst, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (D.integrable_tailPart ..) (h.int t)]

lemma antitone : Antitone D.tailEnergy := by
  intro s t hst
  rw [h.split hst]
  exact le_add_of_nonneg_left (D.tailPart_nonneg ..)

lemma part_le (s t : ℝ) : D.tailPart s t ≤ D.tailEnergy s :=
  setIntegral_mono_set (h.int s) (.of_forall D.tailDensity_nonneg)
    (.of_forall fun _ hx => hx.1)

lemma tendsto_part (s : ℝ) : Tendsto (D.tailPart s) atTop (𝓝 (D.tailEnergy s)) := by
  refine (intervalIntegral_tendsto_integral_Ioi s (h.int s) tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact intervalIntegral.integral_of_le ht

end HasTail

lemma tailPart_bound_iff :
    (∀ u, D.tailPart t u ≤ c) ↔ D.HasTail ∧ D.tailEnergy t ≤ c := by
  refine ⟨fun h => ?_, fun ⟨h,g⟩ _ => (h.part_le ..).trans g⟩
  have k : D.HasTail := by
    apply D.integrable_tail_of (t := t)
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded c t
      (fun _ => D.integrable_tailPart ..) tendsto_id
    filter_upwards [eventually_ge_atTop t] with u hu
    simp only [id_eq, Real.norm_of_nonneg (D.tailDensity_nonneg _),
      intervalIntegral.integral_of_le hu]
    exact h u
  exact ⟨k, le_of_tendsto (k.tendsto_part t) (.of_forall h)⟩

section comparison
variable {D} {M : Type*} [RankLat M] {E : Degree M}

lemma tailPart_mono (h : D.tailDensity ≤ E.tailDensity) (t u : ℝ) :
    D.tailPart t u ≤ E.tailPart t u :=
  setIntegral_mono (D.integrable_tailPart ..) (E.integrable_tailPart ..) h

lemma tailPart_le_translate (h : ∀ s, D.tailDensity (s + c) ≤ E.tailDensity s) (t u : ℝ) :
    D.tailPart (t+c) u ≤ E.tailPart t (u-c) := by
  rcases le_total u (t+c) with k|k
  · exact (by simp [tailPart, Ioc_eq_empty_of_le k] : D.tailPart (t+c) u = 0).trans_le
      (E.tailPart_nonneg ..)
  have k' : t ≤ u-c := le_sub_iff_add_le.mpr k
  have hc : Continuous (fun s => D.tailDensity (s + c)) :=
    D.continuous_tailDensity.comp (continuous_id.add continuous_const)
  have l := intervalIntegral.integral_comp_add_right (a := t) (b := u-c) D.tailDensity c
  rw [sub_add_cancel, intervalIntegral.integral_of_le k, intervalIntegral.integral_of_le k'] at l
  unfold tailPart
  rw [← l]
  exact setIntegral_mono (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (E.integrable_tailPart ..) h

lemma HasTail.le_translate (k : E.HasTail)
    (h : ∀ s, D.tailDensity (s + c) ≤ E.tailDensity s) (t : ℝ) :
    D.HasTail ∧ D.tailEnergy (t+c) ≤ E.tailEnergy t :=
  D.tailPart_bound_iff.mp fun _ => (tailPart_le_translate h ..).trans (k.part_le ..)

lemma HasTail.mono (k : E.HasTail) (h : D.tailDensity ≤ E.tailDensity) : D.HasTail :=
  (k.le_translate (D := D) (c := 0) (fun s => by simpa using h s) 0).1

end comparison

section fee
variable {J : Type*} [Fintype J] (V : J → L) (a : J → ℝ)

lemma tailDensity_fee_le (s : ℝ) :
    (D.fee V a).tailDensity (s + volumeFee a) ≤ D.tailDensity s :=
  add_le_add (by simpa using D.call_fee_le V a (s + volumeFee a))
    ((D.put_fee_le V a _).trans (D.monotone_put (neg_le_neg
      (le_add_of_nonneg_right (volumeFee_nonneg a)))))

lemma tailDensity_le_fee (s : ℝ) :
    D.tailDensity (s + volumeFee a) ≤ (D.fee V a).tailDensity s :=
  add_le_add ((D.antitone_call (le_add_of_nonneg_right (volumeFee_nonneg a))).trans
      (D.le_call_fee V a s))
    (by simpa only [sub_eq_add_neg, neg_add] using D.le_put_fee V a (-s))

lemma HasTail.fee {D : Degree L} (h : D.HasTail) : (D.fee V a).HasTail :=
  (h.le_translate (D.tailDensity_fee_le V a) 0).1

lemma hasTail_fee : (D.fee V a).HasTail ↔ D.HasTail :=
  ⟨fun h => (h.le_translate (D.tailDensity_le_fee V a) 0).1, fun h => h.fee V a⟩

end fee

variable {ι : Type*} {K : ι → Type*} [∀ i, RankLat (K i)]

/-- No escape: for each tolerance, a sufficiently far cutoff makes
the tail beyond it eventually small (uniformly up to arbitrary finite
further cutoff). In particular the areas are eventually finite. -/
def Safe (l : Filter ι) (d : ∀ i, Degree (K i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in l, ∀ u, (d i).tailPart t u ≤ ε

def TailLimit (l : Filter ι) (d : ∀ i, Degree (K i)) (D : Degree L) : Prop :=
  ∀ s, Tendsto (fun i => (d i).tailDensity s) l (𝓝 (D.tailDensity s))

variable {D} {l : Filter ι} {d : ∀ i, Degree (K i)}

namespace Safe
variable (h : Safe l d)
include h

lemma mono_left {k : Filter ι} (hk : k ≤ l) : Safe k d := by
  intro ε he
  obtain ⟨t, ht, g⟩ := h ε he
  exact ⟨t, ht, g.filter_mono hk⟩

lemma comp {κ : Type*} {f : κ → ι} {k : Filter κ} (hf : Tendsto f k l) :
    Safe k (fun i => d (f i)) := by
  intro ε he
  obtain ⟨t, ht, g⟩ := h ε he
  exact ⟨t, ht, hf.eventually g⟩

lemma hasTail : ∀ᶠ i in l, (d i).HasTail := by
  obtain ⟨t, -, g⟩ := h 1 zero_lt_one
  filter_upwards [g] with i hi using ((d i).tailPart_bound_iff.mp hi).1

lemma tail (ε : ℝ) (he : 0 < ε) : ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in l, (d i).tailEnergy t ≤ ε := by
  obtain ⟨t,ht,g⟩ := h ε he
  exact ⟨t, ht, g.mono fun i hi => ((d i).tailPart_bound_iff.mp hi).2⟩

lemma tail_eventually (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ᶠ i in l, (d i).tailEnergy t ≤ ε := by
  obtain ⟨t,-,g⟩ := h.tail ε he
  filter_upwards [eventually_ge_atTop t] with s hs
  filter_upwards [h.hasTail, g] with i k hi using (k.antitone hs).trans hi

omit h in
lemma of_tail (hf : ∀ᶠ i in l, (d i).HasTail)
    (g : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in l, (d i).tailEnergy t ≤ ε) :
    Safe l d := by
  intro ε he
  obtain ⟨t, ht, ht'⟩ := g ε he
  exact ⟨t, ht, (hf.and ht').mono fun i => (d i).tailPart_bound_iff.mpr⟩

variable {M : ι → Type*} [∀ i, RankLat (M i)] {e : ∀ i, Degree (M i)}

lemma of_le_translate (c : ℝ)
    (g : ∀ᶠ i in l, ∀ s, (e i).tailDensity (s+c) ≤ (d i).tailDensity s) :
    Safe l e := by
  intro ε he
  obtain ⟨t,ht,a⟩ := h ε he
  refine ⟨max (t+c) t, ht.trans_le (le_max_right ..), ?_⟩
  filter_upwards [a,g] with i hi gi u
  exact ((e i).tailPart_anti (le_max_left ..) _).trans ((tailPart_le_translate gi ..).trans (hi _))

lemma mono (g : ∀ᶠ i in l, (e i).tailDensity ≤ (d i).tailDensity) : Safe l e :=
  h.of_le_translate 0 (g.mono fun _ hi s => by simpa using hi s)

lemma mono_call_put (g : ∀ᶠ i in l, (e i).call ≤ (d i).call ∧ (e i).put ≤ (d i).put) :
    Safe l e :=
  h.mono (g.mono fun _ hi _ => add_le_add (hi.1 _) (hi.2 _))

lemma fee {J : Type*} [Fintype J] (V : ∀ i, J → K i) (a : J → ℝ) :
    Safe l (fun i => (d i).fee (V i) a) :=
  h.of_le_translate _ (.of_forall fun i => (d i).tailDensity_fee_le _ _)

end Safe

lemma safe_fee {J : Type*} [Fintype J] (V : ∀ i, J → K i) (a : J → ℝ) :
    Safe l (fun i => (d i).fee (V i) a) ↔ Safe l d :=
  ⟨fun h => h.of_le_translate _ (.of_forall fun i => (d i).tailDensity_le_fee _ _),
    fun h => h.fee _ _⟩

lemma HasTail.safe_const (h : D.HasTail) : Safe l (fun _ => D) := by
  intro ε he
  obtain ⟨t,ht,g⟩ := ((eventually_gt_atTop 0).and
    (D.tendsto_tailEnergy_zero.eventually (ge_mem_nhds he))).exists
  exact ⟨t,ht,.of_forall fun _ u => (h.part_le t u).trans g⟩

namespace TailLimit

lemma of_call_put (hc : ∀ s, Tendsto (fun i => (d i).call s) l (𝓝 (D.call s)))
    (hp : ∀ s, Tendsto (fun i => (d i).put s) l (𝓝 (D.put s))) :
    TailLimit l d D :=
  fun s => (hc s).add (hp (-s))

variable (h : TailLimit l d D)
include h

private lemma uniform :
    TendstoLocallyUniformly (fun i => (d i).tailDensity) D.tailDensity l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε he x
  have ct := D.continuous_tailDensity.tendsto x
  obtain ⟨a,ha,ha'⟩ : ∃ a < x, D.tailDensity a < D.tailDensity x + ε/2 := by
    have lo : ∀ᶠ a in 𝓝[<] x, a < x := self_mem_nhdsWithin
    exact (lo.and ((ct.eventually (gt_mem_nhds (by linarith only [he]))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨b,hb,hb'⟩ : ∃ b > x, D.tailDensity x - ε/2 < D.tailDensity b := by
    have hi : ∀ᶠ b in 𝓝[>] x, x < b := self_mem_nhdsWithin
    exact (hi.and ((ct.eventually (lt_mem_nhds (by linarith only [he]))).filter_mono
      nhdsWithin_le_nhds)).exists
  refine ⟨Icc a b, Icc_mem_nhds ha hb, ?_⟩
  filter_upwards [tendsto_order.mp (h a) |>.2 _ ha', tendsto_order.mp (h b) |>.1 _ hb']
    with i ai bi y hy
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [ai, hb', D.antitone_tailDensity hy.2, (d i).antitone_tailDensity hy.1]
  · linarith only [bi, ha', D.antitone_tailDensity hy.1, (d i).antitone_tailDensity hy.2]

lemma part (t u : ℝ) :
    Tendsto (fun i => (d i).tailPart t u) l (𝓝 (D.tailPart t u)) := by
  have k := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp h.uniform (Icc t u) isCompact_Icc)
  rw [Metric.tendsto_nhds]
  intro ε he
  let c := volume.real (Ioc t u)
  have hc : 0 < c+1 := by unfold c; positivity
  filter_upwards [k _ (div_pos he hc)] with i hi
  rw [dist_comm, dist_eq_norm, tailPart, tailPart,
    ← integral_sub (D.integrable_tailPart ..) ((d i).integrable_tailPart ..)]
  apply (norm_setIntegral_le_of_norm_le_const (C := ε/(c+1)) measure_Ioc_lt_top
    (fun x hx => by rw [← dist_eq_norm]; exact (hi _ (Ioc_subset_Icc_self hx)).le)).trans_lt
  change ε / (c+1) * c < ε
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
  linarith only [he]

lemma bound [l.NeBot] (t : ℝ) (hf : ∀ᶠ i in l, (d i).HasTail)
    {c : ℝ} (hc : ∀ᶠ i in l, (d i).tailEnergy t ≤ c) :
    D.HasTail ∧ D.tailEnergy t ≤ c := by
  rw [← tailPart_bound_iff]
  intro u
  exact le_of_tendsto (h.part t u)
    ((hf.and hc).mono fun _ hi => (hi.1.part_le t u).trans hi.2)

lemma hasTail [l.NeBot] (g : Safe l d) : D.HasTail := by
  obtain ⟨t,_,k⟩ := g.tail 1 zero_lt_one
  exact (h.bound t g.hasTail k).1

lemma lsc (hf : ∀ᶠ i in l, (d i).HasTail) (k : D.HasTail)
    (hc : c < D.tailEnergy t) :
    ∀ᶠ i in l, c < (d i).tailEnergy t := by
  obtain ⟨u,hu⟩ := ((k.tendsto_part t).eventually (lt_mem_nhds hc)).exists
  filter_upwards [hf, tendsto_order.mp (h.part t u) |>.1 _ hu] with i hi g
  exact g.trans_le (hi.part_le ..)

lemma tendsto_tail [l.NeBot] (g : Safe l d) (t : ℝ) :
    Tendsto (fun i => (d i).tailEnergy t) l (𝓝 (D.tailEnergy t)) := by
  have k := h.hasTail g
  rw [tendsto_order]
  refine ⟨fun _ => h.lsc g.hasTail k, ?_⟩
  intro c hc
  obtain ⟨r,hr,hrc⟩ := exists_between hc
  obtain ⟨u,hu,b⟩ := ((eventually_ge_atTop t).and
    (g.tail_eventually _ (sub_pos.mpr hrc))).exists
  filter_upwards [g.hasTail, b, tendsto_order.mp (h.part t u) |>.2 _ ((k.part_le ..).trans_lt hr)]
    with i hi bi pi
  rw [hi.split hu]
  linarith only [bi,pi]

lemma safe_of_upper (hf : ∀ᶠ i in l, (d i).HasTail) (k : D.HasTail)
    (g : ∀ c, D.tailEnergy t < c → ∀ᶠ i in l, (d i).tailEnergy t ≤ c) : Safe l d := by
  apply Safe.of_tail hf
  intro ε he
  obtain ⟨u,hu0,hu,b⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop t).and
    (D.tendsto_tailEnergy_zero.eventually (gt_mem_nhds he)))).exists
  change D.tailEnergy u < ε at b
  obtain ⟨r,hr,hr'⟩ := exists_between (show D.tailEnergy t < D.tailPart t u + ε by
    rw [k.split hu]; exact add_lt_add_right b _)
  refine ⟨u,hu0,?_⟩
  filter_upwards [hf, g r hr, tendsto_order.mp (h.part t u) |>.1 _ (sub_lt_iff_lt_add.mpr hr')]
    with i hi gi pi
  rw [hi.split hu] at gi
  linarith only [gi,pi]

end TailLimit
end OAI.NumberTheory.BSD.Degree
