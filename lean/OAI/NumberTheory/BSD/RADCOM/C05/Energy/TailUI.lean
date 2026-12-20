module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Tail
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawUI

/-!
# Uniform energy tails

`UI2` handles square-tightness along filters. For ultrafilters this is
equivalent to convergence with second moments. Also second moment
lower semicontinuity and square integrability at limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
namespace SLaw
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {a b : SLaw} {r s t : ℝ} {ι : Type*} {l : Filter ι} {f g : ι → SLaw}

lemma _root_.Filter.Tendsto.slFee (h : Tendsto f l (𝓝 a)) (t) :
    Tendsto (fun i => (f i).fee t) l (𝓝 (a.fee t)) :=
  (h.slCall _).add (h.slPut _)

lemma continuous_head (r) : Continuous (fun a : SLaw => a.head r) := by
  rw [continuous_iff_continuousAt]
  intro a
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => a.fee 0 + 1)
  · exact .of_forall fun b => b.fee_continuous.aestronglyMeasurable
  · filter_upwards [(tendsto_id.slFee 0).eventually
      (ge_mem_nhds (show a.fee 0 < a.fee 0 + 1 by linarith))] with b hb
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (b.fee_nonneg _)]
    exact (b.fee_antitone ht.1.le).trans hb
  · exact integrableOn_const (by simp)
  · exact .of_forall fun t => tendsto_id.slFee t

lemma _root_.Filter.Tendsto.slHead (h : Tendsto f l (𝓝 a)) (r) :
    Tendsto (fun i => (f i).head r) l (𝓝 (a.head r)) :=
  (continuous_head r).continuousAt.tendsto.comp h

lemma lower_moment2 : LowerSemicontinuous moment2 := by
  intro a c hc
  have h : c / 2 < a.moment2 / 2 := (ENNReal.div_lt_div_iff_left
    (by simp) (by simp)).mpr hc
  obtain ⟨r, hr⟩ := (a.tendsto_ofReal_head.eventually (lt_mem_nhds h)).exists
  filter_upwards [(ENNReal.tendsto_ofReal (tendsto_id.slHead (a := a) r)).eventually
    (lt_mem_nhds hr)] with b hb
  exact lt_of_not_ge (fun hle => (b.ofReal_head_le r).trans
    (ENNReal.div_le_div_right hle _) |>.not_gt hb)

lemma moment2_le_of_tendsto [l.NeBot] (h : Tendsto f l (𝓝 a))
    {c : ι → ℝ≥0∞} {C} (hc : Tendsto c l (𝓝 C)) (he : ∀ᶠ i in l, (f i).moment2 ≤ c i) :
    a.moment2 ≤ C := by
  by_contra! hlt
  obtain ⟨x, hx, hx'⟩ := exists_between hlt
  obtain ⟨i, hi, hi', hi''⟩ := (he.and ((h.eventually (lower_moment2 a x hx')).and
    (hc.eventually (gt_mem_nhds hx)))).exists
  exact hi.not_gt (lt_trans hi'' hi')

lemma square_of_tendsto [l.NeBot] (h : Tendsto f l (𝓝 a))
    {c : ι → ℝ} {C} (hc : Tendsto c l (𝓝 C))
    (he : ∀ᶠ i in l, (f i).Square ∧ (f i).ms ≤ c i) :
    a.Square ∧ a.ms ≤ C := by
  have hC : 0 ≤ C := ge_of_tendsto hc (he.mono fun i hi => (f i).ms_nonneg.trans hi.2)
  have hi : a.moment2 ≤ ENNReal.ofReal C := moment2_le_of_tendsto h
    (ENNReal.tendsto_ofReal hc) (he.mono fun i hi => by
      rw [← ofReal_ms hi.1]
      exact ENNReal.ofReal_le_ofReal hi.2)
  exact ⟨square_iff.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi), by
    simpa [hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi⟩

lemma fee_le_tailReal (ha : a.Square) (h : r ≤ s) :
    (s-r) * a.fee s ≤ a.tailReal r := calc
  _ = ∫ _ in Ioc r s, a.fee s := by simp [h]
  _ ≤ ∫ t in Ioc r s, a.fee t := setIntegral_mono_on
    (integrableOn_const (by simp)) a.fee_continuous.integrableOn_Ioc
      measurableSet_Ioc fun _ ht => a.fee_antitone ht.2
  _ ≤ _ := setIntegral_mono_set (ha.int_fee r) (.of_forall fun t => a.fee_nonneg t)
    (Eventually.of_forall Ioc_subset_Ioi_self)

lemma ui_of_ms (hm : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M)
    (hs : ∃ C, ∀ᶠ i in l, (f i).Square ∧ (f i).ms ≤ C) : UI f l := by
  refine ⟨hm, fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hs
  obtain ⟨t, ht⟩ := exists_gt (max 0 ((C/2)/ε))
  obtain ⟨ht0, hCt⟩ := max_lt_iff.mp ht
  use t
  filter_upwards [hC] with i hi
  have hc := fee_le_tailReal hi.1 ht0.le
  rw [tailReal_zero, sub_zero] at hc
  have bound : (f i).fee t ≤ ε := le_of_mul_le_mul_left (by
    linarith [hi.2, (div_lt_iff₀ hε).mp hCt]) ht0
  exact ⟨(le_add_of_nonneg_right ((f i).put_nonneg (-t))).trans bound,
    (le_add_of_nonneg_left ((f i).call_nonneg t)).trans bound⟩

namespace UI2

lemma mass (h : UI2 f l) : ∃ C, ∀ᶠ i in l, (f i).mass ≤ C := h.1

lemma square (h : UI2 f l) : ∀ᶠ i in l, (f i).Square := by
  obtain ⟨r, -, hr⟩ := h.2 1 one_pos
  exact hr.mono fun i hi => tail_ne_top_iff.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)

lemma tails (h : UI2 f l) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ≥ 0, ∀ᶠ i in l, (f i).tailReal r ≤ ε := by
  obtain ⟨r, hr0, hr⟩ := h.2 ε hε
  exact ⟨r, hr0, hr.mono fun i hi => by
    simpa [hε.le, toReal_tail] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hi⟩

lemma tails_eventually (h : UI2 f l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ᶠ i in l, (f i).tailReal r ≤ ε := by
  obtain ⟨s, -, hs⟩ := h.tails hε
  filter_upwards [eventually_ge_atTop s] with r hr
  filter_upwards [h.square, hs] with i hi hi'
  exact (hi.tailReal_antitone hr).trans hi'

lemma mk (hm : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M)
    (hs : ∀ᶠ i in l, (f i).Square)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ r ≥ 0, ∀ᶠ i in l, (f i).tailReal r ≤ ε) :
    UI2 f l := by
  refine ⟨hm, fun ε hε => ?_⟩
  obtain ⟨r, hr0, hr⟩ := ht ε hε
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hs, hr] with i hi hi'
  rw [← hi.ofReal_tailReal r]
  exact ENNReal.ofReal_le_ofReal hi'

lemma ui (h : UI2 f l) : UI f l := by
  refine ⟨h.mass, fun ε hε => ?_⟩
  obtain ⟨r, -, hr⟩ := h.tails hε
  use r + 1
  filter_upwards [h.square, hr] with i hi hi'
  have hf := (fee_le_tailReal hi (show r ≤ r+1 by linarith)).trans hi'
  rw [add_sub_cancel_left, one_mul] at hf
  exact ⟨(le_add_of_nonneg_right ((f i).put_nonneg _)).trans hf,
    (le_add_of_nonneg_left ((f i).call_nonneg _)).trans hf⟩

lemma ms (h : UI2 f l) : ∃ C, ∀ᶠ i in l, (f i).ms ≤ C := by
  obtain ⟨M, hM⟩ := h.ui.dev 0
  obtain ⟨r, hr0, hr⟩ := h.tails one_pos
  use 2*(r*M+1)
  filter_upwards [h.square, hr, hM] with i hi hi' hi''
  have := ((f i).head_le_dev hr0).trans (mul_le_mul_of_nonneg_left hi'' hr0)
  linarith [hi.head_add_tailReal hr0]

lemma square_limit [l.NeBot] (h : UI2 f l) (ht : Tendsto f l (𝓝 a)) : a.Square := by
  obtain ⟨C, hC⟩ := h.ms
  exact (square_of_tendsto ht tendsto_const_nhds (h.square.and hC)).1

lemma tendsto_ms (h : UI2 f l) (ht : Tendsto f l (𝓝 a)) :
    Tendsto (fun i => (f i).ms) l (𝓝 a.ms) := by
  rcases eq_or_ne l ⊥ with rfl | hn
  · exact tendsto_bot
  have : l.NeBot := ⟨hn⟩
  have ha := h.square_limit ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨r, hr0, hr, hr'⟩ := ((eventually_ge_atTop 0).and
    ((h.tails_eventually hε').and (ha.tendsto_tailReal.eventually (gt_mem_nhds hε')))).exists
  filter_upwards [h.square, hr, Metric.tendsto_nhds.mp (ht.slHead r) _ hε'] with i hi hi' hi''
  rw [Real.dist_eq, abs_lt] at hi'' ⊢
  constructor <;> linarith [hi.head_add_tailReal hr0, ha.head_add_tailReal hr0,
    a.tailReal_nonneg r, (f i).tailReal_nonneg r]

lemma of_tendsto_le (ht : Tendsto f l (𝓝 a)) (ha : a.Square)
    (hs : ∀ᶠ i in l, (f i).Square)
    (hm : ∀ c, a.ms < c → ∀ᶠ i in l, (f i).ms ≤ c) :
    UI2 f l := by
  refine mk (UI.of_tendsto ht).mass hs (fun ε hε => ?_)
  obtain ⟨r, hr0, hr⟩ := ((eventually_ge_atTop 0).and (ha.tendsto_tailReal.eventually
    (gt_mem_nhds (by positivity : 0 < ε/4)))).exists
  refine ⟨r, hr0, ?_⟩
  filter_upwards [hs, hm (a.ms+ε) (by linarith), (ht.slHead r).eventually
    (lt_mem_nhds (by linarith : a.head r - ε/4 < a.head r))] with i hi hi' hi''
  linarith [hi.head_add_tailReal hr0, ha.head_add_tailReal hr0]

lemma of_tendsto (ht : Tendsto f l (𝓝 a))
    (hs : ∀ᶠ i in l, (f i).Square)
    (hm : Tendsto (fun i => (f i).ms) l (𝓝 a.ms)) :
    UI2 f l := by
  rcases eq_or_ne l ⊥ with rfl | hn
  · simp [UI2]
    exact fun _ _ => ⟨0, le_rfl⟩
  have : l.NeBot := ⟨hn⟩
  exact of_tendsto_le ht (square_of_tendsto ht hm (hs.mono fun _ hi => ⟨hi, le_rfl⟩)).1
    hs (fun _ hc => hm.eventually (ge_mem_nhds hc))

lemma iff_tendsto (ht : Tendsto f l (𝓝 a)) (hs : ∀ᶠ i in l, (f i).Square) :
    UI2 f l ↔ Tendsto (fun i => (f i).ms) l (𝓝 a.ms) :=
  ⟨fun h => h.tendsto_ms ht, of_tendsto ht hs⟩

lemma const (ha : a.Square) : UI2 (fun _ => a) l :=
  of_tendsto tendsto_const_nhds (.of_forall fun _ => ha) tendsto_const_nhds

lemma comp (h : UI2 f l) {κ : Type*} {l' : Filter κ} {g : κ → ι}
    (hg : Tendsto g l' l) : UI2 (fun i => f (g i)) l' :=
  ⟨h.1.imp (fun _ => hg.eventually), fun ε hε =>
    (h.2 ε hε).imp fun _ hr => ⟨hr.1, hg.eventually hr.2⟩⟩

lemma mono (h : UI2 f l) {l' : Filter ι} (hle : l' ≤ l) : UI2 f l' :=
  h.comp (tendsto_id'.mpr hle)

lemma of_dom (h : UI2 g l) (he : ∀ᶠ i in l, (f i).CallLE (g i) ∧ (f i).PutLE (g i)) :
    UI2 f l := by
  refine ⟨(h.ui.of_dom he).mass, fun ε hε => ?_⟩
  obtain ⟨r, hr0, hr⟩ := h.2 ε hε
  refine ⟨r, hr0, ?_⟩
  filter_upwards [he, hr] with i hi hi'
  exact (tail_mono_fee (fun t _ => add_le_add (hi.1 t) (hi.2 (-t)))).trans hi'

lemma congr (h : UI2 f l) (he : f =ᶠ[l] g) : UI2 g l :=
  h.of_dom (he.mono fun i hi => by rw [hi]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩)

variable {u : Ultrafilter ι}

lemma ultralimit (h : UI2 f u) :
    ∃ a, Tendsto f u (𝓝 a) ∧ a.Square ∧ Tendsto (fun i => (f i).ms) u (𝓝 a.ms) := by
  obtain ⟨a, ht⟩ := h.ui.ultralimit
  exact ⟨a, ht, h.square_limit ht, h.tendsto_ms ht⟩

lemma of_ultra (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → UI2 f u) : UI2 f l := by
  refine ⟨(UI.of_ultra (fun u hu => (h u hu).ui)).mass, fun ε hε => ?_⟩
  -- as in UI
  by_contra! hn
  let F (t : ℝ) := l ⊓ 𝓟 {i | ENNReal.ofReal ε < (f i).tail (max 0 t)}
  have hd : Antitone F := fun _ _ hst => inf_le_inf le_rfl (principal_mono.mpr fun i hi =>
    lt_of_lt_of_le hi ((f i).tail_antitone (max_le_max le_rfl hst)))
  have : (⨅ t, F t).NeBot :=
    iInf_neBot_of_directed' hd.directed_ge (fun t =>
      frequently_iff_neBot.mp (hn _ (le_max_left _ _)))
  obtain ⟨u, hu⟩ := Ultrafilter.exists_le (⨅ t, F t)
  obtain ⟨t, ht0, ht⟩ := (h u (hu.trans ((iInf_le F 0).trans inf_le_left))).2 ε hε
  have bad := le_principal_iff.mp (hu.trans ((iInf_le F t).trans inf_le_right))
  rw [max_eq_right ht0] at bad
  obtain ⟨i, hi, hi'⟩ := (ht.and bad).exists
  exact hi.not_gt hi'

lemma add (hf : UI2 f l) (hg : UI2 g l) : UI2 (fun i => f i + g i) l := by
  apply of_ultra
  intro u hu
  obtain ⟨a, hta, ha, hma⟩ := (hf.mono hu).ultralimit
  obtain ⟨b, htb, hb, hmb⟩ := (hg.mono hu).ultralimit
  have hs := (hf.mono hu).square.and (hg.mono hu).square
  refine of_tendsto (hta.add htb) (hs.mono fun i hi => hi.1.add hi.2) ?_
  rw [ms_add ha hb]
  apply (hma.add hmb).congr'
  exact hs.mono fun i hi => (ms_add hi.1 hi.2).symm

lemma mul (hf : UI2 f l) (hg : UI2 g l) : UI2 (fun i => f i * g i) l := by
  apply of_ultra
  intro u hu
  obtain ⟨a, hta, ha, hma⟩ := (hf.mono hu).ultralimit
  obtain ⟨b, htb, hb, hmb⟩ := (hg.mono hu).ultralimit
  have hs := (hf.mono hu).square.and (hg.mono hu).square
  refine of_tendsto (hta.mul htb) (hs.mono fun i hi => hi.1.mul hi.2) ?_
  rw [ms_mul ha hb]
  apply (((hma.mul htb.slMass).add (hta.slMass.mul hmb)).add
    ((hta.slMoment.const_mul 2).mul htb.slMoment)).congr'
  exact hs.mono fun i hi => (ms_mul hi.1 hi.2).symm

lemma sum {κ : Type*} {F : κ → ι → SLaw} {s : Finset κ} (h : ∀ j ∈ s, UI2 (F j) l) :
    UI2 (fun i => ∑ j ∈ s, F j i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (l := l) square_zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (by simp)).add (ih (fun j hj => h j (by simp [hj])))

variable {x : ι → ℝ} {C : ℝ}

lemma scale (hf : UI2 f l) (h : ∀ᶠ i in l, x i ≤ C) :
    UI2 (fun i => (f i).scale (x i)) l := by
  have hu := (const (square_one.scale C)).mul hf
  simp only [SLaw.scale, smul_mul_assoc, one_mul] at hu
  apply hu.of_dom
  filter_upwards [h] with i hi
  have hc : ((x i).toNNReal : ℝ) ≤ C.toNNReal :=
    max_le_max hi le_rfl
  constructor <;> intro t <;> rw [SLaw.scale]
  · rw [call_smul, call_smul]
    exact mul_le_mul_of_nonneg_right hc ((f i).call_nonneg t)
  · rw [put_smul, put_smul]
    exact mul_le_mul_of_nonneg_right hc ((f i).put_nonneg t)

private lemma extract (h : ∀ᶠ i in (u : Filter ι), |x i| ≤ C) :
    ∃ b ∈ Icc (-C) C, Tendsto x u (𝓝 b) :=
  isCompact_Icc.ultrafilter_le_nhds (u.map x)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), x i ∈ Icc (-C) C from
      h.mono fun _ hi => abs_le.mp hi))

lemma dilate (hf : UI2 f l) (h : ∀ᶠ i in l, |x i| ≤ C) :
    UI2 (fun i => (f i).dilate (x i)) l := by
  apply of_ultra
  intro u hu
  obtain ⟨b, -, ht⟩ := extract (h.filter_mono hu)
  obtain ⟨a, hta, _, hma⟩ := (hf.mono hu).ultralimit
  refine of_tendsto (hta.slDilate ht)
    ((hf.mono hu).square.mono fun _ hi => hi.dilate _) ?_
  simp_rw [ms_dilate]
  exact (ht.pow 2).mul hma

lemma dirac (h : ∀ᶠ i in l, |x i| ≤ C) : UI2 (fun i => SLaw.dirac (x i)) l := by
  apply of_ultra
  intro u hu
  obtain ⟨b, -, ht⟩ := extract (h.filter_mono hu)
  refine of_tendsto (a := SLaw.dirac b) (continuous_dirac.continuousAt.tendsto.comp ht)
    (.of_forall fun _ => square_dirac _) ?_
  simp_rw [ms_dirac]
  exact ht.pow 2

lemma shift (hf : UI2 f l) (h : ∀ᶠ i in l, |x i| ≤ C) :
    UI2 (fun i => (f i).shift (x i)) l := hf.mul (dirac h)

end UI2
end SLaw

end OAI.NumberTheory.BSD.RADCOM
