module

public import OAI.NumberTheory.BSD.Prob.Energy.Area
import OAI.NumberTheory.BSD.Prob.Degree.Deriv
import OAI.NumberTheory.BSD.Prob.Degree.Tilt
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Semicontinuity and attainment

For closed finite degrees, the optimizer is regular and each cut is optimal.
More generally the spread has closed hypograph by Fatou applied to strike
deficits. For a relatively usc degree, have the limit property whenever
the target flag has a.e. regular cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open MeasureTheory Set Filter HeckeWeil.AR ShaFiniteness
open scoped unitInterval Topology

variable {L : Type*} [RankLat L] (D : Degree L)
variable {P Q : F L} {b : ℝ} {x : L}

variable {D}
open scoped ENNReal

section meas

variable [MeasurableSpace L] [OpensMeasurableSpace L]

lemma Closed.measurableSet_reg (h : D.Closed) : MeasurableSet {x | D.reg x} := by
  have e : {x | D.reg x} = ⋃ n : ℤ, {x | D.reg x ∧ ↑n ≤ D.d x} := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun hx => ⟨_,hx,Int.floor_le _⟩, fun ⟨_,hx,_⟩ => hx⟩
  rw [e]
  exact .iUnion fun _ => (h.level _).measurableSet

lemma Closed.measurable_d (h : D.Closed) : Measurable D.d := by
  refine measurable_of_Ici fun b => ?_
  have e : D.d ⁻¹' Ici b = {x | D.reg x ∧ b ≤ D.d x} ∪ ({x | D.reg x}ᶜ ∩ {_x | b ≤ 0}) := by
    ext x
    by_cases hx : D.reg x
    · simp [hx]
    · simp [hx,D.d_eq_zero hx]
  rw [e]
  exact (h.level _).measurableSet.union (h.measurableSet_reg.compl.inter
    (by by_cases hb : b ≤ 0 <;> simp [hb]))

lemma RegularUSC.aemeasurable_d_comp (h : D.RegularUSC)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → L}
    (hf : AEMeasurable f μ) (hr : ∀ᵐ t ∂μ, D.reg (f t)) :
    AEMeasurable (fun t => D.d (f t)) μ := by
  classical
  let g t := if D.reg (f t) then f t else ⊥

  have he : g =ᵐ[μ] f := hr.mono fun _ hr => ite_eq_left hr
  have hg : ∀ t, g t ∈ {x | D.reg x} := by
    intro t
    unfold g
    split
    · assumption
    · exact D.reg_bot
  have m := (upperSemicontinuousOn_iff_restrict.mpr h.usc).measurable
  have u : AEMeasurable (fun t => D.d (g t)) μ :=
    m.comp_aemeasurable ((hf.congr he.symm).subtype_mk (hfs := hg))
  exact u.congr (he.mono fun _ => congrArg D.d)

end meas

lemma Closed.measurable_layer (h : D.Closed) (P : F L) :
    Measurable (layer D.d P) := by
  borelize L
  exact (h.measurable_d.comp (measurable_cut P).measurable).sub
    (.ite measurableSet_Iic measurable_const measurable_const)

lemma RegularUSC.aemeasurable_layer (h : D.RegularUSC) (hr : ∀ᵐ t ∂volume, D.reg (cut P t)) :
    AEMeasurable (layer D.d P) volume := by
  borelize L
  exact (h.aemeasurable_d_comp (measurable_cut P).measurable.aemeasurable hr).sub
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aemeasurable

lemma RegularUSC.aemeasurable_deficit (h : D.RegularUSC)
    (hr : ∀ᵐ t ∂volume, D.reg (cut P t)) :
    AEMeasurable (D.deficit P) volume := by
  rw [funext (D.deficit_eq P)]
  exact D.measurable_density.aemeasurable.sub
    ((h.aemeasurable_layer hr).sub (size_sq_layer P).1.aemeasurable)

lemma Finite.regular_of_le (h : D.Finite)
    (hr : ∀ᵐ t ∂volume, D.reg (cut P t))
    (hm : AEMeasurable (layer D.d P) volume)
    {g : ℝ → ℝ} (hg : Integrable g) (hl : g ≤ᵐ[volume] layer D.d P) :
    D.Regular P :=
  ⟨hr, integrable_of_le_of_le hm.aestronglyMeasurable hl
    (hr.mono fun _ => h.supports.layer_le) hg (integrable_layer_pair ..)⟩

lemma RegularUSC.regular_of_le (hc : D.RegularUSC) (h : D.Finite)
    (hr : ∀ᵐ t ∂volume, D.reg (cut P t))
    {g : ℝ → ℝ} (hg : Integrable g) (hl : g ≤ᵐ[volume] layer D.d P) :
    D.Regular P :=
  h.regular_of_le hr (hc.aemeasurable_layer hr) hg hl

/-! ## Fatou -/

private lemma deficit_formula (P : F L) (t : ℝ) :
    D.deficit P t = D.call t - (D.d (cut P t) - t * len (cut P t)) := by
  simp [deficit, lossBetween]

private lemma usc_limit {f : ℕ → L} (h : UpperSemicontinuousAt D.extd x)
    (hf : Tendsto f atTop (𝓝 x))
    (hr : ∀ n, D.reg (f n))
    (hb : Tendsto (fun n => D.d (f n)) atTop (𝓝 b)) :
    D.reg x ∧ b ≤ D.d x := by
  rw [← coe_le_extd]
  by_contra! hx

  obtain ⟨a,h₁,h₂⟩ := exists_between hx
  obtain ⟨a,rfl⟩ : ∃ c : ℝ, (c : WithBot ℝ) = a :=
    ⟨_,WithBot.coe_unbot _ (bot_le.trans_lt h₁).ne'⟩
  obtain ⟨n,hn,hn'⟩ := ((hf.eventually (h _ h₁)).and
    (hb.eventually_const_lt (WithBot.coe_lt_coe.mp h₂))).exists
  rw [D.extd_eq (hr n), WithBot.coe_lt_coe] at hn
  exact lt_asymm hn hn'

private lemma deficit_limit {f : ℕ → F L} {t : ℝ} {e : ℝ≥0∞}
    (hc : UpperSemicontinuousAt D.extd (cut P t))
    (hf : Tendsto (fun n => cut (f n) t) atTop (𝓝 (cut P t)))
    (hr : ∀ n, D.reg (cut (f n) t))
    (he : Tendsto (fun n => ENNReal.ofReal (D.deficit (f n) t)) atTop (𝓝 e)) (hfin : e < ∞) :
    D.reg (cut P t) ∧ ENNReal.ofReal (D.deficit P t) ≤ e := by
  have hd : Tendsto (fun n => D.deficit (f n) t) atTop (𝓝 e.toReal) :=
    ((ENNReal.tendsto_toReal hfin.ne).comp he).congr
      (fun n => ENNReal.toReal_ofReal (D.deficit_nonneg (hr n)))
  have hl := (continuous_len.continuousAt.tendsto.comp hf).const_mul t
  have hu : Tendsto (fun n => D.d (cut (f n) t)) atTop
      (𝓝 (D.call t - e.toReal + t * len (cut P t))) := by

    simpa [deficit_formula, Function.comp_def] using (hd.const_sub (D.call t)).add hl
  obtain ⟨h₁,h₂⟩ := usc_limit hc hf hr hu
  refine ⟨h₁,?_⟩
  rw [deficit_formula]
  exact (ENNReal.ofReal_le_ofReal (show _ ≤ e.toReal by linarith)).trans ENNReal.ofReal_toReal_le

private lemma aeMeas_liminf (g : ℕ → ℝ → ℝ≥0∞) (hg : ∀ n, AEMeasurable (g n) volume) :
    AEMeasurable (fun t => liminf (fun n => g n t) atTop) volume := by
  apply (Measurable.liminf (fun n => (hg n).measurable_mk)).aemeasurable.congr
  filter_upwards [ae_all_iff.mpr (fun n => (hg n).ae_eq_mk)] with t ht
  simp [ht]

section seq

variable {f : ℕ → F L} {u : ℕ → ℝ}

private lemma objective_limit (h : D.Finite) (hc : D.RegularUSC)
    (hp : ∀ᵐ t ∂volume, UpperSemicontinuousAt D.extd (cut P t))
    (hf : Tendsto f atTop (𝓝 P)) (hu : Tendsto u atTop (𝓝 b))
    (hr : ∀ n, D.Regular (f n))
    (hl : ∀ n, u n ≤ D.obj (f n)) :
    D.Regular P ∧ b ≤ D.obj P := by
  have hbe : b ≤ D.energy :=
    le_of_tendsto' hu (fun n => (hl n).trans (h.obj_le (hr n)))
  let g (n : ℕ) (t : ℝ) := ENNReal.ofReal (D.deficit (f n) t)
  have hm : ∀ n, AEMeasurable (g n) volume :=
    fun n => (h.deficit_int (hr n)).aemeasurable.ennreal_ofReal
  have hnn (Q : F L) (hq : ∀ᵐ t ∂volume, D.reg (cut Q t)) :
      0 ≤ᵐ[volume] D.deficit Q := hq.mono fun _ => D.deficit_nonneg

  let l (t : ℝ) := liminf (fun n => g n t) atTop
  have hw : ∫⁻ t, l t ≤ ENNReal.ofReal (D.energy - b) := by
    refine (lintegral_liminf_le' hm).trans ?_
    rw [← (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu.const_sub D.energy)).liminf_eq]
    refine liminf_le_liminf ?_
    refine .of_forall fun n => ?_
    unfold g
    rw [← ofReal_integral_eq_lintegral_ofReal (h.deficit_int (hr n)) (hnn _ (hr n).reg),
      h.deficit_integral (hr n)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub le_rfl (hl n))
  have hcont : ∀ᵐ t ∂volume, ContinuousAt (cut P) t :=
    (countable_cut P).measure_zero _
  have hv : ∀ᵐ t ∂volume, D.reg (cut P t) ∧ ENNReal.ofReal (D.deficit P t) ≤ l t := by
    filter_upwards [hp, hcont, ae_all_iff.mpr (fun n => (hr n).reg),
      ae_lt_top' (aeMeas_liminf g hm) (hw.trans_lt ENNReal.ofReal_lt_top).ne] with t ht hcut hfr hft
    obtain ⟨z,hz,hzt⟩ := exists_seq_tendsto_liminf (u := fun n => g n t) (f := atTop)
    exact deficit_limit (f := f ∘ z) ht
      ((continuousAt_cut hcut).tendsto.comp ((hf.comp hzt).prodMk_nhds tendsto_const_nhds))
      (fun n => hfr (z n)) hz hft
  have hv' : (∫⁻ t, ENNReal.ofReal (D.deficit P t)) ≤ ENNReal.ofReal (D.energy - b) :=
    (lintegral_mono_ae (hv.mono fun _ => And.right)).trans hw

  have hrp := hv.mono fun _ => And.left
  have hr' : D.Regular P :=
    h.regular_iff.mpr ⟨hrp,(hc.aemeasurable_deficit hrp).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hnn _ hrp)).mpr (hv'.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal (h.deficit_int hr') (hnn _ hrp),
    h.deficit_integral hr', ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hbe),
    sub_le_sub_iff_left] at hv'
  exact ⟨hr', hv'⟩

end seq

/-! ## Hypograph and limit API -/

variable (D)

def flagHypo : Set (F L × ℝ) := {z | D.Regular z.1 ∧ z.2 ≤ D.spread z.1}

open Classical in
def extSpread (P : F L) : WithBot ℝ :=
  if D.Regular P then (D.spread P : WithBot ℝ) else ⊥

lemma coe_le_extSpread : (b : WithBot ℝ) ≤ D.extSpread P ↔
    D.Regular P ∧ b ≤ D.spread P := by
  by_cases hr : D.Regular P <;> simp [extSpread,hr]

variable {D}

lemma Regular.extSpread_eq (h : D.Regular P) :
    D.extSpread P = D.spread P := ite_eq_left h

lemma Finite.of_mem_closure_flagHypo (h : D.Finite) (hc : D.RegularUSC)
    (hp : ∀ᵐ t ∂volume, UpperSemicontinuousAt D.extd (cut P t))
    (hz : (P,b) ∈ closure D.flagHypo) :
    D.Regular P ∧ b ≤ D.spread P := by
  obtain ⟨z,hr,hz⟩ := mem_closure_iff_seq_limit.mp hz
  rw [nhds_prod_eq] at hz
  have hu := hz.snd.sub
    (((continuous_size.continuousAt.tendsto.comp hz.fst).pow 2).div_const 2)
  simpa only [obj, sub_le_sub_iff_right] using
    objective_limit h hc hp hz.fst hu (fun n => (hr n).1)
      (fun n => sub_le_sub (hr n).2 le_rfl)

lemma Closed.isClosed_flagHypo (hc : D.Closed) (h : D.Finite) :
    IsClosed D.flagHypo :=
  isClosed_of_closure_subset fun _ => h.of_mem_closure_flagHypo hc.regularUSC
    (.of_forall fun _ => hc.usc _)

lemma Finite.extSpread_usc (h : D.Finite) (hc : D.RegularUSC)
    (hp : ∀ᵐ t ∂volume, UpperSemicontinuousAt D.extd (cut P t)) :
    UpperSemicontinuousAt D.extSpread P := by
  intro t ht
  induction t using WithBot.recBotCoe with
  | bot => exact (not_lt_bot ht).elim
  | coe b =>
    have hn : (P,b) ∈ (closure D.flagHypo)ᶜ :=
      fun hz => ht.not_ge (D.coe_le_extSpread.mpr (h.of_mem_closure_flagHypo hc hp hz))
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds)
      (isClosed_closure.isOpen_compl.mem_nhds hn)] with Q hQ
    exact lt_of_not_ge fun hh => hQ (subset_closure (D.coe_le_extSpread.mp hh))

lemma RegularUSC.extSpread_usc (hc : D.RegularUSC) (h : D.Finite)
    (hp : ∀ᵐ t ∂volume, D.reg (cut P t)) :
    UpperSemicontinuousAt D.extSpread P :=
  h.extSpread_usc hc (hp.mono fun _ => hc.extd)

lemma Closed.extSpread_usc (hc : D.Closed) (h : D.Finite) :
    UpperSemicontinuous D.extSpread :=
  fun _ => h.extSpread_usc hc.regularUSC (.of_forall fun _ => hc.usc _)

lemma RegularUSC.spread_usc (hc : D.RegularUSC) (h : D.Finite) :
    UpperSemicontinuousOn D.spread {P | D.Regular P} := by
  intro P hp b hb

  change D.Regular P at hp
  have hb' : D.extSpread P < b := by rwa [hp.extSpread_eq, WithBot.coe_lt_coe]
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hc.extSpread_usc h hp.reg _ hb'] with Q hQ (hr : D.Regular Q)
  rwa [hr.extSpread_eq, WithBot.coe_lt_coe] at hQ

section lim

variable {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → F L} {u : ι → ℝ}

lemma RegularUSC.spread_limit (hc : D.RegularUSC) (h : D.Finite)
    (hp : ∀ᵐ t ∂volume, D.reg (cut P t))
    (hf : Tendsto f l (𝓝 P)) (hu : Tendsto u l (𝓝 b))
    (hr : ∀ᶠ i in l, D.Regular (f i) ∧ u i ≤ D.spread (f i)) :
    D.Regular P ∧ b ≤ D.spread P :=
  h.of_mem_closure_flagHypo hc (hp.mono fun _ => hc.extd)
    (mem_closure_of_tendsto (hf.prodMk_nhds hu) hr)

lemma Closed.spread_limit (hc : D.Closed) (h : D.Finite)
    (hf : Tendsto f l (𝓝 P)) (hu : Tendsto u l (𝓝 b))
    (hr : ∀ᶠ i in l, D.Regular (f i) ∧ u i ≤ D.spread (f i)) :
    D.Regular P ∧ b ≤ D.spread P :=
  (hc.isClosed_flagHypo h).mem_of_tendsto (hf.prodMk_nhds hu) hr

end lim

/-! ## Optimal cuts

Even without closedness: compare with the pairing degree supported by
the probe itself. This larger degree has *the same calls*, with largest
optimizer exactly the probe cut. So in D

* all optimizers lie below the probe cut;
* near optimizers are close to the probe cut at differentiable strikes;
* probe cuts are limits of regular cuts with converging objectives;
* if usc there, the probe cut is optimal.
-/

variable {s t : ℝ}

private def shadow (D : Degree L) := (0 : Degree L).tilt D.probe

private lemma shadow_d (D : Degree L) (x : L) :
    (shadow D).d x = pair D.probe (indic x) := by
  rw [shadow, d_tilt _ (reg_zero _), d_zero, zero_add, HeckeWeil.AR.pair_comm]

private lemma Finite.shadow_call (h : D.Finite) : (shadow D).call = D.call := by
  ext t
  apply le_antisymm
  · apply call_le
    intro x _
    rw [shadow_d, ← h.call_probe]
    exact pair_ind_le_call ..
  · rw [← h.pair_sub, ← shadow_d]
    exact le_call _ (trivial) _

private lemma Finite.shadow_cut (h : D.Finite) (t : ℝ) :
    (shadow D).Opt t (cut D.probe t) :=
  ((shadow D).opt_iff).mpr ⟨trivial, by rw [shadow_d,h.shadow_call,h.pair_sub]⟩

private lemma Finite.shadow_opt (h : D.Finite) (hx : D.Opt s x) :
    (shadow D).Opt s x :=
  ((shadow D).opt_iff).mpr ⟨trivial, by
    rw [shadow_d,h.shadow_call,← h.tight_of_opt hx,hx.eq]⟩

lemma Finite.le_cut_of_opt (h : D.Finite) (hx : D.Opt s x) :
    x ≤ cut D.probe s := by
  have hf : Tendsto (cut D.probe) (𝓝[<] s) (𝓝 (cut D.probe s)) :=
    ((cut_left _ _).mono Iio_subset_Iic_self).tendsto
  apply ge_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.shadow_opt hx).le (h.shadow_cut t) ht

lemma Finite.cut_le_of_opt (h : D.Finite) (hx : D.Opt s x) (hst : s < t) :
    cut D.probe t ≤ x := (h.shadow_cut t).le (h.shadow_opt hx) hst

lemma Finite.eq_cut_of_opt (h : D.Finite) (hx : D.Opt s x)
    (hs : DifferentiableAt ℝ D.call s) :
    x = cut D.probe s :=
  (h.shadow_opt hx).unique (h.shadow_cut s)
    (show DifferentiableAt ℝ (shadow D).call s from h.shadow_call.symm ▸ hs)

lemma Finite.stable_cut (h : D.Finite) (hs : DifferentiableAt ℝ D.call s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x, D.reg x → D.call s - r ≤ D.d x - s * len x → dist x (cut D.probe s) < ε := by
  obtain ⟨r,hr,hh⟩ := (shadow D).stable_call (h.shadow_call.symm ▸ hs) hε
  refine ⟨r,hr,fun x hx hv => hh trivial ?_ trivial ?_⟩
  · rw [shadow_d,h.shadow_call]
    exact hv.trans (sub_le_sub (h.supports.d_le hx) le_rfl)
  · rw [(h.shadow_cut s).eq]
    exact sub_le_self _ hr.le

private lemma Finite.cut_closure_aux (h : D.Finite) (hs : DifferentiableAt ℝ D.call s) :
    (cut D.probe s, D.call s + s * len (cut D.probe s)) ∈
      closure {z : L × ℝ | D.reg z.1 ∧ z.2 = D.d z.1} := by
  obtain ⟨u,_,hu,hut⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x hx hv using show ∀ n, ∃ x, D.reg x ∧
      D.call s - u n ≤ D.d x - s * len x from fun n => by
    by_contra! hh
    exact (sub_lt_self _ (hu n)).not_ge (D.call_le fun _ hx => (hh _ hx).le)
  have hxt : Tendsto x atTop (𝓝 (cut D.probe s)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨r,hr,hh⟩ := h.stable_cut hs hε
    filter_upwards [hut.eventually_lt_const hr] with n hn
    exact hh _ (hx n) ((sub_le_sub le_rfl hn.le).trans (hv n))
  have hcall : Tendsto (fun n => D.d (x n) - s * len (x n)) atTop (𝓝 (D.call s)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hut.const_sub (D.call s)) tendsto_const_nhds hv (fun n => D.le_call (hx n) _)
  have hd := hcall.add ((continuous_len.continuousAt.tendsto.comp hxt).const_mul s)
  simp only [Function.comp_apply, sub_add_cancel] at hd
  exact mem_closure_of_tendsto (hxt.prodMk_nhds hd) (.of_forall fun n => ⟨hx n,rfl⟩)

lemma Finite.cut_closure (h : D.Finite) (s : ℝ) :
    (cut D.probe s, D.call s + s * len (cut D.probe s)) ∈
      closure {z : L × ℝ | D.reg z.1 ∧ z.2 = D.d z.1} := by
  have hf : Tendsto (cut D.probe) (𝓝[<] s) (𝓝 (cut D.probe s)) :=
    ((cut_left _ _).mono Iio_subset_Iic_self).tendsto
  refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (hf.prodMk_nhds
    (D.continuous_call.continuousWithinAt.tendsto.add
      (continuous_id.continuousWithinAt.tendsto.mul (continuous_len.continuousAt.tendsto.comp hf))))
  have hd : ∃ᶠ t in 𝓝[<] s, DifferentiableAt ℝ D.call t := by
    intro he
    obtain ⟨a,ha,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
    have hp : 0 < volume (Ioo a s) := isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr ha)
    exact hp.ne' (measure_mono_null hsub
      (D.countable_not_differentiableAt_call.measure_zero volume))
  exact hd.mono fun _ => h.cut_closure_aux

lemma Finite.opt_cut_of_usc (h : D.Finite)
    (hc : UpperSemicontinuousAt D.extd (cut D.probe s)) :
    D.Opt s (cut D.probe s) := by
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp (h.cut_closure s)
  rw [nhds_prod_eq] at ht
  obtain ⟨hr,hv⟩ := usc_limit hc ht.fst (fun n => (hz n).1)
    (ht.snd.congr (fun n => (hz n).2))
  exact D.opt_iff.mpr ⟨hr, le_antisymm (D.le_call hr s) (le_sub_iff_add_le.mpr hv)⟩

lemma Finite.cut_eq_weak (h : D.Finite) (hp : D.Opt s (cut D.probe s)) :
    cut D.probe s = D.weak s :=
  le_antisymm hp.le_weak (sSup_le (fun _ hx => h.le_cut_of_opt hx))

lemma RegularUSC.opt_cut (hc : D.RegularUSC) (h : D.Finite) (hp : D.reg (cut D.probe s)) :
    D.Opt s (cut D.probe s) :=
  h.opt_cut_of_usc (hc.extd hp)

lemma Closed.opt_cut (hc : D.Closed) (h : D.Finite) (s : ℝ) :
    D.Opt s (cut D.probe s) :=
  h.opt_cut_of_usc (hc.usc _)

lemma Closed.cut_probe (hc : D.Closed) (h : D.Finite) (s : ℝ) :
    cut D.probe s = D.weak s :=
  h.cut_eq_weak (hc.opt_cut h s)

lemma Closed.tight_cut (hc : D.Closed) (h : D.Finite) (s : ℝ) :
    D.d (cut D.probe s) = pair D.probe (indic (cut D.probe s)) :=
  h.tight_of_opt (hc.opt_cut h s)

lemma RegularUSC.maximizer_probe (hc : D.RegularUSC) (h : D.Finite)
    (hr : ∀ᵐ s ∂volume, D.reg (cut D.probe s)) :
    D.Maximizer D.probe :=
  h.maximizer_iff.mpr (hr.mono fun _ => hc.opt_cut h)

lemma Closed.maximizer_probe (hc : D.Closed) (h : D.Finite) : D.Maximizer D.probe :=
  h.maximizer_iff.mpr (.of_forall (hc.opt_cut h))

lemma Closed.regular_probe (hc : D.Closed) (h : D.Finite) : D.Regular D.probe :=
  (hc.maximizer_probe h).regular

end OAI.NumberTheory.BSD.Degree
