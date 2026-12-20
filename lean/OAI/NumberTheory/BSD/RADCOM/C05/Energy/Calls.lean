module

public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Shadow
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.FlagLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform
import OAI.NumberTheory.HeckeWeil.AR.Layers
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-!
# Energy, calls and puts

Absolute tail integrals give energy including in infinite case. In the
finite-energy case (closed or not), the shadow optimizer realizes the
slope law and that law has finite second moment equal to twice the energy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

variable {L : Type*} [RankLat L] {d e : Deg L ℝ} {U : L} {x : F L} {t : ℝ}

lemma tailLen_cost (x : F L) :
    Integrable (fun t => t * tailLen (cut x) t) ∧
    ∫ t, t * tailLen (cut x) t = size x ^ 2 / 2 := by
  have h (t) : t * tailLen (cut x) t = 2 * t * Layers.tail (displ 0 x) t / 2 := by
    rw [tailLen, Layers.tail, tail_displ, displ_mass, total_obj]
    ring
  obtain ⟨hi, hi'⟩ := Layers.tail_square (displ_sq 0 x)
  simp_rw [h]
  exact ⟨hi.div_const _, by rw [integral_div, hi', displ_area, area_bt, dist_origin_left]⟩

private lemma integral_both {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ t in Ioi 0, f t + f (-t) = ∫ t, f t := by
  rw [integral_add hf.restrict hf.comp_neg.restrict, ← integral_add_compl
    (s := Ioi 0) measurableSet_Ioi hf]
  congr 1
  rw [compl_Ioi, integral_Iic_eq_integral_Iio]
  simpa using (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding f (Iio 0)

lemma put_nonneg (hd : d.Feasible) (ht : d.Reg ⊤) (t) : 0 ≤ d.put t :=
  sub_nonneg.mpr (hd.score_le_H t ht)

lemma Feasible.continuous_put (hd : d.Feasible) : Continuous d.put :=
  hd.continuous_H.sub (continuous_const.sub (continuous_id.mul continuous_const))

lemma EBase.H_nonneg (h : d.EBase) (hd : d.Feasible) (t) : 0 ≤ d.H t := by
  simpa [score, h.deg_bot] using hd.score_le_H t h.bot

lemma EBase.fee_nonneg (h : d.EBase) (hd : d.Feasible) (t) : 0 ≤ d.H t + d.put (-t) :=
  add_nonneg (h.H_nonneg hd t) (put_nonneg hd h.top _)

lemma EBase.energy_le_integral (h : d.EBase) (hd : d.Feasible)
    (hi : IntegrableOn (fun t => d.H t + d.put (-t)) (Ioi 0)) :
    d.energy ≤ ↑(∫ t in Ioi 0, d.H t + d.put (-t)) := by
  refine energy_le_coe_iff.mpr fun x hx => ?_
  let f := fun t => d.slab x t - t * tailLen (cut x) t
  have hf : Integrable f := (h.adm hx).integrable.sub (tailLen_cost x).1
  calc
    _ = ∫ t in Ioi 0, f t + f (-t) := by
      rw [integral_both hf, obj, fd, ← (tailLen_cost x).2,
        ← integral_sub (h.adm hx).integrable (tailLen_cost x).1]
    _ ≤ _ := ?_
  refine setIntegral_mono_on (hf.add hf.comp_neg).integrableOn hi measurableSet_Ioi ?_
  intro t ht
  have ht : 0 < t := ht
  refine add_le_add ?_ ?_
  · simpa [f, slab, tailLen, ht.not_ge, score] using hd.score_le_H t (hx.reg t)
  · simp only [f, slab, tailLen, put, score, ite_eq_left (neg_nonpos.mpr ht.le)]
    have hh := hd.score_le_H (-t) (hx.reg (-t))
    rw [score] at hh
    linarith!

lemma EBase.energy_le_lintegral (h : d.EBase) (hd : d.Feasible) :
    d.energy ≤ ↑(∫⁻ t in Ioi 0, ENNReal.ofReal (d.H t + d.put (-t))) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => d.H t + d.put (-t) :=
    .of_forall fun t => h.fee_nonneg hd t
  by_cases hh : (∫⁻ t in Ioi 0, ENNReal.ofReal (d.H t + d.put (-t))) = ∞
  · rw [hh]; exact le_top
  have hi : IntegrableOn (fun t => d.H t + d.put (-t)) (Ioi 0) :=
    ⟨(hd.continuous_H.add (hd.continuous_put.comp continuous_neg)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr hh)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, EReal.coe_ennreal_ofReal]
  exact (h.energy_le_integral hd hi).trans (EReal.coe_le_coe (le_max_left _ _))

namespace EFin

variable (h : d.EFin)
include h

lemma feasible : d.Feasible where
  nonempty := ⟨⊥, h.bot⟩
  bdd := h.bdd

lemma score_le_H (t) (hu : d.Reg U) : d.score t U ≤ d.H t := h.feasible.score_le_H t hu

private lemma put_gap (t) :
    (flagLaw d.opt).put t - d.put t = (flagLaw d.opt).call t - d.H t := by
  have h' := (flagLaw d.opt).parity t
  rw [flagLaw.moment, flagLaw.mass, h.len_opt] at h'
  rw [put, score]
  linarith!

lemma flag_call (t) : (flagLaw d.opt).call t = d.H t := by
  have hc (t) : d.H t ≤ (flagLaw d.opt).call t := h.feasible.H_le_iff.mpr fun U hu =>
    (sub_le_sub (h.deg_le_pair hu) le_rfl).trans (flagLaw.le_call _ _ U)
  have hp (t) : d.put t ≤ (flagLaw d.opt).put t := by linarith [h.put_gap t, hc t]
  have hi : (flagLaw d.opt).tail 0 ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (d.H t + d.put (-t)) := by
    rw [← (flagLaw.square _).ofReal_tailReal, SLaw.tailReal_zero, flagLaw.ms, h.size_sq_opt,
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      ← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
      max_eq_left h.s_nonneg, h.coe_s]
    exact h.energy_le_lintegral h.feasible
  have he (t) (ht : 0 ≤ t) :
      d.H t + d.put (-t) = (flagLaw d.opt).call t + (flagLaw d.opt).put (-t) :=
    (flagLaw.square _).strict_fee _
      (h.feasible.continuous_H.add (h.feasible.continuous_put.comp continuous_neg))
      (h.fee_nonneg h.feasible) (fun _ => add_le_add (hc _) (hp _)) hi ht
  rcases le_total 0 t with ht|ht
  · linarith [he t ht, hc t, hp (-t)]
  have hh := he (-t) (neg_nonneg.mpr ht)
  rw [neg_neg] at hh
  linarith [hc (-t), hp t, h.put_gap t]

lemma slope_call (t) : d.slope.call t = d.H t :=
  congrFun (Classical.epsilon_spec (p := fun a : SLaw => a.call = d.H)
    ⟨_, funext h.flag_call⟩) t

lemma slope_eq : d.slope = flagLaw d.opt :=
  SLaw.call_ext fun t => (h.slope_call t).trans (h.flag_call t).symm

lemma slope_put (t) : d.slope.put t = d.put t := by
  rw [h.slope_eq]
  linarith [h.put_gap t, h.flag_call t]

lemma slope_mass : d.slope.mass = total L := h.slope_eq ▸ flagLaw.mass _
lemma slope_moment : d.slope.moment = d.deg ⊤ := by
  rw [h.slope_eq, flagLaw.moment, h.len_opt]

lemma slope_square : d.slope.Square := h.slope_eq ▸ flagLaw.square _
lemma slope_ms : d.slope.ms = 2 * d.s := by rw [h.slope_eq, flagLaw.ms, h.size_sq_opt]
lemma slope_tail : d.slope.tailReal 0 = d.s := by rw [SLaw.tailReal_zero, h.slope_ms]; ring

lemma int_H (r) : IntegrableOn d.H (Ioi r) := by
  rw [← funext h.slope_call]
  exact h.slope_square.int_call _

lemma int_put (r) : IntegrableOn (fun t => d.put (-t)) (Ioi r) := by
  rw [← funext h.slope_put]
  exact h.slope_square.int_put_neg _

lemma s_eq_integral : d.s = ∫ t in Ioi 0, d.H t + d.put (-t) := by
  rw [← h.slope_tail, ← funext h.slope_call, ← funext h.slope_put]
  rfl

lemma H_cut (t) :
    d.H t = pair d.opt (ind (cut d.opt t)) - t * len (cut d.opt t) := by
  rw [flagLaw.call_cut, h.flag_call]

variable {K : Type*} [RankLat K] {e : Deg K ℝ}

lemma slopeCallLE (he : e.EFin) (hc : ∀ t, d.H t ≤ e.H t) :
    d.slope.CallLE e.slope := by
  intro t; rw [h.slope_call, he.slope_call]; exact hc t

lemma slopePutLE (he : e.EFin) (hp : ∀ t, d.put t ≤ e.put t) :
    d.slope.PutLE e.slope := by
  intro t; rw [h.slope_put, he.slope_put]; exact hp t

lemma s_mono (he : e.EFin) (hc : ∀ t, d.H t ≤ e.H t) (hp : ∀ t, d.put t ≤ e.put t) :
    d.s ≤ e.s := by
  have hh := he.slope_square.ms_mono (h.slopeCallLE he hc) (h.slopePutLE he hp)
  rw [h.slope_ms, he.slope_ms] at hh
  linarith

lemma slope_eq_of_s (he : e.EFin) (hm : total L = total K)
    (hc : ∀ t, d.H t ≤ e.H t) (hp : ∀ t, d.put t ≤ e.put t)
    (hs : e.s ≤ d.s) : d.slope = e.slope := by
  refine he.slope_square.eq_of_ms ?_ (h.slopeCallLE he hc) (h.slopePutLE he hp) ?_
  · rw [h.slope_mass, he.slope_mass, hm]
  · rw [h.slope_ms, he.slope_ms]
    linarith

end EFin

lemma EBase.energy_eq_lintegral (h : d.EBase) (hd : d.Feasible) :
    d.energy = ↑(∫⁻ t in Ioi 0, ENNReal.ofReal (d.H t + d.put (-t))) := by
  by_cases hs : d.energy = ⊤
  · exact le_antisymm (h.energy_le_lintegral hd) (hs ▸ le_top)
  have hf : d.EFin := ⟨h, hs⟩
  rw [← ofReal_integral_eq_lintegral_ofReal
    (f := fun t => d.H t + d.put (-t)) ((hf.int_H _).add (hf.int_put _))
    (.of_forall fun t => h.fee_nonneg hd t),
    ← hf.s_eq_integral, EReal.coe_ennreal_ofReal, max_eq_left h.s_nonneg, hf.coe_s]

lemma EBase.small_iff_int (h : d.EBase) (hd : d.Feasible) :
    d.Small ↔ IntegrableOn d.H (Ioi 0) ∧ IntegrableOn (fun t => d.put (-t)) (Ioi 0) := by
  constructor
  · intro hs
    have hf : d.EFin := ⟨h, hs⟩
    exact ⟨hf.int_H _, hf.int_put _⟩
  · exact fun hi => small_of_le (h.energy_le_integral hd (hi.1.add hi.2))

lemma EBase.small_of_dom (h : d.EBase) (hd : d.Feasible) {a : SLaw} (ha : a.Square)
    (hc : ∀ t, d.H t ≤ a.call t) (hp : ∀ t, d.put t ≤ a.put t) : d.Small := by
  rw [h.small_iff_int hd]
  constructor
  · exact (ha.int_call _).mono' hd.continuous_H.aestronglyMeasurable (.of_forall fun t => by
      rw [Real.norm_of_nonneg (h.H_nonneg hd t)]
      exact hc t)
  · exact (ha.int_put_neg _).mono'
      ((hd.continuous_put.comp continuous_neg).aestronglyMeasurable) (.of_forall fun t => by
        rw [Real.norm_of_nonneg (put_nonneg hd h.top (-t))]
        exact hp _)

namespace EFin

variable (h : d.EFin)
include h

/-- Gap integrand plus slab is integrable on any flag. -/
lemma gap_plus_slab (x : F L) :
    Integrable (fun t => (d.H t - d.score t (cut x t)) + d.slab x t) ∧
    ∫ t, (d.H t - d.score t (cut x t)) + d.slab x t = d.s + size x ^ 2 / 2 := by
  have he (t) : d.H t - d.score t (cut x t) + d.slab x t =
      layer (fun U => pair (ind U) d.opt) d.opt t - t * tailLen (cut d.opt) t +
        t * tailLen (cut x) t := by
    rw [h.H_cut, score, slab, layer, tailLen, tailLen, h.deg_top_eq_pair,
      OAI.NumberTheory.HeckeWeil.AR.pair_comm d.opt (indic (⊤ : L)), OAI.NumberTheory.HeckeWeil.AR.pair_comm d.opt]
    split <;> ring!
  have hi := (@integrable_layer_pair (F L) inferInstance inferInstance d.opt d.opt).sub' (tailLen_cost d.opt).1
  simp_rw [he]
  refine ⟨hi.add (tailLen_cost x).1, ?_⟩
  rw [integral_add hi (tailLen_cost x).1, integral_sub (integrable_layer_pair _ _) (tailLen_cost _).1,
    integral_layer_pair, pair_self, (tailLen_cost _).2, (tailLen_cost _).2, h.size_sq_opt]
  ring

lemma adm_iff_gap : d.Adm x ↔
    (∀ᵐ t, d.Reg (cut x t)) ∧ Integrable (fun t => d.H t - d.score t (cut x t)) := by
  constructor
  · intro hx
    refine ⟨hx.ae, ?_⟩
    simpa only [add_sub_cancel_right] using (h.gap_plus_slab x).1.sub' hx.integrable
  · rintro ⟨hr, hi⟩
    refine ⟨hr, ?_⟩
    simpa only [add_sub_cancel_left] using (h.gap_plus_slab x).1.sub' hi

lemma integral_gap (hx : d.Adm x) :
    ∫ t, d.H t - d.score t (cut x t) = d.s - d.obj x := by
  have hg := (h.gap_plus_slab x).2
  rw [integral_add (h.adm_iff_gap.mp hx).2 hx.integrable] at hg
  rw [obj, fd]
  linarith

lemma isOpt_iff_ae : d.IsOpt x ↔ ∀ᵐ t, d.Opt t (cut x t) := by
  rw [h.isOpt_iff]
  constructor
  · rintro ⟨hx, hxo⟩
    have hae : (fun t => d.H t - d.score t (cut x t)) =ᵐ[volume] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae _ (h.adm_iff_gap.mp hx).2).mp
      · rw [h.integral_gap hx, hxo, sub_self]
      · exact hx.ae.mono fun t ht => sub_nonneg.mpr (h.score_le_H t ht)
    filter_upwards [hx.ae, hae] with t ht he using ⟨ht, (sub_eq_zero.mp he).symm⟩
  · intro ho
    have hae : (fun t => d.H t - d.score t (cut x t)) =ᵐ[volume] 0 :=
      ho.mono fun t ht => sub_eq_zero.mpr ht.2.symm
    have hx := h.adm_iff_gap.mpr ⟨ho.mono fun _ ht => ht.1, (integrable_zero ..).congr hae.symm⟩
    have hg := h.integral_gap hx
    simp only [integral_congr_ae hae, Pi.zero_apply, integral_zero] at hg
    exact ⟨hx, by linarith⟩

end EFin

end OAI.NumberTheory.BSD.RADCOM.Deg
