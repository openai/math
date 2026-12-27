module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.SubharmonicLog
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.LapPos
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local Riesz decomposition

On each disk a proper subharmonic function is a log potential plus a
harmonic function. First almost everywhere, by matching the Laplacian;
then at every point, by taking approximate limits. We use this to deduce
Jensen slopes and submean inequalities for compositions.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

noncomputable section

namespace BSD.P3.Potential

namespace Local

open InnerProductSpace Log

variable {f : ℂ → EReal} {μ : Measure ℂ} {s : Set ℂ} {z : ℂ} {r : ℝ}

/-- The representation, with a measurable harmonic part. -/
structure Rep (f : ℂ → EReal) (μ : Measure ℂ) extends Kernel where
  K : Set ℂ
  bound : interior K ⊆ closedBall 0 R
  h : ℂ → ℝ
  meas : Measurable h
  harm : HarmonicOnNhd h (interior K)
  eqn : ∀ w ∈ interior K, f w = toKernel.pot w + ↑(h w)
  measure : ν = μ.restrict K

lemma Riesz.representation (hf : Riesz f s μ) {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ k : Rep f μ, k.K = K := by
  classical
  obtain ⟨R₀,h₀⟩ := hK.isBounded.subset_ball 0
  let R := max R₀ 1
  have hb' : K ⊆ ball 0 R := h₀.trans (ball_subset_ball (le_max_left _ _))
  let k : Kernel := ⟨R, by unfold R; positivity, μ.restrict K,
    ⟨by rw [Measure.restrict_apply_univ]; exact hf.finite hK hKs⟩,
    (ae_restrict_mem hK.measurableSet).mono fun _ ha ↦ ball_subset_closedBall (hb' ha)⟩
  have := k.finite
  obtain ⟨hpot, hi⟩ := hasCurvature_integral_log k.ν (isCompact_closedBall 0 R)
    (mem_ae_iff.mp k.support)
  have ho : IsOpen (interior K) := isOpen_interior
  have hs := interior_subset.trans hKs
  have hc := interior_subset.trans hb'
  have hb := hc.trans ball_subset_closedBall
  obtain ⟨g, hg, he⟩ := ((hf.curv.mono ho hs).sub
    (hpot.mono ho (subset_univ _))).hasHarmonicRep (by
      intro z r _ hzr
      rw [Mass.eval_sub, Mass.eval_ofMeasure, Mass.eval_ofMeasure]
      · simp [k, measureReal_def, Measure.restrict_apply measurableSet_closedBall,
          inter_eq_self_of_subset_left (hzr.trans interior_subset)]
      · rw [Mass.total_ofMeasure]
        exact hf.finite (isCompact_closedBall ..) (hzr.trans hs)
      · rw [Mass.total_ofMeasure]
        exact measure_lt_top ..)
  let g' := (interior K).piecewise g (fun _ ↦ 0)
  have eq (z) (hz : z ∈ interior K) : g' z = g z := _root_.ite_eq_left hz
  refine ⟨⟨k, K, hb, g', hg.continuousOn.measurable_piecewise continuousOn_const ho.measurableSet,
    ?_, ?_, rfl⟩, rfl⟩
  · exact fun z hz ↦ (harmonicAt_congr_nhds
      (eventually_of_mem (ho.mem_nhds hz) eq)).mpr (hg z hz)
  intro z hz
  rw [eq z hz]
  have hl : Tendsto (fun w ↦ k.pot w + ↑(g w)) (ap z) (𝓝 (k.pot z + ↑(g z))) :=
    (EReal.continuousAt_add (.inr (by simp)) (.inr (by simp))).tendsto.comp
      ((k.tendsto_ap (hc hz)).prodMk_nhds
        (EReal.tendsto_coe.mpr ((hg _ hz).1.continuousAt.tendsto.mono_left (ap_le_nhds z))))
  refine tendsto_nhds_unique ((hf.tendsto_ap (hs hz)).congr' ?_) hl
  have hne : ∀ᵐ w, ∀ᵐ a ∂k.ν, w ≠ a :=
    (Measure.ae_ae_comm (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
      (Eventually.of_forall fun a ↦ compl_mem_ae_iff.mpr (measure_singleton a))
  filter_upwards [ap_le_nhds z (ho.mem_nhds hz), ap_le_ae z hi,
    ap_le_ae z hne, ap_le_ae z ((ae_restrict_iff' ho.measurableSet).mp he),
    ap_le_ae z hf.ae_ne_bot] with w hw hi' hn he' hfw
  rw [k.pot_eq (hb hw) hi' hn, ← he' hw, Pi.sub_apply, ← EReal.coe_add, add_sub_cancel,
    EReal.coe_toReal (hf.ne_top (hs hw)) (hfw (hs hw))]

namespace Rep

variable (k : Rep f μ)

lemma real (h : z ∈ interior k.K) (hne : k.pot z ≠ ⊥) :
    (f z).toReal = (k.pot z).toReal + k.h z := by
  rw [k.eqn z h, EReal.toReal_add (k.ne_top z) hne (by simp) (by simp), EReal.toReal_coe]

lemma pot_ne (h : z ∈ interior k.K) (hz : f z ≠ ⊥) : k.pot z ≠ ⊥ := by
  rw [k.eqn z h] at hz
  simpa using hz

lemma circle {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall z r)) (hm : Measurable g)
    (hr : 0 < r) (hK : MapsTo g (closedBall z r) (interior k.K))
    {x : ℝ} (hp : LeMean x (fun w ↦ k.pot (g w)) (circ z r)) :
    LeMean (x + k.h (g z)) (f ∘ g) (circ z r) ∧
    (∫ w, (f (g w)).toReal ∂circ z r) =
      (∫ w, (k.pot (g w)).toReal ∂circ z r) + k.h (g z) := by
  have hc : HarmonicOnNhd (k.h ∘ g) (closedBall z r) := by
    intro w hw
    obtain ⟨r',hr',hb⟩ := Metric.isOpen_iff.mp isOpen_interior (g w) (hK hw)
    have hh : HarmonicOnNhd k.h (ball (g w) r') := fun _ hu ↦ k.harm _ (hb hu)
    obtain ⟨F, hF, he⟩ := hh.exists_analyticOnNhd_ball_re_eq
    have h₁ := ((hF _ (mem_ball_self hr')).comp (hg _ hw)).harmonicAt_re
    exact (harmonicAt_congr_nhds
      (((hg _ hw).continuousAt.eventually (ball_mem_nhds _ hr')).mono
        (fun _ ha ↦ he ha))).mp h₁
  have hi := integrable_circ (k.meas.comp hm)
    (ContinuousOn.circleIntegrable hr.le (hc.continuousOn.mono sphere_subset_closedBall))
  have he : ∫ w, (k.h ∘ g) w ∂circ z r = k.h (g z) := by
    rw [integral_circ (k.meas.comp hm), _root_.InnerProductSpace.HarmonicOnNhd.circleAverage_eq]
    · rfl
    · rwa [abs_of_pos hr]
  have hl : LeMean (k.h (g z)) (fun w ↦ ↑(k.h (g w))) (circ z r) :=
    ⟨by simp, hi, he.ge⟩
  constructor
  · exact (hp.add hl).congr ((ae_circ z hr.le).mono fun w hw ↦
      (k.eqn _ (hK (sphere_subset_closedBall hw))).symm)
  · rw [← he, ← integral_add hp.integrable hi]
    apply integral_congr_ae
    filter_upwards [hp.ae, ae_circ z hr.le] with w hw hwr
    exact k.real (hK (sphere_subset_closedBall hwr)) hw.2

lemma le_comp {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g (closedBall z r)) (hm : Measurable g)
    (hz : f (g z) ≠ ⊥) (hr : 0 < r) (hK : MapsTo g (closedBall z r) (interior k.K)) :
    LeMean (f (g z)).toReal (f ∘ g) (circ z r) := by
  have hk := hK (mem_closedBall_self hr.le)
  have hn := k.pot_ne hk hz
  rw [k.real hk hn]
  exact (k.circle hg hm hr hK (k.leMean_circ hg hm hn hr
    (fun _ hw ↦ k.bound (hK hw)))).1

lemma formula (hr : 0 < r) (hK : closedBall z r ⊆ interior k.K) :
    let m := (∫ a, Kernel.avg z r a ∂k.ν) + k.h z
    LeMean m f (circ z r) ∧
      increment f z r = m - (f z).toReal := by
  obtain ⟨h,e⟩ := k.toKernel.integral_circ hr (hK.trans k.bound)
  obtain ⟨ha,he⟩ := k.circle (g := fun x ↦ x) analyticOnNhd_id measurable_id hr
    (fun _ hw ↦ hK hw) h
  exact ⟨ha, by rw [increment, he, e]⟩

end Rep

lemma Proper.sh_comp (hf : Proper f s) {g : ℂ → ℂ} {t : Set ℂ} (ht : IsOpen t)
    (hg : AnalyticOnNhd ℂ g t) (h : MapsTo g t s) :
    SH (f ∘ g) t where
  isOpen := ht
  ne_top hz := hf.ne_top (h hz)
  usc hz := (hf.usc (h hz)).comp (hg _ hz).continuousAt
  leMean_circ {z} {r} hz hr hr' := by
    classical
    let a := t.piecewise g (fun _ ↦ 0)
    have e (w) (hw : w ∈ t) : a w = g w := _root_.ite_eq_left hw
    have hm : Measurable a := hg.continuousOn.measurable_piecewise continuousOn_const ht.measurableSet
    have ha : AnalyticOnNhd ℂ a (closedBall z r) := fun w hw ↦
      (analyticAt_congr (eventually_of_mem (ht.mem_nhds (hr' hw)) e)).mpr (hg w (hr' hw))
    rw [Function.comp_apply, ← e z (hr' (mem_closedBall_self hr.le))] at hz ⊢
    obtain ⟨K,hK,hi,hs⟩ := exists_compact_between
      ((isCompact_closedBall ..).image_of_continuousOn ha.continuousOn) hf.isOpen
      (image_subset_iff.mpr fun w hw ↦ show a w ∈ s from (e w (hr' hw)).symm ▸ h (hr' hw))
    obtain ⟨_,hmass⟩ := hf.exists_riesz
    obtain ⟨k,rfl⟩ := hmass.representation hK hs
    refine (k.le_comp ha hm hz hr (mapsTo_iff_image_subset.mpr hi)).congr ?_
    exact (ae_circ z hr.le).mono fun w hw ↦ congrArg f (e w (hr' (sphere_subset_closedBall hw)))

end Local

lemma Subharmonic.Impl.leMean_area_comp {f : ℂ → EReal} {z : ℂ} {r : ℝ}
    (hf : Subharmonic f) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall z r))
    (hz : f (g z) ≠ ⊥) (hr : 0 < r) :
    LeMean (f (g z)).toReal (f ∘ g) (area z r) :=
  ((hf.proper ⟨_,hz⟩).sh_comp (isOpen_analyticAt ℂ g) (fun _ h ↦ h)
    (fun _ _ ↦ trivial)).leMean_area hz hr (fun w hw ↦ hg w hw)

namespace Local

open Log

section

variable (f : ℂ → EReal) (z : ℂ)

/-- Kernel for Jensen's formula: `log(max(distance,r))`; for regular z
subtract `log distance` so this is `log⁺(r/distance)` a.e. -/
def profile (r : ℝ) (a : ℂ) :=
  Kernel.avg z r a - (if f z = ⊥ then 0 else log ‖z-a‖)

/-- Local Jensen formula. `C` is zero at regular centers; there we
subtracted an actual value, and z has no atom. -/
structure Jensen (μ : Measure ℂ) (R C : ℝ) : Prop where
  regular : f z ≠ ⊥ → C = 0 ∧ μ {z} = 0
  finite : μ (closedBall z R) < ∞
  eqn {r : ℝ} (hr : 0 < r) (hr' : r < R) :
    IntegrableOn (profile f z r) (closedBall z R) μ ∧
    increment f z r = (∫ a in closedBall z R, profile f z r a ∂μ) + C

end

variable {f : ℂ → EReal} {μ : Measure ℂ} {s : Set ℂ} {z : ℂ} {r R : ℝ}

lemma enlarge (hs : IsOpen s) (hr : 0 ≤ r) (h : closedBall z r ⊆ s) :
    ∃ R > r, closedBall z R ⊆ s := by
  obtain ⟨δ,hδ,hδ'⟩ := (isCompact_closedBall ..).exists_cthickening_subset_open hs h
  rw [cthickening_closedBall hδ.le hr] at hδ'
  exact ⟨_, lt_add_of_pos_left _ hδ, hδ'⟩

lemma Riesz.circle (hf : Riesz f s μ)
    (hr : 0 < r) (h : closedBall z r ⊆ s) :
    (∀ᵐ w ∂circ z r, f w ≠ ⊤ ∧ f w ≠ ⊥) ∧
    Integrable (fun w ↦ (f w).toReal) (circ z r) := by
  obtain ⟨K,hK,hi,hKs⟩ := exists_compact_between (isCompact_closedBall ..) hf.isOpen h
  obtain ⟨k, rfl⟩ := hf.representation hK hKs
  have hm := (k.formula hr hi).1
  exact ⟨hm.ae, hm.integrable⟩

lemma Riesz.jensen (hf : Riesz f s μ) (hr : 0 ≤ r) (h : closedBall z r ⊆ s) :
    ∃ R > r, ∃ C, Jensen f z μ R C := by
  obtain ⟨R,hR,hRs⟩ := enlarge hf.isOpen hr h
  refine ⟨R,hR,?_⟩
  have hpos := hr.trans_lt hR
  obtain ⟨k,hk⟩ := hf.representation (isCompact_closedBall ..) hRs
  have eμ : μ.restrict (closedBall z R) = k.ν := by rw [k.measure, hk]
  have hm := hf.finite (isCompact_closedBall ..) hRs
  have hb : ball z R ⊆ interior k.K :=
    interior_maximal (hk ▸ ball_subset_closedBall) isOpen_ball
  by_cases hz : f z = ⊥
  · refine ⟨k.h z, by simp [hz], hm, fun {t} ht ht' ↦ ?_⟩
    have e : profile f z t = Kernel.avg z t := by ext; simp [profile,hz]
    rw [e, IntegrableOn, eμ]
    rw [(k.formula ht ((closedBall_subset_ball ht').trans hb)).2, hz, EReal.toReal_bot, sub_zero]
    exact ⟨k.integrable_avg z ht,rfl⟩
  have hkz := hb (mem_ball_self hpos)
  have hn := k.pot_ne hkz hz
  obtain ⟨hi,hne⟩ := k.log_integrable (k.bound hkz) hn
  refine ⟨0, fun _ ↦ ⟨rfl, ?_⟩, hm, fun {t} ht ht' ↦ ?_⟩
  · have ez : k.ν {z} = 0 := compl_mem_ae_iff.mp (hne.mono fun _ hw ↦ hw.symm)
    rwa [← eμ, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr (mem_closedBall_self hpos.le))] at ez
  have e : profile f z t = fun a ↦ Kernel.avg z t a - log ‖z-a‖ := by
    ext; simp [profile,hz]
  rw [e, IntegrableOn, eμ]
  refine ⟨(k.integrable_avg z ht).sub hi, ?_⟩
  rw [(k.formula ht ((closedBall_subset_ball ht').trans hb)).2,
    k.real hkz hn, k.pot_eq (k.bound hkz) hi hne, EReal.toReal_coe,
    integral_sub (k.integrable_avg z ht) hi]
  ring

lemma SH.increment_nonneg (hf : SH f s) (hz : f z ≠ ⊥) (hr : 0 < r)
    (h : closedBall z r ⊆ s) : 0 ≤ increment f z r :=
  sub_nonneg.mpr (hf.leMean_circ hz hr h).le

lemma SH.tendsto_increment_zero (hf : SH f s) (hz : z ∈ s) (hne : f z ≠ ⊥) :
    Tendsto (increment f z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hf.isOpen.mem_nhds hz)
  refine tendsto_order.mpr ⟨fun b hb' ↦ ?_, fun b hb' ↦ ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT hr] with t ht
    exact hb'.trans_le (hf.increment_nonneg hne ht.1 ((closedBall_subset_closedBall ht.2).trans hb))
  let c := b / 2 + (f z).toReal
  obtain ⟨R,hR,hR'⟩ := nhds_basis_closedBall.mem_iff.mp (hf.usc hz ↑c (by
    rw [show c = b/2 + (f z).toReal by rfl]
    exact (EReal.coe_toReal (hf.ne_top hz) hne).symm.trans_lt (by gcongr; linarith)))
  filter_upwards [Ioc_mem_nhdsGT hr, Ioc_mem_nhdsGT hR] with t ht ht'
  have hm := hf.leMean_circ hne ht.1 ((closedBall_subset_closedBall ht.2).trans hb)
  rw [increment, sub_lt_iff_lt_add]
  refine (integral_mono_ae hm.integrable (integrable_const c) ?_).trans_lt ?_
  · filter_upwards [ae_circ z ht.1.le, hm.ae] with w hw hn
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hn.1 hn.2]
    exact (hR' (closedBall_subset_closedBall ht'.2 (sphere_subset_closedBall hw))).le
  · simp [c]
    linarith

lemma increment_zero (f : ℂ → EReal) (z : ℂ) : increment f z 0 = 0 := by
  have h : (fun w ↦ (f w).toReal) =ᵐ[circ z 0] fun _ ↦ (f z).toReal := by
    filter_upwards [ae_circ z le_rfl] with w hw
    rw [dist_eq_zero.mp hw]
  rw [increment, integral_congr_ae h]; simp

end Local

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
