module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp
import Mathlib.Probability.Moments.MGFAnalytic

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Mellin identity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open H2 MeasureTheory

variable {I R J K : Type} [Nonempty I] [CommRing R] [CharZero R] [NormedField K]
  {s : SiteMap I R J K} {m : Menu I}

class Stage.Exact (p : Stage s m) : Prop where
  mellin (X : m.rig R) {y x x' : s.RowType X}
    (h : s.Pair y x) (h' : s.Aligned x') (d : ℝ) (hd : 0 < d) :
    Integrable (fun z => Real.exp (z/d)) (disp (p.eval X x) (p.eval X x')) ∧
    s.quote y x' d = (↑(d * Real.log
      (∫ z, Real.exp (z/d) ∂disp (p.eval X x) (p.eval X x'))) : EReal)

open _root_.Filter Filter Topology


section
open ProbabilityTheory

theorem expansion (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q : ℝ → ℝ) (M D : ℝ)
    (hM : (∫ z, z ∂μ) = M) (hD : (∫ z, z^2 ∂μ) = D)
    (hi : ∀ t : ℝ, Integrable (fun z => Real.exp (t * z)) μ)
    (hq : ∀ d > 0, q d = d * Real.log (∫ z, Real.exp (z/d) ∂μ)) :
    Tendsto (fun d => 2 * d * (q d - M)) atTop (𝓝 (D - M^2)) := by
  have hi' : interior (integrableExpSet id μ) = Set.univ :=
    interior_eq_univ.mpr (Set.eq_univ_of_forall hi)
  have ha := analyticOnNhd_cgf (X := id) (μ := μ)
  rw [hi'] at ha
  have h0 : 0 ∈ interior (integrableExpSet id μ) := by simp [hi']
  have hm : deriv (cgf id μ) 0 = M := by
    rw [deriv_cgf_zero h0]
    simpa using hM
  have hd : iteratedDeriv 2 (cgf id μ) 0 = D - M^2 := by
    rw [iteratedDeriv_two_cgf h0, hm]
    simp [hD]
  have ht := Real.taylor_tendsto convex_univ (Set.mem_univ 0)
    (ha.contDiffOn uniqueDiffOn_univ) (n := 2)
  simp [hm, hd] at ht

  have h := ((ht.comp tendsto_inv_atTop_zero).const_mul 2).add_const (D - M^2)
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with d hd'
  have he : q d = d * cgf id μ d⁻¹ := by
    simp [hq d hd',div_eq_inv_mul,cgf,mgf]
  rw [Function.comp_apply,he]
  field_simp
  ring

end

private theorem sq_le (x : ℝ) : x^2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  wlog hx : 0 ≤ x
  · simpa [add_comm] using this (-x) (by linarith)
  have h := pow_le_pow_left₀ (show 0 ≤ x/2 by positivity)
    (Real.self_le_sinh_iff.mpr (by positivity)) 2
  have k := Real.cosh_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cosh_eq] at k
  linarith [Real.cosh_sq_sub_sinh_sq (x/2)]


namespace Stage

variable (p : Stage s m) [p.Exact] (X : m.rig R)
  {y x y' x' : s.RowType X} (h : s.Pair y x)

include p h

theorem quote_eq (h' : s.Aligned x') {d : ℝ} (hd : 0 < d) :
    s.quote y x' d = (↑(d * Real.log
      (∫ z, Real.exp (z/d) ∂disp (p.eval X x) (p.eval X x'))) : EReal) :=
  (Exact.mellin X h h' d hd).2

theorem integrable_exp (h' : s.Aligned x') {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => Real.exp (z/d)) (disp (p.eval X x) (p.eval X x')) :=
  (Exact.mellin X h h' d hd).1

theorem coe_quote (h' : s.Aligned x') {d : ℝ} (hd : 0 < d) :
    ((s.quote y x' d).toReal : EReal) = s.quote y x' d := by
  rw [p.quote_eq X h h' hd,EReal.toReal_coe]


theorem exp_le (h' : s.Aligned x') {d : ℝ} (hd : 0 < d) :
    Real.exp ((vol (p.eval X x') - vol (p.eval X x)) / d) ≤
      ∫ z, Real.exp (z/d) ∂disp (p.eval X x) (p.eval X x') := by
  have := disp_prob (p.geo.mass_eq _) (p.eval X x) (p.eval X x')
  rw [← disp_mean, ← integral_div]
  exact convexOn_exp.map_integral_le (by fun_prop) isClosed_univ
    (.of_forall (by simp)) ((disp_integrable ..).div_const d) (p.integrable_exp X h h' hd)

theorem exp_quote (h' : s.Aligned x') {d : ℝ} (hd : 0 < d) :
    Real.exp ((s.quote y x' d).toReal / d) =
      ∫ z, Real.exp (z/d) ∂disp (p.eval X x) (p.eval X x') := by
  rw [p.quote_eq X h h' hd,EReal.toReal_coe,mul_div_cancel_left₀ _ hd.ne']
  exact Real.exp_log ((Real.exp_pos _).trans_le (p.exp_le X h h' hd))

theorem vol_le_quote (h' : s.Aligned x') {d : ℝ} (hd : 0 < d) :
    vol (p.eval X x') - vol (p.eval X x) ≤ (s.quote y x' d).toReal := by
  have g := p.exp_le X h h' hd
  rwa [← p.exp_quote X h h' hd, Real.exp_le_exp, div_le_div_iff_of_pos_right hd] at g

theorem integrable_neg_exp (h' : s.Aligned x') {d : ℝ} (hd : 0 < d) :
    Integrable (fun z => Real.exp (-z/d)) (disp (p.eval X x') (p.eval X x)) := by
  have g := p.integrable_exp X h h' hd
  rw [disp_swap] at g
  exact g.comp_measurable (by fun_prop)


theorem dist_sq_le (h' : s.Pair y' x') {d : ℝ} (hd : 0 < d) :
    dist (p.eval X x) (p.eval X x') ^ 2 ≤ d^2 *
      (Real.exp ((s.quote y x' d).toReal / d) +
        Real.exp ((s.quote y' x d).toReal / d) - 2) := by
  rw [p.exp_quote X h h'.aligned hd,p.exp_quote X h' h.aligned hd,
    disp_swap (p.eval X x) (p.eval X x'),integral_map (by fun_prop) (by fun_prop)]
  have i := p.integrable_exp X h h'.aligned hd
  have k := p.integrable_neg_exp X h' h.aligned hd
  rw [← integral_add i k,← (H2.near (p.eval X x) (p.eval X x')).disp_sq]
  have := disp_prob (p.geo.mass_eq _) (p.eval X x) (p.eval X x')
  apply (div_le_iff₀' (sq_pos_of_pos hd)).mp
  rw [← integral_div,le_sub_iff_add_le]
  simpa [integral_add ((disp_integrable_sq ..).div_const _) (integrable_const (2 : ℝ))] using
    integral_mono (((disp_integrable_sq ..).div_const (d^2)).add
      (integrable_const (2 : ℝ))) (i.add k)
      (fun z => by simpa only [div_pow, Pi.add_apply, neg_div] using
        le_sub_iff_add_le.mp (sq_le (z/d)))


omit h in
theorem integrable_exp_mul (hx : s.Aligned x) (h' : s.Aligned x') (t : ℝ) :
    Integrable (fun z => Real.exp (t * z)) (disp (p.eval X x) (p.eval X x')) := by
  rcases lt_trichotomy 0 t with ht|ht|ht
  · obtain ⟨_,h⟩ := hx
    simpa [div_eq_inv_mul] using p.integrable_exp X h h' (inv_pos.mpr ht)
  · subst t; simp
  · obtain ⟨_,h⟩ := h'
    simpa [div_eq_inv_mul] using p.integrable_neg_exp X h hx (inv_pos.mpr (neg_pos.mpr ht))

theorem expand (h' : s.Aligned x') :
    Tendsto (fun d => 2 * d * ((s.quote y x' d).toReal - (vol (p.eval X x') - vol (p.eval X x))))
      atTop (𝓝 (dist (p.eval X x) (p.eval X x') ^ 2 - (vol (p.eval X x') - vol (p.eval X x))^2)) := by
  have := disp_prob (p.geo.mass_eq _) (p.eval X x) (p.eval X x')
  refine expansion _ _ _ _ (disp_mean ..) (H2.near _ _).disp_sq
    (p.integrable_exp_mul X h.aligned h') ?_
  intro d hd
  rw [p.quote_eq X h h' hd, EReal.toReal_coe]

theorem quote_tendsto (h' : s.Aligned x') :
    Tendsto (fun d => (s.quote y x' d).toReal)
      atTop (𝓝 (vol (p.eval X x') - vol (p.eval X x))) := by
  apply tendsto_sub_nhds_zero_iff.mp
  exact ((p.expand X h h').div_atTop
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).congr'
      ((eventually_gt_atTop 0).mono fun _ hd => mul_div_cancel_left₀ _ (by positivity))


theorem same_vol (h' : s.Aligned x') (a : ℝ)
    (ha : Tendsto (fun d => 2 * d * (s.quote y x' d).toReal) atTop (𝓝 a)) :
    vol (p.eval X x) = vol (p.eval X x') ∧ dist (p.eval X x) (p.eval X x') ^ 2 = a := by
  have eq : vol (p.eval X x') - vol (p.eval X x) = 0 :=
    tendsto_nhds_unique (p.quote_tendsto X h h') <|
      (ha.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))).congr'
        ((eventually_gt_atTop 0).mono fun _ hd => mul_div_cancel_left₀ _ (by positivity))
  have ht := p.expand X h h'
  rw [eq] at ht
  simp at ht
  exact ⟨(sub_eq_zero.mp eq).symm, tendsto_nhds_unique ht ha⟩

theorem eval_eq_iff (h' : s.Aligned x') :
    p.eval X x = p.eval X x' ↔ ∀ d > 0, s.quote y x' d = 0 := by
  constructor
  · intro e d hd
    rw [p.quote_eq X h h' hd, ← e, ← p.quote_eq X h h.aligned hd, h.paired d hd]
  · intro g
    have ht : Tendsto (fun d => 2 * d * (s.quote y x' d).toReal) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      simp [g d hd]
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (p.same_vol X h h' 0 ht).2)

end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
