module
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Stochastic monotonicity of displacements

A consequence of the call laws: increasing the target increases integrals
of increasing functions. We only need this direction.

In particular the exponential moment increment for comparable targets is
bounded below by its first two Taylor terms (residual is increasing).
-/

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.AR

open Filter MeasureTheory Set
open scoped ENNReal

section
variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def BelowTail (μ ν : Measure ℝ) : Prop :=
  ∀ s t, s < t → μ (Ici t) ≤ ν (Ioi s)

lemma BelowTail.upper (h : BelowTail μ ν) {U : Set ℝ}
    (hu : MeasurableSet U) (up : IsUpperSet U) : μ U ≤ ν U := by
  rw [hu.measure_eq_iSup_isCompact μ, U.measure_eq_iInf_isOpen ν]
  refine le_iInf fun V => le_iInf fun sub => le_iInf fun v =>
    iSup_le fun K => iSup_le fun k => iSup_le fun c => ?_
  rcases K.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨t,ht,lo⟩ := c.exists_isLeast hne
  obtain ⟨s,b,⟨hst,htb⟩,sb⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (v.mem_nhds (sub (k ht)))
  refine (measure_mono ?_).trans ((h s t hst).trans (measure_mono ?_))
  · exact fun _ x => lo x
  · intro x hx
    rcases le_total t x with e|e
    · exact sub (up e (k ht))
    · exact sb ⟨hx,e.trans_lt htb⟩

lemma BelowTail.lower (h : BelowTail μ ν) (mass : μ univ = ν univ) {U : Set ℝ}
    (hu : MeasurableSet U) (dn : IsLowerSet U) : ν U ≤ μ U := by
  have e := h.upper hu.compl dn.compl
  rw [← compl_compl U,measure_compl hu.compl (measure_ne_top _ _),
    measure_compl hu.compl (measure_ne_top _ _),mass]
  exact tsub_le_tsub_left e _

omit [IsFiniteMeasure μ] in
lemma layer (μ : Measure ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂μ) = ∫⁻ t in Ioi 0, μ {x | t < max (f x) 0} := by
  simpa [ENNReal.ofReal_max] using lintegral_eq_lintegral_meas_lt μ
    (f := fun x => max (f x) 0) (ae_of_all _ fun _ => le_max_right ..)
    (hf.max measurable_const).aemeasurable

lemma BelowTail.integral (h : BelowTail μ ν) (mass : μ univ = ν univ)
    {f : ℝ → ℝ} (mono : Monotone f) (hm : Integrable f μ) (hn : Integrable f ν) :
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  have mf := mono.measurable
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hm,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hn]
  refine sub_le_sub (ENNReal.toReal_mono hn.lintegral_lt_top.ne ?_)
    (ENNReal.toReal_mono hm.neg.lintegral_lt_top.ne ?_)
  · rw [layer _ mf,layer _ mf]
    exact lintegral_mono fun _ => h.upper
      (measurableSet_lt measurable_const (mf.max measurable_const))
      (fun _ _ e y => lt_of_lt_of_le y (max_le_max (mono e) le_rfl))
  · have p : Measurable (fun a => -f a) := mf.neg
    rw [layer _ p,layer _ p]
    exact lintegral_mono fun _ => h.lower mass
      (measurableSet_lt measurable_const (mf.neg.max measurable_const))
      (fun _ _ e y => lt_of_lt_of_le y (max_le_max (neg_le_neg (mono e)) le_rfl))

end

variable {X : Type*} [WBT X] [LawTheory X] [StrikeAPI] {x y z : X}

public theorem displ_integral_mono (h : y ≤ z) {f : ℝ → ℝ} (mono : Monotone f)
    (hm : Integrable f (displ x y)) (hn : Integrable f (displ x z)) :
    (∫ t, f t ∂(displ x y)) ≤ ∫ t, f t ∂(displ x z) := by
  refine BelowTail.integral ?_ ?_ mono hm hn
  · intro s t hst
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
    refine (strike_secant (displ_int ..) hst).1.trans
      (le_trans ?_ (strike_secant (displ_int ..) hst).2)
    simp_rw [displ_call]
    refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hst).le
    have g := gap_sort y z (shift x t) (shift x s)
    have p := monotone_shift x hst.le
    rw [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_right.mpr p,sup_eq_left.mpr p] at g
    unfold call
    linarith only [g]
  · rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    exact (displ_mass ..).trans (displ_mass ..).symm

omit [StrikeAPI] in
lemma exp_res_monotone {H : ℝ} (hH : 0 < H) :
    Monotone (fun t => H^2 * Real.exp (t/H) - H*t - t^2/2) := by
  refine monotone_of_deriv_nonneg (by fun_prop) (fun t => ?_)
  have d := hasDerivAt_id' t
  have q : HasDerivAt (fun x => x^2) (1*t+t*1) t := by simpa only [sq] using d.fun_mul d
  rw [((((d.div_const H).exp.const_mul (H^2)).fun_sub (d.const_mul H)).fun_sub
    (q.div_const 2)).deriv]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t/H)) hH.le
  field_simp at h ⊢
  linarith

omit [StrikeAPI] in
lemma displ_integral_res {H : ℝ} (hx : Tight x) (hy : Tight y)
    (hm : Integrable (fun t => Real.exp (t/H)) (displ x y)) :
    (∫ t, H^2 * Real.exp (t/H) - H*t - t^2/2 ∂(displ x y)) =
      H^2 * (∫ t, Real.exp (t/H) ∂(displ x y)) - H * (len y - len x) - dist x y ^ 2/2 := by
  have h₁ := hm.const_mul (H^2)
  have h₂ := (displ_int x y).const_mul H
  have h : Integrable (fun t => H^2 * Real.exp (t/H) - H*t) (displ x y) := h₁.sub h₂
  rw [integral_sub h ((displ_sq ..).div_const _), integral_sub h₁ h₂,
    integral_const_mul,integral_const_mul,displ_mean,integral_div,displ_second hx hy]

public theorem displ_exp_increment {H : ℝ} (hH : 0 < H) (h : y ≤ z)
    (hx : Tight x) (hy : Tight y) (hz : Tight z)
    (hm : Integrable (fun t => Real.exp (t/H)) (displ x y))
    (hn : Integrable (fun t => Real.exp (t/H)) (displ x z)) :
    (dist x z ^ 2 - dist x y ^ 2)/2 ≤
       H^2 * ((∫ t, Real.exp (t/H) ∂(displ x z)) - (∫ t, Real.exp (t/H) ∂(displ x y))) -
       H * (len z - len y) := by
  have p (v : X) (hv : Integrable (fun t => Real.exp (t/H)) (displ x v)) :
      Integrable (fun t => H^2 * Real.exp (t/H) - H*t - t^2/2) (displ x v) :=
    ((hv.const_mul _).sub ((displ_int ..).const_mul _)).sub ((displ_sq ..).div_const _)
  have e := displ_integral_mono h (exp_res_monotone hH) (p _ hm) (p _ hn)
  rw [displ_integral_res hx hy hm,displ_integral_res hx hz hn] at e
  linarith

end OAI.NumberTheory.HeckeWeil.AR
