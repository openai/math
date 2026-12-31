module

public import OAI.NumberTheory.Langlands.Bose.Moment
import OAI.NumberTheory.Langlands.Bose.Tail
import OAI.NumberTheory.Langlands.Bose.Slab
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.NumberTheory.Langlands.AffineEnd

/-!
# Mass in the truncated case

Approximate indicator mass by differences of projected calls at
positive strikes `c` and `2c`. Evaluate the limit with an ordinary
derivative at zero (`slope`); in the difference, log singularities
cancel even before passing to the limit.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {b : ℝ} {q : ℕ}

open Real in
private theorem diff_fee (x : ℝ) (hx : 0 < x) :
    segFee 1 x - segFee 1 (2*x) = Real.log (1 + Real.exp (-x)) := by
  have : 0 < 1 - exp (-x) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [segFee, segFee, div_one, div_one, show -(2*x) = -x + -x by ring, exp_add,
    show 1 - exp (-x)*exp (-x) = (1-exp (-x))*(1+exp (-x)) by ring,
    log_mul this.ne' (by positivity)]
  ring

open Real in
private theorem slope (hb : 0 < b) (hq : q ≠ 0) :
    Tendsto (fun c => 2 * ((psi q 1 (c/b) - psi q 1 (2*c/b))/c))
      (𝓝[>] 0) (𝓝 (((q : ℝ)-1)/b)) := by
  have der (k : ℝ) :
      HasDerivAt (fun c : ℝ => Real.log (1 + Real.exp (-(k*(c/b)))))
        (-(k*(1/b))/2) 0 := by
    convert (((((hasDerivAt_id' (0 : ℝ)).div_const b).const_mul k).neg.exp.const_add 1).log
      (by simp)) using 1; norm_num
  rw [show ((q : ℝ)-1)/b = 2*(-(1*(1/b))/2 - -((q : ℝ)*(1/b))/2) by ring]
  refine ((((der 1).sub (der (q : ℝ))).tendsto_slope_zero.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ _ from
      nhdsWithin_mono _ (fun _ h => (Set.mem_Ioi.mp h).ne'))).const_mul 2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have : 0 < c := hc
  simp only [Pi.sub_apply, zero_add, one_mul, zero_div, mul_zero, sub_self, sub_zero, smul_eq_mul,
    psi, ite_eq_right hq]
  rw [← diff_fee _ (by positivity), ← diff_fee _ (by positivity),
    mul_left_comm 2 (q : ℝ), ← mul_div_assoc]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def latch (v : E) (c : ℝ) (z : E) : ℝ :=
  ((hinge v c z - hinge v (2*c) z) + (hinge (-v) c z - hinge (-v) (2*c) z)) / c

private theorem latch_mem {c : ℝ} (hc : 0 < c) (v z : E) :
    latch v c z ∈ Set.Icc 0 1 := by
  simp only [latch, Set.mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc, hinge, inner_neg_left]
  grind

private theorem latch_eq {c : ℝ} (hc : 0 < c) (v z : E) (h : c < |⟪v, z⟫| / 2) :
    latch v c z = 1 := by
  simp only [latch, div_eq_one_iff_eq hc.ne', hinge, inner_neg_left]
  grind

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

public theorem cutNu_mass (hb : 0 < b) (hq : q ≠ 0) :
    cutNu E b q Set.univ = ENNReal.ofReal (((q : ℝ)-1)/b) := by
  obtain ⟨v, hv⟩ : ∃ v : E, ‖v‖ = 1 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩
  let μ := cutNu E b q
  let f := fun c z => ENNReal.ofReal (latch v c z)
  have H : Hits μ _ := cutNu_hits hb q
  have t : Tendsto (fun c => ∫⁻ z, f c z ∂μ) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (((q : ℝ)-1)/b))) := by
    refine (ENNReal.tendsto_ofReal (slope hb hq)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc : 0 < c := hc
    have hc' : 0 < 2*c := by positivity
    have i (u : E) := (H.calls u hc).sub' (H.calls u hc')
    have ii : Integrable (latch v c) μ := ((i v).add (i (-v))).div_const c
    dsimp only [f]
    rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ (fun z => (latch_mem hc v z).1))]
    congr 1
    unfold latch
    rw [integral_div, integral_add (i v) (i (-v)), integral_sub (H.calls _ hc) (H.calls _ hc'),
      integral_sub (H.calls _ hc) (H.calls _ hc'), H.integral _ hc, H.integral _ hc',
      H.integral _ hc, H.integral _ hc', norm_neg, hv]
    ring
  rw [← lintegral_one (μ := μ)]
  apply le_antisymm
  · rw [← t.liminf_eq]
    have hf c : Measurable (f c) := by unfold f latch hinge; fun_prop
    refine le_trans ?_ (lintegral_liminf_le hf)
    apply lintegral_mono_ae
    have hv' : v ≠ 0 := by intro h; simp [h] at hv
    filter_upwards [ae_mono ((cutNu_le hb q).trans (nu_le b)) (ae_abs_inner_ne hv' 0)] with z hz
    have h : Tendsto (fun c => f c z) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos ((abs_nonneg _).lt_of_ne' hz))] with c hc
      simp [f, latch_eq hc.1 v z hc.2]
    exact h.liminf_eq.ge
  · apply le_of_tendsto t
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact lintegral_mono (fun z => ENNReal.ofReal_le_one.mpr (latch_mem hc v z).2)

public theorem cutNu_finite (hb : 0 < b) (hq : q ≠ 0) :
    IsFiniteMeasure (cutNu E b q) := ⟨by rw [cutNu_mass hb hq]; simp⟩

public theorem cutNu_pl (hb : 0 < b) {f : E → ℝ} (hf : IsPL f)
    (hz : q = 0 → f =ᶠ[𝓝 0] 0) : Integrable f (cutNu E b q) := by
  rcases eq_or_ne q 0 with rfl|hq
  · rw [cutNu_zero]
    exact (nu_calls b).integrable_pl hf (hz rfl)
  have := cutNu_finite (E := E) hb hq
  have hi : Integrable (fun z => 1 + ‖z‖ ^ 2) (cutNu E b q) :=
    (integrable_const 1).add ((nu_integrable_sq b).mono_measure (cutNu_le hb q))
  obtain ⟨K, h⟩ := hf.exists_lipschitz
  refine ((hi.const_mul (K : ℝ)).add (integrable_const ‖f 0‖)).mono'
    hf.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply]
  have le := h.dist_le_mul z 0
  rw [dist_zero_right] at le
  rw [← dist_zero_right (f z), ← dist_zero_right (f 0)]
  exact (dist_triangle _ (f 0) _).trans (add_le_add
    (le.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖-1)]) K.prop)) le_rfl)

public theorem cutNu_aff (hb : 0 < b) (hq : q ≠ 0) (o : AffineEnd E) :
    (∫ z, aff o z ∂cutNu E b q) = ((q : ℝ)-1)/b * o.2 := by
  have h := cutNu_hits (E := E) hb q
  have he := h.integral_proj (v := o.1) (w := -o.1) h (by simp) (by simp)
    (f := Complex.ofReal) (by fun_prop) (by simp)
  simp only [integral_complex_ofReal, Complex.ofReal_inj, inner_neg_left, integral_neg] at he
  have he' : (∫ z, ⟪o.1, z⟫ ∂cutNu E b q) = 0 := by linarith
  have him : Integrable (fun z => ⟪o.1, z⟫) (cutNu E b q) := by
    rw [show (fun z => ⟪o.1, z⟫) = aff (o.1, 0) by ext; simp [aff]]
    exact cutNu_pl hb (.aff (o.1, 0)) (fun h => (hq h).elim)
  have hq' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq
  have := cutNu_finite (E := E) hb hq
  unfold aff
  rw [integral_add him (integrable_const _), integral_const, he', zero_add, Measure.real,
    cutNu_mass hb hq, ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hq') hb.le),
    smul_eq_mul]

end OAI.NumberTheory.Langlands.Bose
