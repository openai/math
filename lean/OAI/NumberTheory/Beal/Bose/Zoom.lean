module

public import OAI.NumberTheory.Beal.Bose.Branch
public import OAI.NumberTheory.Beal.Bose.Measure
import OAI.NumberTheory.Beal.Bose.Weak

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] (L : LocalModel B p) (I : Sector)

private def F (x : ℝ) := L.pot I x 1

private theorem convex_pot {s : ℝ} (hs : 0 < s) :
    ConvexOn ℝ Set.univ (fun x => L.pot I x s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  exact pot_convex L I x y hs ⟨hb, by linarith⟩

private theorem regular : Radial (F L I) := by
  unfold F
  refine radial_of_convex (fun _ hx => pot_of_nonpos L I hx one_pos)
    (convex_pot L I one_pos) ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  simp only [smul_eq_mul]
  linarith [pot_curvature L I x y one_pos ⟨hb, by linarith⟩]

omit [Costs] in
private theorem μ_eq : L.μ I = BoseDist.zoom (F L I) := L.μ_def I

theorem boseLaws : L.BoseLaws where
  toQueryLaws := queryLaws L
  μ_le_logHaar I b := by
    rw [μ_eq]; exact (regular L I).zoom_le b
  μ_Ici_lt_top I b _ hr := by
    rw [μ_eq]; exact (regular L I).zoom_tail b hr
  μ_mul I b _ ht := by
    rw [μ_eq]; exact Radial.zoom_mul _ b ht
  μ_split {I J K} h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_add (regular L J) (regular L K)
      (fun x => angular_pot L x one_pos h) b
  μ_partition {I} _ h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_sum (regular L) (fun x => partition_pot L h x one_pos) b
  integrable_hinge I b h _ hs := by
    rw [μ_eq]; exact (regular L I).integrable_hinge h b hs
  cap_ask I a h {s b} hb hs := by
    have hp := div_pos hs hb
    rw [cap_ask_eq L I a h hp, μ_eq, (regular L I).integral_hinge h hb hs,
      F, ← pot_scale L I _ one_pos hp, mul_one, mul_div_cancel₀ _ hp.ne']
  cap_ask_le I a h _ hs := by
    rw [cap_ask_eq L I a h hs]
    exact Asymptotic.const_le.mpr (pot_le L I h hs)
  ask_seed I h b _ _ _ _ _ emb hs := ask_seed L I emb h b hs

private def shape (b x : ℝ) := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹

private theorem shape_c1 {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ConvexOn ℝ Set.univ (shape L I b) ∧
    HasDerivAt (shape L I b) (deriv (F L I) (b*x) - L.pot I 1 b⁻¹) x := by
  unfold shape
  constructor
  · refine (convex_pot L I (inv_pos.mpr hb)).sub
      (g := fun y => y * L.pot I 1 b⁻¹) ⟨convex_univ, ?_⟩
    intros
    simp only [smul_eq_mul]
    apply le_of_eq; ring
  · apply HasDerivAt.fun_sub
    · have e (y) : L.pot I y b⁻¹ = (F L I) (b*y) / b := by
        have h := pot_scale L I y (inv_pos.mpr hb) hb
        rw [mul_inv_cancel₀ hb.ne'] at h
        rw [F, h, mul_div_cancel_left₀ _ hb.ne']
      simp_rw [e]
      simpa [hb.ne'] using!
        (((regular L I).diff _).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul b)).div_const b
    · simpa using! (hasDerivAt_id' x).mul_const (L.pot I 1 b⁻¹)

variable {Z : Type} {l : Filter Z} {b : Z → ℝ} (M : Z → LocalModel B p)

private theorem tends_shape (hb : Tendsto b l atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => shape (M i) I (b i) x) l (𝓝 (I.mass * (x * log x))) := by
  have hlim := (tendsto_inv_atTop_zero.comp hb).const_mul (2 * (1+x))
  rw [mul_zero] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  have hs := inv_pos.mpr hi
  have ht := mul_pos hx hs
  have up := ratio_bound (M i) I hx ht hs
  have lo := ratio_bound (M i) I hx hs ht
  have e := pot_scale (M i) I 1 hs hx
  rw [mul_one] at e
  rw [e, log_mul hx.ne' hs.ne'] at up lo
  simp only [shape, Function.comp_apply, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tends_d (hb : Tendsto b l atTop) (y : ℝ) :
    Tendsto (fun i => deriv (F (M i) I) (b i * exp y) - (M i).pot I 1 (b i)⁻¹) l
      (𝓝 (I.mass * (y + 1))) := by
  have hd : HasDerivAt (fun x => I.mass * (x * log x)) (I.mass * (y+1)) (exp y) := by
    simpa [(exp_pos y).ne'] using!
      ((hasDerivAt_id' _).mul (hasDerivAt_log (exp_pos y).ne')).const_mul I.mass
  refine deriv_limit (f := fun i => shape (M i) I (b i)) ?_ hd ?_ tendsto_const_nhds
    (tends_shape I M hb (exp_pos y))
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi using shape_c1 (M i) I hi _
  · filter_upwards [lt_mem_nhds (exp_pos y)] with x hx using tends_shape I M hb hx

open Radial

private theorem tends_log (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂ν (F (M i) I) (b i)) l
      (𝓝 (I.mass * ∫ x, f x)) := by
  let c := ENNReal.ofReal I.mass
  have hc : c.toReal = I.mass := ENNReal.toReal_ofReal I.mass_pos.le
  rw [← hc, ← smul_eq_mul, ← integral_smul_measure]
  have pos := hb.eventually (eventually_gt_atTop 0)
  refine weak_of_Ioc (pos.mono fun i hi => (regular (M i) I).ν_le hi) ?_ ?_ hf
  · intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left bot_le
      (by simpa [c] using ENNReal.ofReal_le_ofReal I.mass_le_one)
  · intro x y hxy
    rw [Measure.real, Measure.smul_apply, smul_eq_mul, volume_Ioc, ENNReal.toReal_mul, hc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
    have h := (tends_d I M hb y).sub (tends_d I M hb x)
    rw [← mul_sub, add_sub_add_right_eq_sub] at h
    apply h.congr'
    filter_upwards [pos] with i hi
    rw [sub_sub_sub_cancel_right, (regular (M i) I).ν_real hi hxy.le]

theorem tends_μ (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ x, f x ∂(M i).μ I (b i)) l
      (𝓝 (I.mass * ∫ x, f x ∂logHaar)) := by
  rw [negExp_eq, negExp_me.integrable_map_iff] at hf
  rw [negExp_eq, negExp_me.integral_map]
  apply (tends_log I M hb hf).congr'
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  rw [μ_eq, (regular (M i) I).zoom_eq hi, negExp_me.integral_map]
  rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
