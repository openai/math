module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Heat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Horizontal shift as analytic function of a doubled angle

On the unit disk, both the norm of the angular weight and its
Lipschitz constant are O((1 + |r|)²) for tilt r, uniformly in the
point of the upper half-plane (`tone_chime`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

open Filter
open scoped Topology Real Complex Classical

variable (s : Setup)

open UpperHalfPlane
open scoped ComplexOrder MatrixGroups ComplexConjugate

def aura (r : ℝ) (z : ℍ) : ℂ :=
  (z.im : ℂ)^2 * (s.f (z+2*r*z.im) * conj (s.f z))

lemma aura_nn (z) : 0 ≤ s.aura 0 z := by
  simp [aura,Complex.mul_conj']
  positivity

private lemma f_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ s.f z := by
  obtain ⟨a,ha,h⟩ := exists_between hz
  have ho := isOpen_lt (continuous_const (y := a)) Complex.continuous_im
  have nh := ho.mem_nhds h
  refine DifferentiableAt.congr_of_eventuallyEq ?_ ((eventually_mem_set.mpr nh).mono fun w hw => (s.qexp (ha.trans hw)).tsum_eq.symm)
  refine (Complex.differentiableOn_tsum_of_summable_norm
    (s.qexp (by simpa : 0 < (a*Complex.I).im)).summable.norm
    (fun _ => by fun_prop) ho ?_).differentiableAt nh
  intro n w hw
  rw [norm_mul,norm_mul (_ * _),Complex.norm_exp,Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (norm_nonneg _)
  simp; gcongr; exact le_of_lt hw

lemma aura_bound : ∃ C, ∀ r z, ‖s.aura r z‖ ≤ C := by
  obtain ⟨B,hB⟩ := s.sup
  refine ⟨B * B, fun r z => ?_⟩
  have hy := z.im_pos
  rw [aura,norm_mul,norm_pow,Complex.norm_of_nonneg hy.le,norm_mul,Complex.norm_conj,sq,mul_mul_mul_comm]
  have hi : (z+2*r*z.im : ℂ).im = z.im := by simp
  gcongr
  · exact (mul_nonneg hy.le (norm_nonneg _)).trans (hB z hy)
  · simpa only [hi] using hB _ (hi.symm ▸ hy : 0 < (z+2*r*z.im : ℂ).im)
  · exact hB _ hy

lemma aura_meas (r) : Measurable (s.aura r) := by
  apply Continuous.measurable
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact ContinuousAt.mul (by fun_prop) (ContinuousAt.mul
    ((s.f_diff (by simpa using z.im_pos)).continuousAt.comp (by fun_prop))
    ((s.f_diff z.im_pos).continuousAt.comp continuous_coe.continuousAt).star)

/-! ## Slashed form -/

variable (g : SL(2,ℤ))

def foot (z : ℂ) : ℂ := g 1 0 * z + g 1 1
def carry (z : ℂ) : ℂ := (g 0 0 * z + g 0 1) / foot g z

def bank (z : ℂ) : ℂ := s.f (carry g z) / foot g z ^ 2

private lemma castAct (z : ℍ) : ↑(g • z) = carry g z := by
  simpa [carry,foot] using coe_specialLinearGroup_apply g z

lemma foot_ne (z : ℍ) : foot g z ≠ 0 := by
  rw [foot,← ModularGroup.denom_apply]
  exact denom_ne_zero _ _

private lemma rise (z : ℍ) : (g • z).im = z.im / Complex.normSq (foot g z) := by
  rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply]
  rfl

private lemma bank_bound : ∃ C ≥ (0:ℝ), ∀ g z, 0 < Complex.im z → z.im * ‖s.bank g z‖ ≤ C := by
  obtain ⟨C,h⟩ := s.sup
  refine ⟨max C 0,le_max_right ..,fun g z hz => ?_⟩
  lift z to ℍ using hz
  apply le_trans _ (le_max_left ..)
  rw [bank, ← castAct,norm_div,norm_pow,← Complex.normSq_eq_norm_sq, mul_div_left_comm,
      coe_im,← rise,mul_comm]
  exact h _ (g • z).im_pos

private lemma bank_diff {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ (s.bank g) z := by
  lift z to ℍ using hz
  have h := foot_ne g z
  have df : DifferentiableAt ℂ (foot g) z := by unfold foot; fun_prop
  have hw : 0 < (carry g z).im := by rw [← castAct]; exact (g • z).im_pos
  exact ((s.f_diff hw).comp _ ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => _ * z + _) _).div df h)).div
    (df.pow _) (pow_ne_zero _ h)

private lemma foot_mul (h : SL(2,ℤ)) (z : ℍ) :
    foot (g*h) z = foot g (h • z : ℍ) * foot h z := by
  rw [castAct, carry, foot, foot]
  have := foot_ne h z
  field_simp
  simp [Matrix.mul_apply,Fin.sum_univ_two,foot]
  ring

private lemma bank_stable (h : SL(2,ℤ)) (hc : (s.N : ℤ) ∣ g 1 0)
    {z : ℂ} (hz : 0 < z.im) :
    s.bank (g*h) z = s.bank h z := by
  lift z to ℍ using hz
  have det := g.property
  rw [Matrix.det_fin_two] at det
  have H : s.f ↑(g • h • z) = foot g (h • z : ℍ)^2 * s.f ↑(h • z) :=
    (s.slash det hc (h • z).im_pos (castAct _ _)).2
  rw [bank,bank,← castAct,← castAct,mul_smul,H,foot_mul,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (foot_ne _ _))

/-! ## Tone and its uniform Lipschitz estimate -/

variable (r : ℝ)

def handle (u : ℂ) : ℂ := 1 + Complex.I * r * (u-1)

def leanTo (z : ℍ) (u : ℂ) : ℂ := z + 2*r*z.im*u / handle r u

def tone (z : ℍ) (u : ℂ) : ℂ :=
  z.im * s.bank g (leanTo r z u) / handle r u ^ 2 *
    (z.im * conj (s.bank g z))

private def rim := (8*(1+|r|)^2)⁻¹
private lemma rim_pos : 0 < rim r := by unfold rim; positivity

variable {r} {u : ℂ}

private lemma reaches (hu : ‖u‖ ≤ 1 + rim r) :
    1/2 ≤ Complex.normSq (handle r u) + 2*r*(u*conj (handle r u)).im := by
  have h₁ : rim r ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [abs_nonneg r])
  have e : rim r * (8*(1+|r|)^2) = 1 := inv_mul_cancel₀ (by positivity)
  have k : ‖u‖^2-1 ≤ 3*rim r := by nlinarith [rim_pos r,norm_nonneg u]
  have : 1/2 ≤ 1 - (‖u‖^2-1)*r^2 := by
    grw [k, show r^2 ≤ (1+|r|)^2 by nlinarith [sq_abs r, abs_nonneg r]]
    · linarith
    · exact mul_nonneg (by norm_num) (rim_pos r).le
  apply this.trans_eq
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,handle]
  ring

private lemma handle_ne (hu : ‖u‖ ≤ 1 + rim r) : handle r u ≠ 0 := by
  intro h; have := reaches hu
  norm_num [h] at this

private lemma leans (z : ℍ) (hu : ‖u‖ ≤ 1 + rim r) :
    z.im / ‖handle r u‖^2 ≤ 2 * (leanTo r z u).im := by
  rw [← Complex.normSq_eq_norm_sq,leanTo,Complex.add_im,coe_im,Complex.div_im]
  have := Complex.normSq_pos.mpr (handle_ne hu)
  field_simp
  have h := reaches hu
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.conj_re, Complex.conj_im] at h ⊢
  linear_combination 2 * z.im * h

private lemma lean_pos (z : ℍ) (hu : ‖u‖ ≤ 1 + rim r) : 0 < (leanTo r z u).im := by
  have := norm_pos_iff.mpr (handle_ne hu)
  have := z.im_pos
  linarith [leans z hu, show 0 < z.im / ‖handle r u‖^2 by positivity]

private lemma tone_diff (z : ℍ) (hu : ‖u‖ ≤ 1 + rim r) :
    DifferentiableAt ℂ (s.tone g r z) u := by
  have := handle_ne hu
  have dh : DifferentiableAt ℂ (handle r) u := by unfold handle; fun_prop
  have dl : DifferentiableAt ℂ (leanTo r z) u := by unfold leanTo; fun_prop
  exact (((differentiableAt_const _).mul
    ((s.bank_diff g (lean_pos z hu)).comp u dl)).div
    (dh.pow _) (pow_ne_zero _ this)).mul (differentiableAt_const _)

private lemma within (r) (hu : ‖u‖ ≤ 1) : ‖u‖ ≤ 1 + rim r :=
  hu.trans (le_add_of_nonneg_right (rim_pos r).le)

lemma tone_stable (h : SL(2,ℤ)) (hc : (s.N : ℤ) ∣ g 1 0) (r z)
    (hu : ‖u‖ ≤ 1) : s.tone (g*h) r z u = s.tone h r z u := by
  rw [tone,tone,s.bank_stable _ _ hc (lean_pos z (within _ hu)),
    s.bank_stable _ _ hc z.im_pos]

private lemma tone_bulk : ∃ B ≥ (0:ℝ), ∀ g r z u, ‖u‖ ≤ 1 + rim r →
    ‖s.tone g r z u‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := s.bank_bound
  refine ⟨2*C*C,by positivity,fun g r z u hu => ?_⟩
  simp only [tone,norm_mul,norm_div,norm_pow,Complex.norm_of_nonneg z.im_pos.le,Complex.norm_conj]
  apply mul_le_mul _ (h _ _ z.im_pos) (mul_nonneg z.im_pos.le (norm_nonneg _)) (by positivity)
  rw [mul_div_right_comm]
  grw [leans _ hu, mul_assoc,h _ _ (lean_pos z hu)]

structure Chime (f : ℂ → ℂ) (C : ℝ) : Prop where
  bulk : ∀ u, ‖u‖ ≤ 1 → ‖f u‖ ≤ C
  swing : ∀ u v, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖f u - f v‖ ≤ C * ‖u-v‖

lemma tone_chime : ∃ C ≥ (0:ℝ), ∀ g r z, Chime (s.tone g r z) (C * (1 + |r|)^2) := by
  obtain ⟨B,hB,h⟩ := s.tone_bulk
  refine ⟨8 * B,by positivity,fun g r z => ⟨fun u hu =>
    (h _ _ _ _ (within _ hu)).trans ?_, fun u v hu hv => ?_⟩⟩
  · exact (show B ≤ 8 * B by linarith).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by simp)))
  refine (convex_closedBall 0 1).norm_image_sub_le_of_norm_deriv_le
    (fun _ hw => s.tone_diff _ _ (within _ (by simpa using hw))) ?_ (by simpa) (by simpa)
  intro w hw
  have le (x) (hx : x ∈ Metric.closedBall w (rim r)) : ‖x‖ ≤ 1 + rim r := by
    simp only [Metric.mem_closedBall,dist_zero_right] at hw hx
    linarith [norm_sub_norm_le x w, dist_eq_norm x w]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (rim_pos r)
    (DifferentiableOn.diffContOnCl_ball
      (fun x hx => (s.tone_diff _ _ (le x hx)).differentiableWithinAt) le_rfl)
    (fun x hx => h _ _ _ x (le x hx.le))).trans_eq ?_
  rw [rim, div_inv_eq_mul]
  ring

/-! ## Evaluating at a modular angle -/

def spark (x : ℂ) : ℂ := x / conj x

lemma spark_le (x) : ‖spark x‖ ≤ 1 := by
  rw [spark,norm_div,Complex.norm_conj]
  exact div_self_le_one _

lemma spark_scale {a : ℝ} (ha : a ≠ 0) (x : ℂ) : spark (a*x) = spark x := by
  rw [spark,map_mul,Complex.conj_ofReal,mul_div_mul_left _ _ (by exact_mod_cast ha)]
  rfl

private lemma carry_gap {w : ℂ} (hw : foot g w ≠ 0) (z : ℍ) :
    carry g w - carry g z = (w-z)/(foot g w * foot g z) := by
  have det := g.property
  rw [Matrix.det_fin_two] at det
  have e := congrArg (Int.cast : ℤ → ℂ) det
  push_cast at e
  have := foot_ne g z
  unfold carry
  field_simp
  unfold foot
  linear_combination (w - (z : ℂ)) * e

private lemma reflection (z : ℍ) :
    Complex.I * (foot g z - conj (foot g z)) = -(2*z.im)*(g 1 0) := by
  apply Complex.ext <;> simp [foot]
  ring

lemma tone_spark (r : ℝ) (z : ℍ) :
    s.tone g r z (spark (foot g z)) = s.aura r (g • z) := by
  let u := spark (foot g z)
  have hn := foot_ne g z
  have hc : conj (foot g z) ≠ 0 := by simpa
  have hd := handle_ne (within r (spark_le (foot g z)))
  change handle r u ≠ 0 at hd
  have hf : foot g (leanTo r z u) = foot g z / handle r u := by
    rw [leanTo,foot,mul_add,add_right_comm,← foot]
    field_simp
    rw [handle]
    simp only [u,spark]
    field_simp
    linear_combination (r : ℂ) * reflection g z
  have rise' : ((g • z).im : ℂ) = z.im / (foot g z * conj (foot g z)) := by
    rw [rise,Complex.ofReal_div,Complex.mul_conj]
  have act : carry g (leanTo r z u) = ↑(g • z) + 2*r*(g • z).im := by
    rw [← sub_eq_iff_eq_add',castAct,carry_gap g (by rw [hf]; exact div_ne_zero hn hd),hf,rise']
    rw [leanTo,add_sub_cancel_left]
    field_simp
    simp only [u,spark]
    field_simp
  change s.tone g r z u = _
  rw [tone,aura,bank,bank,hf,act,← castAct,map_div₀,map_pow,rise']
  field_simp

lemma tone_zero (z : ℍ) (u) : s.tone g 0 z u = s.aura 0 (g • z) := by
  rw [← s.tone_spark]
  simp [tone,leanTo,handle]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
