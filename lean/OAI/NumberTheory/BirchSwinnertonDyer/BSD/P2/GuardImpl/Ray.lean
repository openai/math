module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Guard.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Estimates on a single ray in an archimedean chart. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Real
open scoped ENNReal

namespace BSD.P2.GuardImpl

open Guard Rx

variable {F : Level} {P Q : Rx} {p q : Profile} {g : F.G}
variable {a b c z T U S Y K C : ℝ}

/-- A nonnegative bound for the integral on the ray with orientation g. -/
def RayBound (g : F.G) (P : Rx) (z C : ℝ) : Prop :=
  0 ≤ C ∧ (∫⁻ t, ray g P z t) ≤ ENNReal.ofReal C

lemma RayBound.mono (h : RayBound g P z T) (le : T ≤ U) : RayBound g P z U :=
  ⟨h.1.trans le, h.2.trans (ENNReal.ofReal_le_ofReal le)⟩

lemma RayBound.add (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (h : RayBound g P z T) (h' : RayBound g Q z U) :
    RayBound g (P+Q) z (T+U) := by
  refine ⟨add_nonneg h.1 h'.1, ?_⟩
  simp only [ray_add g hp hq, lintegral_add_left (measurable_ray g z),
    ENNReal.ofReal_add h.1 h'.1]
  exact add_le_add h.2 h'.2

lemma rayBound_of_real {f : ℝ → ℝ} (hi : Integrable f) (hf : ∀ t, 0 ≤ f t)
    (h : ∀ t, 0 < P.seam.down F ⟨t,g⟩ → P.seam.down F ⟨t,g⟩ ≤ f t * |exp (-t) - z|) :
    RayBound g P z (∫ t, f t) := by
  refine ⟨integral_nonneg hf, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf)]
  apply lintegral_mono
  intro t
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.ofReal_mul (hf t)]
  apply ENNReal.ofReal_le_ofReal
  by_cases ht : 0 < P.seam.down F ⟨t,g⟩
  · exact h t ht
  exact (not_lt.mp ht).trans (mul_nonneg (hf t) (abs_nonneg _))

private def box (a b C : ℝ) : ℝ → ℝ :=
  (Icc a b).indicator fun _ => C

private lemma box_integrable : Integrable (box a b C) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

private lemma box_nonneg (hC : 0 ≤ C) : ∀ t, 0 ≤ box a b C t :=
  indicator_nonneg fun _ _ => hC

private lemma box_integral (hab : a ≤ b) : (∫ t, box a b C t) = C * (b-a) := by
  rw [box, integral_indicator measurableSet_Icc, setIntegral_const,
    volume_real_Icc, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]

lemma rayBound_box (hab : a ≤ b) (hC : 0 ≤ C)
    (hs : ∀ x, 0 < P.seam x → x.t ∈ Icc a b)
    (hh : ∀ x, 0 < P.seam x → P.seam x ≤ C * |exp (-x.t) - z|) :
    RayBound g P z (C * (b-a)) := by
  rw [← box_integral hab]
  apply rayBound_of_real box_integrable (box_nonneg hC)
  intro t ht
  have h : t ∈ Icc a b := hs (F.liftTime ⟨t,g⟩) ht
  rw [box, indicator_of_mem h]
  exact hh (F.liftTime ⟨t,g⟩) ht

private lemma raw_le {x : TimeAxis} (h : x.R * p x ≤ Y) : p x ≤ Y * exp (-x.t) := by
  rwa [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]

lemma rayBound_neg (hab : a ≤ b) (hY : 0 ≤ Y)
    (hs : ∀ x, 0 < P.seam x → x.t ∈ Icc a b)
    (hy : ∀ x : TimeAxis, x.R * P.seam x ≤ Y) (hz : z ≤ 0) :
    RayBound g P z (Y * (b-a)) :=
  rayBound_box hab hY hs fun x _ => (raw_le (hy x)).trans
    (mul_le_mul_of_nonneg_left
      ((show exp (-x.t) ≤ exp (-x.t) - z by linarith).trans (le_abs_self _)) hY)

/-! ### Weighted integral test -/

def yArea (p : Profile) (g : F.G) : ℝ :=
  ∫ t, exp t * p.down F ⟨t,g⟩

lemma yArea_nonneg (hp : 0 ≤ p) : 0 ≤ yArea p g :=
  integral_nonneg fun t => mul_nonneg (exp_pos t).le (hp (F.liftTime ⟨t,g⟩))

lemma yArea_le (hab : a ≤ b) (hY : 0 ≤ Y)
    (hs : ∀ x, 0 < p x → x.t ∈ Icc a b)
    (hy : ∀ x : TimeAxis, x.R * p x ≤ Y) : yArea p g ≤ Y * (b-a) := by
  rw [yArea, ← box_integral hab]
  apply integral_mono (p.integrable_R_down_slice F g) box_integrable
  intro t
  by_cases ht : 0 < p.down F ⟨t,g⟩
  · have h : t ∈ Icc a b := hs (F.liftTime ⟨t,g⟩) ht
    rw [box, indicator_of_mem h]
    exact hy (F.liftTime ⟨t,g⟩)
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos t).le (not_lt.mp ht)).trans
      (box_nonneg hY _)

lemma area_denom_pos (hT : b < T) : 0 < 1 - exp (b-T) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr hT))

lemma rayBound_yArea (hT : b < T) (hp : 0 ≤ P.seam)
    (hs : ∀ x, 0 < P.seam x → x.t ≤ b)
    (hz : z ≤ exp (-T)) :
    RayBound g P z (yArea P.seam g / (1 - exp (b-T))) := by
  have hD := area_denom_pos hT
  rw [yArea, ← integral_div]
  apply rayBound_of_real ((P.seam.integrable_R_down_slice F g).div_const _)
    (fun t => div_nonneg (mul_nonneg (exp_pos t).le (hp (F.liftTime ⟨t,g⟩))) hD.le)
  intro t ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hD, mul_comm (exp t), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ht.le
  have ht' : t ≤ b := hs (F.liftTime ⟨t,g⟩) ht
  calc
    _ ≤ 1 - exp t * z := by
      gcongr
      rw [sub_eq_add_neg b T, exp_add]
      exact mul_le_mul_of_nonneg_left hz (exp_pos _).le |>.trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ht') (exp_pos _).le)
    _ = exp t * (exp (-t) - z) := by
      rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le

/-! ### Lipschitz estimate -/

private lemma lip_kernel (t c : ℝ) :
    |t-c| ≤ exp ((t+c)/2) * |exp (-t) - exp (-c)| := by
  rw [← abs_of_pos (exp_pos ((t+c)/2)), ← abs_mul, mul_sub, ← exp_add, ← exp_add,
    show (t+c)/2 + -t = -((t-c)/2) by ring, show (t+c)/2 + -c = (t-c)/2 by ring,
    abs_sub_comm (exp _) _]
  have := self_le_sinh_iff.mpr (abs_nonneg ((t-c)/2))
  rw [← abs_sinh, sinh_eq, abs_div, abs_div] at this
  exact (div_le_div_iff_of_pos_right (show (0:ℝ) < |2| by norm_num)).mp this

/-- Lipschitz estimate with a vanishing center on the ray. Can also be used
for the second (negative) ray, with center equal to the right endpoint of
the support. -/
lemma rayBound_lip (hK : 0 ≤ K) (hc : c ≤ b)
    (hs : ∀ x, 0 < P.seam x → x.t ≤ b)
    (hk : ∀ t, P.seam.down F ⟨t,g⟩ ≤ K * |t-c|)
    (hz : ∀ t, t ≤ b → |exp (-t) - exp (-c)| ≤ |exp (-t) - z|) :
    RayBound g P z (exp b * (2*K)) := by
  let f := (Iic b).indicator fun t => (K * exp (1/2*b)) * exp (1/2*t)
  have hi : Integrable f := (integrable_indicator_iff measurableSet_Iic).mpr
    ((integrableOn_exp_mul_Iic (show (0:ℝ) < 1/2 by norm_num) b).const_mul _)
  have hI : (∫ t, f t) = exp b * (2*K) := by
    dsimp [f]
    rw [integral_indicator measurableSet_Iic, integral_const_mul,
      integral_exp_mul_Iic (by norm_num)]
    have hb : exp b = exp (1/2*b) * exp (1/2*b) := by rw [← exp_add]; congr 1; ring
    rw [hb]
    ring
  rw [← hI]
  apply rayBound_of_real hi (indicator_nonneg fun _ _ => by positivity)
  intro t ht
  have ht' : t ∈ Iic b := hs (F.liftTime ⟨t,g⟩) ht
  dsimp [f]
  rw [indicator_of_mem ht', mul_assoc K, ← exp_add, mul_assoc]
  apply (hk t).trans
  apply mul_le_mul_of_nonneg_left _ hK
  exact (lip_kernel t c).trans (mul_le_mul (exp_le_exp.mpr (by linarith))
    (hz t ht') (abs_nonneg _) (exp_pos _).le)

/-! ### Logarithmic estimate for a gapped ray -/

variable {δ d : ℝ}

private def tail (d S : ℝ) : ℝ → ℝ :=
  (Icc d (d+S)).indicator fun u => u⁻¹

private lemma tail_nonneg (hd : 0 < d) (u) : 0 ≤ tail d S u :=
  indicator_nonneg (fun _ h => inv_nonneg.mpr (hd.le.trans h.1)) u

private lemma tail_integrable (hd : 0 < d) : Integrable (tail d S) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    ((continuousOn_id.inv₀ (fun _ h => (hd.trans_le h.1).ne')).integrableOn_Icc)

private lemma tail_integral (hd : 0 < d) (hS : 0 ≤ S) :
    (∫ t, tail d S t) = log (1 + S/d) := by
  have hle : d ≤ d+S := le_add_of_nonneg_right hS
  rw [tail, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, integral_inv, add_div, div_self hd.ne']
  rw [uIcc_of_le hle]
  exact fun h => (not_le.mpr hd) h.1

private lemma tail_pair (hd : 0 < d) {u v : ℝ}
    (h : |u-v| ∈ Icc d (d+S)) :
    |u-v|⁻¹ ≤ tail d S (u-v) + tail d S (v-u) := by
  rcases le_total u v with huv|huv
  · apply le_add_of_nonneg_of_le (tail_nonneg hd _)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)] at h ⊢
    rw [tail, indicator_of_mem h]
  · apply le_add_of_le_of_nonneg _ (tail_nonneg hd _)
    rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h ⊢
    rw [tail, indicator_of_mem h]

private lemma gap_kernel {t c : ℝ} (h : 0 < |t-c|) :
    exp (-t) ≤ (1 + |t-c|⁻¹) * |exp (-t) - exp (-c)| := by
  rw [add_mul, one_mul]
  have aux {u v : ℝ} (huv : u ≤ v) (hh : 0 < |u-v|) :
      exp (-v) ≤ |u-v|⁻¹ * |exp (-u) - exp (-v)| := by
    rw [le_inv_mul_iff₀ hh]
    apply le_trans _ (le_abs_self _)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv), le_sub_iff_add_le,
      ← add_one_mul]
    calc
      _ ≤ exp (v-u) * exp (-v) :=
        mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  rcases le_total t c with ht|ht
  · exact sub_le_iff_le_add.mp ((le_abs_self _)) |>.trans
      (add_le_add le_rfl (aux ht h))
  · apply le_add_of_nonneg_of_le (abs_nonneg _)
    rw [abs_sub_comm (exp _) _, abs_sub_comm t c]
    exact aux ht (by rwa [abs_sub_comm])

lemma rayBound_gap (hab : a ≤ b) (hY : 0 ≤ Y)
    (hs : ∀ x, 0 < P.seam x → x.t ∈ Icc a b)
    (hy : ∀ x : TimeAxis, x.R * P.seam x ≤ Y)
    (hδ : 0 < δ) (hc : c ∈ Icc a b)
    (hg : ∀ t, 0 < P.seam.down F ⟨t,g⟩ → δ/2 ≤ |t-c|) :
    RayBound g P (exp (-c)) (Y * (b-a + 2*log (1 + 2*(b-a)/δ))) := by
  have hd : 0 < δ/2 := by positivity
  let T := tail (δ/2) (b-a)
  have hi : Integrable T := tail_integrable hd
  let f (t : ℝ) := Y * (box a b 1 t + (T (t-c) + T (c-t)))
  have hh : Integrable (fun t => T (t-c) + T (c-t)) :=
    (hi.comp_sub_right c).add (hi.comp_sub_left c)
  have hfi : Integrable f := (box_integrable.add hh).const_mul Y
  have hf (t) : 0 ≤ f t :=
    mul_nonneg hY (add_nonneg (box_nonneg zero_le_one _)
      (add_nonneg (tail_nonneg hd _) (tail_nonneg hd _)))
  have hI : (∫ t, f t) = Y * (b-a + 2*log (1 + 2*(b-a)/δ)) := by
    unfold f
    rw [integral_const_mul, integral_add box_integrable hh,
      integral_add (hi.comp_sub_right c) (hi.comp_sub_left c),
      integral_sub_right_eq_self, integral_sub_left_eq_self, box_integral hab,
      tail_integral hd (sub_nonneg.mpr hab),
      show (b-a)/(δ/2) = 2*(b-a)/δ by ring]
    ring
  rw [← hI]
  apply rayBound_of_real hfi hf
  intro t ht
  have ht' : t ∈ Icc a b := hs (F.liftTime ⟨t,g⟩) ht
  have hl : |t-c| ∈ Icc (δ/2) (δ/2 + (b-a)) :=
    ⟨hg t ht, abs_le.mpr ⟨by linarith [ht'.1,hc.2], by linarith [ht'.2,hc.1]⟩⟩
  apply (raw_le (hy (F.liftTime ⟨t,g⟩))).trans
  unfold f
  rw [box, indicator_of_mem ht', mul_assoc]
  exact mul_le_mul_of_nonneg_left ((gap_kernel (hd.trans_le hl.1)).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (tail_pair hd hl)) (abs_nonneg _))) hY

/-! ### Widely spaced seams with a raw thickness bound -/

lemma exp_late {t : ℝ} (ht : b+2 ≤ t) : exp (-t) ≤ exp (-b)/4 := by
  have h2 : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add, show (4:ℝ) = (1+1)*(1+1) by norm_num]
    exact mul_self_le_mul_self (by norm_num) (add_one_le_exp 1)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  apply (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith

private lemma early_raw (hz : |z| = exp (-b)/2) (hC : 0 ≤ C)
    {t : ℝ} (ht : t ≤ b ∨ b+2 ≤ t) :
    C ≤ C*exp b*4 * |exp (-t) - z| := by
  have he : C = C*exp b*4 * (exp (-b)/4) := by
    rw [exp_neg]
    field_simp
  nth_rw 1 [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (abs_abs_sub_abs_le_abs_sub ..)
  rw [hz, abs_of_pos (exp_pos _)]
  rcases ht with ht|ht
  · apply le_trans _ (le_abs_self _)
    linarith [exp_le_exp.mpr (neg_le_neg ht), exp_pos (-b)]
  · apply le_trans _ (neg_le_abs _)
    linarith [exp_late ht]

lemma rayBound_early (hp : 0 ≤ p) (hq : 0 ≤ q) (hS : 0 ≤ S) (hd : b+2 ≤ d)
    (hC : 0 ≤ C) (hcp : ∀ x, p x ≤ C) (hcq : ∀ x, q x ≤ C)
    (hsp : ∀ x, 0 < p x → x.t ∈ Icc (b-S) b)
    (hsq : ∀ x, 0 < q x → x.t ∈ Icc d (d+S))
    (hz : |z| = exp (-b)/2) :
    RayBound g (ofSeam p + ofSeam q) z (exp b * C * (8*S)) := by
  rw [show exp b * C * (8*S) =
    C*exp b*4 * (b - (b-S)) + C*exp b*4 * (d+S - d) by ring]
  apply RayBound.add ((ofSeam_nonneg _).mpr hp) ((ofSeam_nonneg _).mpr hq)
  · exact rayBound_box (by linarith) (by positivity) hsp fun x h =>
      (hcp x).trans (early_raw hz hC (.inl (hsp x h).2))
  · exact rayBound_box (by linarith) (by positivity) hsq fun x h =>
      (hcq x).trans (early_raw hz hC (.inr (hd.trans (hsq x h).1)))

end BSD.P2.GuardImpl

end OAI.NumberTheory.BirchSwinnertonDyer
