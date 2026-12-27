module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Regular
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Digamma
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The horizontal bound for shifting contours
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open scoped Real

def box (c : ℝ) : Set ℂ := {w | w.re ∈ Icc (1-c) c}

variable {V Q : ℂ → ℂ} {B c : ℝ} {w : ℂ}

lemma mem_box : w ∈ box c ↔ |w.re - 1/2| ≤ c - 1/2 := by
  rw [abs_le]
  change 1-c ≤ w.re ∧ w.re ≤ c ↔ _
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- V is rapidly decreasing; its quotient Q by Xi holomorphic
in the required vertical strip thanks to jet cancellation. -/
structure Factors (V : ℂ → ℂ) (B : ℝ) (Q : ℂ → ℂ) : Prop where
  reflect (z : ℂ) : Q (1-z) = Q z
  rapid {c : ℝ} (hc : c - 1/2 < min B 1) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ w ∈ box c, (1 + ‖w‖)^k * ‖V w‖ ≤ M
  analytic {c : ℝ} (hc : c - 1/2 < min B 1) : AnalyticOnNhd ℂ Q (box c)
  eq {c : ℝ} (hc : c - 1/2 < min B 1) : ∀ w ∈ box c, V w = Q w * Xi w

def ExpBound (c : ℝ) (f : ℂ → ℂ) :=
  ∃ A b : ℝ, 0 ≤ A ∧ ∀ w ∈ box c, ‖f w‖ ≤ A * Real.exp (b * |w.im|)

namespace ExpBound

variable {f g : ℂ → ℂ}

lemma bounded {A : ℝ} (h : ∀ w ∈ box c, ‖f w‖ ≤ A) : ExpBound c f :=
  ⟨|A|, 0, abs_nonneg _, fun w hw => by simpa using (h w hw).trans (le_abs_self A)⟩

lemma const (z : ℂ) : ExpBound c (fun _ => z) :=
  bounded (A := ‖z‖) fun _ _ => le_rfl

lemma mul (hf : ExpBound c f) (hg : ExpBound c g) : ExpBound c (fun w => f w * g w) := by
  obtain ⟨A, b, hA, hf⟩ := hf
  obtain ⟨D, e, hD, hg⟩ := hg
  refine ⟨A*D, b+e, by positivity, fun w hw => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm A D]
  exact mul_le_mul (hf w hw) (hg w hw) (norm_nonneg _) (by positivity)

lemma add (hf : ExpBound c f) (hg : ExpBound c g) : ExpBound c (fun w => f w + g w) := by
  obtain ⟨A, b, hA, hf⟩ := hf
  obtain ⟨D, e, hD, hg⟩ := hg
  refine ⟨A+D, max b e, by positivity, fun w hw => ?_⟩
  apply (norm_add_le ..).trans
  apply (add_le_add (hf w hw) (hg w hw)).trans
  rw [add_mul]
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

lemma sub (hf : ExpBound c f) (hg : ExpBound c g) : ExpBound c (fun w => f w - g w) := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

lemma id : ExpBound c (fun w => w) := by
  refine ⟨|c|+1, 1, by positivity, fun w hw => ?_⟩
  have hr : |w.re| ≤ |c| :=
    (abs_le.mpr ⟨by linarith [hw.1], hw.2⟩).trans (le_abs_self c)
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [one_mul]
  grw [← Real.add_one_le_exp]
  nlinarith [abs_nonneg c, abs_nonneg w.im]

end ExpBound

open Metric

/-- Polynomial bound for (w−1)ζ quotient: V/reg extends holomorphically
as Q times arch2. Apply finite Blaschke + Harnack with denominator reg,
numerator V, anchor c+iT. -/
lemma Factors.polynomial (h : Factors V B Q) (hc : c - 1/2 < min B 1) (hc' : 1 < c) :
    ∃ A k : ℝ, 0 < A ∧ 0 ≤ k ∧
      ∀ w ∈ box c, ‖Q w * arch2 w‖ ≤ A * (1 + |w.im|) ^ k := by
  obtain ⟨R, hdR, hR⟩ := exists_between hc
  obtain ⟨r, hdr, hr⟩ := exists_between hdR
  have hR1 := (lt_min_iff.mp hR).2
  have hwide : 1/2 + R - 1/2 < min B 1 := by linarith
  obtain ⟨M, hM, H⟩ := h.rapid hwide 0
  simp only [pow_zero, one_mul] at H
  obtain ⟨δ, hδ, L⟩ := reg_lower hc'
  let k := ((r + (c - 1/2)) / (r - (c - 1/2)))^2
  have : 0 ≤ k := sq_nonneg _
  refine ⟨((M+81)/δ)^k, 3*k, by positivity, by positivity, fun w hw => ?_⟩
  let p := fun z : ℂ => z + (1/2 + I * w.im)
  have pr (z) : (p z).re = z.re + 1/2 := by simp [p]
  have mem (z) (hz : z ∈ closedBall 0 R) : p z ∈ box (1/2 + R) := by
    rw [mem_box, pr, add_sub_cancel_right]
    exact (abs_re_le_norm z).trans ((mem_closedBall_zero_iff.mp hz).trans (by linarith))
  have lo (z) (hz : z ∈ closedBall 0 R) : -(1/2) ≤ (p z).re :=
    le_trans (by linarith) (mem z hz).1
  have lo' (z) (hz : z ∈ closedBall 0 R) : -1 < (p z).re := by linarith [lo z hz]
  have ap (z) : AnalyticAt ℂ p z := analyticAt_id.add analyticAt_const
  have af : AnalyticOnNhd ℂ (reg ∘ p) (closedBall 0 R) :=
    fun z hz => (reg_an (lo' z hz)).comp (ap z)
  have ag : AnalyticOnNhd ℂ (fun z => Q (p z) * arch2 (p z)) (closedBall 0 R) :=
    fun z hz => ((h.analytic hwide _ (mem z hz)).fun_comp (ap z)).mul
      ((arch2_an (lo' z hz)).fun_comp (ap z))
  have hx : ‖ofReal (c - 1/2)‖ ≤ c - 1/2 := by
    rw [norm_real, Real.norm_of_nonneg]; linarith
  have hz : ‖ofReal (w.re - 1/2)‖ ≤ c - 1/2 := by rw [norm_real]; exact mem_box.mp hw
  rw [Real.rpow_mul (by positivity : 0 ≤ 1+|w.im|), Real.rpow_ofNat,
    ← Real.mul_rpow (by positivity) (by positivity), div_mul_eq_mul_div]
  have pe : p (ofReal (w.re - 1/2)) = w := by apply Complex.ext <;> simp [p]
  conv_lhs => rw [← pe]
  apply Disk.bound hdr hr af ag _ hx hδ (L _ (by rw [pr, ofReal_re]; ring)) hz
  intro z hz
  have hb := sphere_subset_closedBall hz
  constructor
  · refine (reg_bound (lo z hb)).trans ?_
    have hu : 1 + ‖p z‖ ≤ 3 * (1 + |w.im|) := by
      unfold p
      grw [norm_add_le, norm_add_le]
      simp
      linarith [mem_closedBall_zero_iff.mp hb, abs_nonneg w.im]
    grw [hu, mul_pow, ← mul_assoc]
    gcongr; linarith
  · rw [Function.comp_apply, reg, div_mul_eq_mul_div, ← mul_assoc,
      mul_div_cancel_right₀ _ (arch2_ne (lo' z hb)), mul_comm,
      ← h.eq hwide _ (mem z hb)]
    exact (H _ (mem z hb)).trans
      (le_trans (show M ≤ M+81 by linarith)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))))

private lemma normlog {f : ℝ → ℂ} {v : ℂ} {t : ℝ} (hf : HasDerivAt f v t) (h : f t ≠ 0) :
    HasDerivAt (fun x => Real.log ‖f x‖) (v / f t).re t := by
  have aux {g : ℝ → ℂ} {v : ℂ} (hg : HasDerivAt g v t) (hs : g t ∈ slitPlane) :
      HasDerivAt (fun x => Real.log ‖g x‖) (v / g t).re t := by
    have := reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_log hs).scomp t hg)
    simpa only [Function.comp_def, reCLM_apply, log_re, smul_eq_mul, div_eq_mul_inv] using this
  rcases mem_slitPlane_or_neg_mem_slitPlane h with hs|hs
  · exact aux hf hs
  · simpa using aux hf.neg hs

private lemma gamma_low :
    ∃ A D : ℝ, 0 ≤ A ∧
      ∀ z : ℂ, z.re ∈ Icc 1 4 → ‖(Gammaℝ z)⁻¹‖ ≤ A * Real.exp (D * |z.im|) := by
  obtain ⟨D, hD, H⟩ := norm_logDeriv_Gammaℝ_sub_le 1 4 zero_lt_one
  have hc := differentiable_Gammaℝ_inv.continuous.comp continuous_ofReal
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 4)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|A|, D, abs_nonneg _, fun z hz => ?_⟩
  let p := fun t : ℝ => (z.re : ℂ) + I * t
  have pr (t) : (p t).re = z.re := by simp [p]
  have pp (t) : 0 < (p t).re := by rw [pr]; exact zero_lt_one.trans_le hz.1
  have ne (t) := Gammaℝ_ne_zero_of_re_pos (pp t)
  have d (t : ℝ) : HasDerivAt (fun u => Real.log ‖Gammaℝ (p u)‖)
      (-(logDeriv Gammaℝ (p t)).im) t := by
    have dp : HasDerivAt p I t := by
      simpa [p] using (((hasDerivAt_id' t).ofReal_comp.const_mul I).const_add (z.re : ℂ))
    have k := normlog ((gammaAnalytic (pp t)).differentiableAt.hasDerivAt.scomp t dp) (ne t)
    rw [smul_eq_mul, mul_div_assoc, Function.comp_apply, ← logDeriv_apply, I_mul_re] at k
    exact k
  have bd (t) : ‖-(logDeriv Gammaℝ (p t)).im‖ ≤ D := by
    have g := (abs_im_le_norm _).trans (H (p t) (by rwa [pr]))
    rw [sub_im, ofReal_im, sub_zero, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at g
    rw [norm_neg, Real.norm_eq_abs]
    linarith
  have m := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (d t).hasDerivWithinAt) (fun t _ => bd t) (mem_univ 0) (mem_univ z.im)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_le] at m
  have fl (t) : Real.exp (-Real.log ‖Gammaℝ (p t)‖) = ‖(Gammaℝ (p t))⁻¹‖ := by
    rw [Real.exp_neg, Real.exp_log (norm_pos_iff.mpr (ne t)), norm_inv]
  have k : -Real.log ‖Gammaℝ (p z.im)‖ ≤ -Real.log ‖Gammaℝ (p 0)‖ + D * |z.im| := by linarith
  replace k := Real.exp_le_exp.mpr k
  rw [Real.exp_add, fl, fl, show p z.im = z by apply Complex.ext <;> simp [p],
    show p 0 = z.re by simp [p]] at k
  exact k.trans (mul_le_mul_of_nonneg_right ((hA z.re hz).trans (le_abs_self _)) (by positivity))

lemma Factors.growth (h : Factors V B Q) (hc : c - 1/2 < min B 1) (hc' : 1 < c) :
    ExpBound c Q := by
  have e₁ : ExpBound c (fun w => Q w * arch2 w) := by
    obtain ⟨A, k, hA, hk, hq⟩ := h.polynomial hc hc'
    refine ⟨A, k, hA.le, fun w hw => (hq w hw).trans ?_⟩
    rw [mul_comm k, Real.exp_mul, add_comm 1]
    gcongr
    exact Real.add_one_le_exp _
  have hu := (lt_min_iff.mp hc).2
  have e₂ : ExpBound c (fun w => (arch2 w)⁻¹) := by
    simp only [arch2, mul_inv]
    apply ExpBound.mul (ExpBound.const _)
    obtain ⟨A, D, hA, H⟩ := gamma_low
    refine ⟨A, D, hA, fun w hw => ?_⟩
    simpa using H (w+2) (by
      rw [add_re, re_ofNat]; constructor <;> linarith [hw.1, hw.2])
  obtain ⟨A, b, hA, H⟩ := e₁.mul e₂
  refine ⟨A, b, hA, fun w hw => ?_⟩
  simpa only [mul_inv_cancel_right₀ (arch2_ne (by linarith [hw.1] : -1 < w.re))] using H w hw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
