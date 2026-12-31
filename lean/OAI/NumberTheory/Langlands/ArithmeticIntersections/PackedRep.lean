module

import OAI.NumberTheory.Langlands.PrimeSummable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RectangleDivision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelResponse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TentMeasure
public import OAI.NumberTheory.Langlands.MeasureExt
public import OAI.NumberTheory.Langlands.PolyDensity

/-!
# Divide the tentative measure by the pulse multiplier

The resulting possibly signed measure represents the kernel on averaged tests. The
division argument to remove averaging turns on growth of the defect as we translate
each test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory Filter Complex Convolution
open scoped Real SchwartzMap ContDiff

def quadDensity (D t : ℝ) := D*(1+t^2)

lemma quadDensity_poly (D : ℝ) : IsPolyDensity (quadDensity D) :=
  (IsPolyDensity.const D).mul ((IsPolyDensity.const 1).add (IsPolyDensity.id.pow 2))

/-- Representation after pulse smoothing. -/
structure PackedRep (S : Set Nat.Primes) (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ) (r u : ℝ)
    (μ : Measure ℝ) (D : ℝ) : Prop where
  temperate : μ.HasTemperateGrowth
  nonneg : 0 ≤ D
  eq (f : 𝓢(ℝ, ℂ)) : Integrable (fun x => f x * pulseK S a b r u x) →
    (∫ t, angFT f t * pulsePower r u t ∂μ) -
      (∫ t, angFT f t * pulsePower r u t * quadDensity D t) =
        2 * (π : ℝ) * ∫ x, f x * pulseK S a b r u x

variable {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ} {r u : ℝ}

lemma pulsePower_poly (hr : 0 < r) (hu : 0 < u) : IsPolyDensity (pulsePower r u) := by
  obtain ⟨C, -, hC⟩ := pulsePower_upper hr hu
  refine .of_bounded (pulsePower_continuous ..).measurable C (fun t => ?_)
  rw [abs_of_pos (pulsePower_pos hr hu t)]
  exact (le_mul_of_one_le_left (pulsePower_nonneg ..) (by nlinarith)).trans (hC t)

/-- Multiply both parts of the tentative spectrum by the reciprocal pulsePower, padding
so the negative density is just quadratic. -/
lemma TentLower.packedRep (h : TentLower (pulseK S a b r u)) (hr : 0 < r) (hu : 0 < u) :
    ∃ μ D, PackedRep S a b r u μ D := by
  obtain ⟨m,C,hm⟩ := h.exists_measure (pulseK_continuous ..) (pulseK_neg S a b r u)
  have := hm.temperate
  obtain ⟨c,hc,hl⟩ := pulsePower_lower hr hu
  let q := pulsePower r u
  let D := C * c⁻¹
  have hd : 0 ≤ D := mul_nonneg hm.nonneg (by positivity)
  have hq (t) : 0 < q t := pulsePower_pos hr hu t
  have hqp : IsPolyDensity q := pulsePower_poly hr hu
  let v t := (q t)⁻¹
  have hv : IsPolyDensity v := by
    refine .of_le (hqp.measurable.inv) (quadDensity_poly c⁻¹) (fun t => (abs_le.mpr ?_).trans (le_abs_self _))
    constructor
    · unfold quadDensity v; have := hq t; exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    · unfold v quadDensity
      rw [le_inv_mul_iff₀ hc, mul_inv_le_iff₀ (hq t)]
      exact hl t
  let w t := q t * quadDensity D t - C
  have hw : IsPolyDensity w := (hqp.mul (quadDensity_poly D)).sub (IsPolyDensity.const C)
  have hp t : 0 ≤ w t := by
    have e : q t * quadDensity D t = D * ((1+t^2)*q t) := by unfold quadDensity; ring
    refine sub_nonneg.mpr (le_trans ?_ e.symm.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hl t) hd)
    exact le_of_eq (by simp [D,hc.ne'])
  have := hw.temperate volume
  let ν := weightMeasure volume w
  refine ⟨weightMeasure (m + ν) v, D, hv.temperate _, hd, fun f hi => ?_⟩
  have iv t : v t • (angFT f t * q t) = angFT f t := by
    rw [real_smul, mul_left_comm]
    simp [v,(hq t).ne']
  have iν : Integrable (angFT f) ν := (angFTCLM f).integrable
  have im : Integrable (angFT f) m := (angFTCLM f).integrable
  rw [integral_weightMeasure hv.measurable (fun t => inv_nonneg.mpr (hq t).le)]
  simp_rw [show pulsePower r u = q from rfl, iv]
  rw [integral_add_measure im iν, integral_weightMeasure hw.measurable hp,
    ← hm.eq f hi]
  have eq t : w t • angFT f t =
      angFT f t * (q t * quadDensity D t : ℝ) - angFT f t * C := by
    simp [real_smul,w]; ring
  have iw : Integrable (fun t => angFT f t * (q t * quadDensity D t : ℝ)) :=
    (hqp.mul (quadDensity_poly D)).integrable_mul (angFTCLM f)
  simp_rw [eq]
  rw [integral_sub iw ((integrable_angFT_schwartz f).mul_const _)]
  simp only [ofReal_mul, mul_assoc]
  abel

namespace PackedRep

open Langlands

variable {μ : Measure ℝ} {D : ℝ} {f : ℝ → ℂ}

local notation "B" => ContinuousLinearMap.mul ℂ ℂ

lemma integrable_response (h : PackedRep S a b r u μ D)
    (hd : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    Integrable (angFT f) μ ∧ Integrable (fun t => angFT f t * quadDensity D t) := by
  have := h.temperate
  let F := angFTCLM (hk.toSchwartzMap hd)
  exact ⟨F.integrable, (quadDensity_poly D).integrable_mul F⟩

lemma response_conv (h : PackedRep S a b r u μ D)
    (hd : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    (kernelResponse μ (quadDensity D) (angFT f)) ⋆[B] (fun x => (pulseCorr r u x : ℂ)) =
      (fun x => 2 * (π : ℝ) * kConv S a b (fun y => f (-y)) x) ⋆[B]
        (fun x => (pulseCorr r u x : ℂ)) := by
  have := h.temperate
  have : IsLocallyFiniteMeasure μ := μ.isLocallyFiniteMeasure_of_hasTemperateGrowth
  obtain ⟨hi,hr⟩ := h.integrable_response hd hk
  let q x := (pulseCorr r u x : ℂ)
  let v y := f (-y)
  have hq : Continuous q := by unfold q; fun_prop
  have hqk : HasCompactSupport q := pulseCorr_hasCompactSupportC ..
  have hv : Continuous v := hd.continuous.comp continuous_neg
  have hvk : HasCompactSupport v := hk.comp_homeomorph (Homeomorph.neg _)
  ext1 x
  let F y := f (y-x)
  let g y := q (x-y)
  have hF : ContDiff ℝ ∞ F := hd.comp (contDiff_id.sub contDiff_const)
  have hFk : HasCompactSupport F := hk.comp_homeomorph (Homeomorph.subRight x)
  let F' := hFk.toSchwartzMap hF
  have iF : Integrable (fun y => F' y * pulseK S a b r u y) :=
    (hF.continuous.mul (pulseK_continuous ..)).integrable_of_hasCompactSupport hFk.mul_right
  have ig : Integrable g := (hq.integrable_of_hasCompactSupport hqk).comp_sub_left x
  have e t : angFT g t * angFT f t = angFT F' t * pulsePower r u t := by
    have : g = fun y => q (y-x) := by ext1 y; simp only [g,q,← neg_sub y x,pulseCorr_neg]
    change _ = angFT (fun y => f (y-x)) t * _
    rw [this, angFT_comp_sub_right, angFT_comp_sub_right,
      show angFT q t = _ from angFT_pulseCorr r u t]
    simp only [smul_eq_mul]
    ring
  calc
    _ = ∫ y, g y * kernelResponse μ (quadDensity D) (angFT f) y := by
      simp [convolution_def,g,q,mul_comm]
    _ = 2 * (π : ℝ) * ∫ y, F' y * pulseK S a b r u y := by
      simp_rw [kernelResponse_test hi hr ig, e, h.eq F' iF]
    _ = 2 * (π : ℝ) * (kConv S a b v ⋆[B] q) x := by
      rw [← kConv_convolution_left _ _ _ hv hvk hq hqk,
        kConv_convolution_right _ _ _ hv hvk hq hqk, convolutionC_comm, convolution_def]
      change 2 * (π : ℝ) * (∫ y, f (y-x) * kConv S a b q y) = _
      simp [v,mul_comm]
    _ = _ := by
      simp [convolution_def,v,q,mul_assoc,integral_const_mul]

private lemma sub_conv {F G : ℝ → ℂ} (hf : Continuous F) (hg : Continuous G)
    {q : ℝ → ℂ} (hq : Continuous q) (hk : HasCompactSupport q) :
    (F - G) ⋆[B] q = (F ⋆[B] q) - (G ⋆[B] q) := by
  ext1 x
  have i {f : ℝ → ℂ} (h : Continuous f) : Integrable (fun y => f y * q (x-y)) :=
    hk.convolutionExists_right B h.locallyIntegrable hq x
  simp [convolution_def, integral_sub (i hf) (i hg)]

/-- Division under a growth hypothesis or an all-width hypothesis. -/
lemma division (h : PackedRep S a b r u μ D) (hr : 0 < r) (hu : 0 < u)
    (h' : (∀ f : ℝ → ℂ, Continuous f → HasCompactSupport f →
        ∃ c, 0 ≤ c ∧ c < r ∧ ExpBound c (kConv S a b f)) ∨
      (∀ v : ℝ, 0 < v → ∃ ν D', PackedRep S a b r v ν D')) :
    RepresentsKernel S a b μ (quadDensity D) := by
  intro f hd hk
  let G (ν : Measure ℝ) D' := kernelResponse ν (quadDensity D') (angFT f)
  let f' y := f (-y)
  let F x := 2 * (π : ℝ) * kConv S a b f' x
  let q v x := (pulseCorr r v x : ℂ)
  have hq v : Continuous (q v) := by unfold q; fun_prop
  have hqk v : HasCompactSupport (q v) := pulseCorr_hasCompactSupportC ..
  have hf' : Continuous f' := hd.continuous.comp continuous_neg
  have hf'k : HasCompactSupport f' := hk.comp_homeomorph (Homeomorph.neg _)
  have hFc : Continuous F := continuous_const.mul (kConv_continuous _ _ _ hf' hf'k)
  obtain ⟨hi,hj⟩ := h.integrable_response hd hk
  have hGc : Continuous (G μ D) := kernelResponse_continuous hi hj
  have hG ν D' {c : ℝ} (hc : 0 ≤ c) : ExpBound c (G ν D') := by
    obtain ⟨_, hb⟩ := kernelResponse_bound ν (quadDensity D') (angFT f)
    exact ExpBound.of_bound hc _ hb
  have e : G μ D ⋆[B] q u = F ⋆[B] q u := h.response_conv hd hk
  have he : (G μ D - F) ⋆[B] q u = 0 := by
    rw [sub_conv hGc hFc (hq u) (hqk u), e, sub_self]
  suffices G μ D - F = 0 by
    simpa [G,F,kernelResponse_zero,kConv,f'] using congrFun (sub_eq_zero.mp this) 0
  rcases h' with hg|ha
  · obtain ⟨c,hc,hcr,C,hC,hf⟩ := hg f' hf' hf'k
    have hF : ExpBound c F := by
      let n := ‖(2 * (π : ℝ) : ℂ)‖
      refine ⟨n*C, mul_nonneg (norm_nonneg _) hC, fun x => ?_⟩
      unfold F; rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf x) (norm_nonneg _)
    exact ((hG μ D hc).sub hF).pulseCorr_division hc (hGc.sub hFc) hcr hu he
  · refine pulseCorr_division_all (hGc.sub hFc) hr hu he (fun v hv => ?_)
    obtain ⟨ν,D',hν⟩ := ha v hv
    have e' : G ν D' ⋆[B] q v = F ⋆[B] q v := hν.response_conv hd hk
    change ExpBound 0 ((G μ D - F) ⋆[B] q v)
    rw [sub_conv hGc hFc (hq v) (hqk v), ← e']
    have bnd ν D' := (hG ν D' le_rfl).convolution le_rfl
      ((hq v).integrable_of_hasCompactSupport (hqk v)) (hqk v)
    exact (bnd μ D).sub (bnd ν D')

end PackedRep

open scoped ComplexConjugate

lemma kConv_expBound (a : ℝ) (hb : ∀ m, m.1 ∉ S → ‖b m‖ ≤ 1)
    {f : ℝ → ℂ} (hc : Continuous f) (hk : HasCompactSupport f)
    {σ : ℝ} (hs : 1/2 < σ) : ExpBound σ (kConv S a b f) := by
  have hs' : 0 < σ := by linarith
  let P x := (a : ℂ) * pole (fun y => f (x-y))
  let w := weightedCoeff S b
  let g x m := w m * f (x-primeTime m) + conj (w m)*f (x- -primeTime m)
  have e : kConv S a b f = P - fun x => ∑' m, g x m :=
    funext fun _ => timeKernel_eq ..
  rw [e]
  apply ExpBound.sub
  · refine ⟨|a| * (‖laplace f (-(1/2))‖ + ‖laplace f (1/2)‖), by positivity,
      fun x => ?_⟩
    unfold P
    rw [pole_conv hc hk, norm_mul, norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le ..).trans ?_) (abs_nonneg _)
    simp only [norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    rw [mul_comm (‖_‖ + _), mul_add]
    have h : |x|/2 ≤ σ*|x| := by
      rw [div_eq_inv_mul, ← one_div]
      gcongr
    gcongr
    · linarith [le_abs_self x]
    · linarith [neg_le_abs x]
  let A (x : ℝ) := Real.exp (σ*|x|) * ‖f x‖
  obtain ⟨C,hC⟩ := (show Continuous A by unfold A; fun_prop).bddAbove_range_of_hasCompactSupport
    hk.norm.mul_left
  have hC0 : 0 ≤ C := (show 0 ≤ A 0 by unfold A; positivity).trans (hC (Set.mem_range_self _))
  have hf x y : ‖f (x-y)‖ ≤ C * Real.exp (-σ * |y|) * Real.exp (σ*|x|) := by
    have h : A (x-y) ≤ C := hC (Set.mem_range_self _)
    calc
      _ ≤ C * Real.exp (-(σ*|x-y|)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
        exact h
      _ ≤ _ := by
        rw [mul_assoc, ← Real.exp_add, neg_mul, ← mul_neg, ← mul_neg, ← mul_add]
        gcongr
        have h' := abs_sub x (x-y)
        rw [sub_sub_cancel] at h'
        linarith only [h']
  let B m := primeWeight m * Real.exp (-σ * primeTime m) * (2*C)
  have hB : Summable B := (summable_primeWeight_exp hs).mul_right _
  refine ⟨∑' m, B m, tsum_nonneg (fun m => by unfold B; have := primeWeight_pos m; positivity),
    fun x => ?_⟩
  have hi : Summable (g x) :=
    summable_primeKernel S b (f := fun y => f (x-y)) (hk.comp_homeomorph (Homeomorph.subLeft x))
  rw [← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm hi.norm).trans <|
    hi.norm.tsum_le_tsum (fun m => ?_) (hB.mul_right _)
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have hf' y := mul_le_mul (weightedCoeff_bound _ _ hb m) (hf x y) (norm_nonneg _) (primeWeight_pos m).le
  refine (add_le_add (hf' _) (hf' _)).trans_eq ?_
  rw [abs_neg, abs_of_pos (primeTime_pos _)]
  unfold B; ring

lemma PackedRep.division_large {μ : Measure ℝ} {D : ℝ}
    (h : PackedRep S a b r u μ D) (hr : 1/2 < r) (hu : 0 < u)
    (hb : ∀ m, m.1 ∉ S → ‖b m‖ ≤ 1) :
    RepresentsKernel S a b μ (quadDensity D) := by
  obtain ⟨c,hc,hcr⟩ := exists_between hr
  exact h.division (by linarith) hu (.inl fun f hf hk =>
    ⟨c, by linarith, hcr, kConv_expBound _ hb hf hk hc⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
