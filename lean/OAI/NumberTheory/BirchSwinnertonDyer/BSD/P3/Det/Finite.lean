module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.FiniteBlocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ComplexCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Haar
public import Mathlib.Topology.Semicontinuity.Basic

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Comparison
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Dyad.Rapid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank


@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det

open _root_.CategoryTheory CategoryTheory Filter BSD.P3.Vol BSD.Bound
open scoped ENNReal Topology

variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜]
variable {X Y Z W : Ban 𝕜 P}

open Ban

theorem Nuclear.finite {f : X ⟶ Y} (hX : X.Finite) : Nuclear f :=
  (Dyad.Fast.finite_source hX).nuclear

theorem Pivot.finite {f : X ⟶ X} (hX : X.Finite) : Pivot f := Nuclear.finite hX

/-- On finite objects, D agrees with the ordinary Haar determinant. -/
theorem D_eq_logDet (f : X ⟶ X) [IsIso f] (hX : X.Finite) :
    D f = logDet f.hom := by
  rw [← Dyad.L_eq_logDet f hX]
  exact (L_eq_D (Dyad.Fast.finite_source hX)).symm

/-- On arrows with finite source, the usual cost topology suffices for
mass convergence on differences. -/
theorem tendsto_massCost_finite {ι : Type*} {l : Filter ι}
    {F : ι → (X ⟶ Y)} {f : X ⟶ Y} (hX : X.Finite) (h : Tendsto F l (𝓝 f)) :
    Tendsto (fun i => massCost (F i - f) 0) l (𝓝 0) := by
  rw [tendsto_iff_ocost] at h
  refine tendsto_massCost_zero ⟨1 + Growth.const X.rank.toReal * (1 + Growth.id), ?_⟩ h
  filter_upwards [(h 0).eventually (ge_mem_nhds zero_lt_one)] with i hi
  intro s hs
  refine (ocost_shrink _ _ s).trans ?_
  simp only [neg_add_cancel, Growth.add_apply,Growth.one_apply,Growth.mul_apply,
    Growth.const_apply, abs_of_nonneg ENNReal.toReal_nonneg, Growth.id_apply,max_eq_right hs]
  rw [ENNReal.ofReal_add zero_le_one (mul_nonneg ENNReal.toReal_nonneg (add_nonneg zero_le_one hs)), ENNReal.ofReal_one,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX.rank_ne_top]
  exact add_le_add hi (mul_le_mul_left (rk_le_source _) _)

theorem upperSemicontinuous_D (hX : X.Finite) :
    UpperSemicontinuous (D (X := X)) := by
  intro f a ha
  exact D_usc (.finite hX) (Eventually.of_forall fun _ => .finite hX)
    (tendsto_massCost_finite hX tendsto_id) ha

/-! ## Complexification -/

section
variable {A : Ban ℝ P}

theorem D_complex {f : A ⟶ A} (hf : Pivot f) :
    D f.complex = D f + D f := by
  rw [← D_real]
  exact (D_conjugate (hf.prodMap hf) A.complexIso.symm).trans (D_prodMap hf hf)

omit [P.Saturated] in
private def conjIso (A : Ban ℝ P) : A.complex.real ≅ A.complex.real where
  hom := A.re ≫ A.ofRe - A.im ≫ A.ofIm
  inv := A.re ≫ A.ofRe - A.im ≫ A.ofIm
  hom_inv_id := by apply complex_ext <;> simp
  inv_hom_id := by apply complex_ext <;> simp

theorem D_conj (f g : A ⟶ A)
    (h : Pivot (f.complex + Complex.I • g.complex)) :
    D (f.complex + Complex.I • g.complex) =
      D (f.complex - Complex.I • g.complex) := by
  let a := f.complex + Complex.I • g.complex
  let b := f.complex - Complex.I • g.complex
  have ha : Pivot a.real := by
    unfold Pivot Nuclear
    simp only [← id_real, ← sub_real, ocost_real]
    exact h
  rw [← D_real a, ← D_real b, ← D_conjugate ha (conjIso A)]
  have eq : a.real ≫ (conjIso A).hom = (conjIso A).hom ≫ b.real := by
    apply complex_ext <;> simp [a,b,conjIso,real_csmul,action_I_re,action_I_im] <;> abel
  rw [eq,Iso.inv_hom_id_assoc]

end

/-! ## Scaling a finite-rank idempotent -/

theorem Nuclear.of_rank {f : X ⟶ Y} (hf : rk f ≠ ⊤) : Nuclear f := by
  refine ⟨Growth.const (ocost f 0).toReal + Growth.const (rk f).toReal * (1 + Growth.id),
    fun s hs => (ocost_shrink _ _ s).trans ?_⟩
  simp only [neg_add_cancel, Growth.add_apply,Growth.one_apply,Growth.mul_apply,
    Growth.const_apply, abs_of_nonneg ENNReal.toReal_nonneg, Growth.id_apply,max_eq_right hs]
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf,
    ENNReal.ofReal_toReal (ocost_ne_top_of_rk_ne_top hf _)]

variable {e : X ⟶ X}
open Real

private def dil (e : X ⟶ X) (z : 𝕜) := 𝟙 _ + (z-1) • e

omit [P.Saturated] in
@[simp] private theorem dil_one : dil e 1 = 𝟙 _ := by simp [dil]

private theorem dil_pivot (hf : rk e ≠ ⊤) (z : 𝕜) : Pivot (dil e z) :=
  (pivot_id_add _).mpr ((Nuclear.of_rank hf).smul _)

omit [P.Saturated] in
private theorem dil_mul (he : e ≫ e = e) (z w : 𝕜) :
    dil e (z*w) = dil e z ≫ dil e w := by
  simp only [dil, Preadditive.add_comp, Category.id_comp,
    Preadditive.comp_add, Category.comp_id, Linear.smul_comp, Linear.comp_smul,
    he, smul_add, smul_smul]
  rw [add_assoc, ← add_smul, ← add_smul]
  congr 2
  ring

omit [P.Saturated] in
private theorem dil_iso (he : e ≫ e = e) {z : 𝕜} (hz : z ≠ 0) : IsIso (dil e z) :=
  ⟨dil e z⁻¹, by simp [← dil_mul he,hz], by simp [← dil_mul he,hz]⟩

private theorem dil_pow (he : e ≫ e = e) (hf : rk e ≠ ⊤) {z : 𝕜} (hz : z ≠ 0) (n : ℕ) :
    (D (dil e (z^n))).toReal = n * (D (dil e z)).toReal := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := dil_iso he hz
    have := dil_iso he (pow_ne_zero n hz)
    rw [pow_succ, dil_mul he, D_comp_real (dil_pivot hf _) (dil_pivot hf _), ih]
    push_cast
    ring

private theorem ocost_smul_zero (f : X ⟶ Y) {a : 𝕜} (ha : a ≠ 0) :
    ocost (a • f) 0 = ocost f (-log ‖a‖) := by
  refine le_antisymm (ocost_smul _ _ ?_) ?_
  · simp [exp_neg, exp_log (norm_pos_iff.mpr ha), ha]
  · have h : ‖a⁻¹‖ * exp 0 ≤ exp (-log ‖a‖) := by simp [exp_neg, exp_log (norm_pos_iff.mpr ha)]
    simpa [ha] using ocost_smul _ (a • f) h

private theorem dil_est (he : e ≫ e = e) (hf : rk e ≠ ⊤) {z : 𝕜} (hz : z ≠ 0) (hs : ‖z‖ < 1) :
    |(D (dil e z)).toReal + (ocost e (-log ‖z⁻¹-1‖)).toReal| ≤
      202 * (massCost e 1).toReal := by
  have := dil_iso he hz
  have hm : massCost (dil e z - 𝟙 X) 0 ≤ massCost e 1 := by
    simp only [dil, add_sub_cancel_left]
    refine iSup_mono fun s => iSup_mono fun _ => mul_le_mul_right (ocost_smul _ _ ?_) _
    rw [zero_add, show -s = 1 + -(1+s) by ring, exp_add]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [add_one_le_exp 1]
  have hi : inv (dil e z) = dil e z⁻¹ :=
    IsIso.inv_eq_of_hom_inv_id (by simp [← dil_mul he,hz])
  have hd := abs_D_add (dil_pivot hf z)
  have hne : z⁻¹ - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, inv_eq_one]
    rintro rfl
    simp at hs
  rw [hi, show dil e z⁻¹ - 𝟙 X = _ from add_sub_cancel_left _ _, ocost_smul_zero _ hne] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono ((Nuclear.of_rank hf).massCost_ne_top _) hm) (by norm_num))

private theorem dil_small (he : e ≫ e = e) (hf : rk e ≠ ⊤) {z : 𝕜} (hz : z ≠ 0) (hs : ‖z‖ < 1) :
    (D (dil e z)).toReal = (rk e).toReal * log ‖z‖ := by
  have hw (n : ℕ) (hn : 0 < n) : ‖z^n‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs hn.ne'
  let t (n : ℕ) := n * (-log ‖z‖) + log ‖1-z^n‖
  have heq (n) (hn : 0 < n) : log ‖(z^n)⁻¹-1‖ = t n := by
    have he : 1-z^n ≠ 0 := sub_ne_zero.mpr fun h => (hw n hn).ne (by simp only [← h,norm_one])
    rw [show (z^n)⁻¹-1 = (z^n)⁻¹ * (1-z^n) by rw [mul_sub]; simp [hz], norm_mul,
      log_mul (by simpa using pow_ne_zero n hz) (by simpa), norm_inv,norm_pow,log_inv, log_pow]
    simp [t]
  have hℓ : Tendsto (fun n : ℕ => log ‖1-z^n‖) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hs).const_sub 1).norm.log (by simp))
  have ht : Tendsto t atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const
      (neg_pos.mpr (log_neg (norm_pos_iff.mpr hz) hs))).atTop_add hℓ
  have htn : Tendsto (fun n => t n / n) atTop (𝓝 (-log ‖z‖)) := by
    have h := (hℓ.div_atTop tendsto_natCast_atTop_atTop).const_add (-log ‖z‖)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [t]
    rw [add_div,mul_div_cancel_left₀ _ (by positivity)]
  let M := 202 * (massCost e 1).toReal
  suffices |(D (dil e z)).toReal + (rk e).toReal * -log ‖z‖| ≤ 0 by
    rw [mul_neg, ← sub_eq_add_neg] at this
    exact sub_eq_zero.mp (by simpa using this)
  refine le_of_tendsto_of_tendsto
    ((((ocost_limit_toReal hf).comp ht).mul htn).const_add _).abs
    ((tendsto_const_nhds (x := M)).div_atTop tendsto_natCast_atTop_atTop) ?_
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 0)] with n hn htn
  have hn' : (0:ℝ) < n := by positivity
  rw [Function.comp_apply, ← mul_div_assoc, div_mul_cancel₀ _ htn.ne',
    le_div_iff₀ hn', ← abs_of_pos hn', ← abs_mul, abs_of_pos hn', add_mul,
    div_mul_cancel₀ _ hn'.ne', mul_comm _ (n:ℝ), ← dil_pow he hf hz, ← heq n hn]
  exact dil_est he hf (pow_ne_zero n hz) (hw n hn)

/-- Determinant of scaling the range of a finite-rank idempotent. -/
theorem D_idempotent (he : e ≫ e = e) (hf : rk e ≠ ⊤) {z : 𝕜} (hz : z ≠ 0) :
    D (𝟙 X + (z-1) • e) = ↑((rk e).toReal * log ‖z‖) := by
  obtain ⟨w,hw,hws,hzw⟩ : ∃ w : 𝕜, w ≠ 0 ∧ ‖w‖ < 1 ∧ ‖z*w‖ < 1 := by
    have hw : Tendsto (fun w : 𝕜 => ‖w‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_id (x := 𝓝 (0:𝕜))).mono_left nhdsWithin_le_nhds).norm
    have hzw := hw.const_mul ‖z‖
    rw [mul_zero] at hzw
    simp only [norm_mul]
    exact (eventually_mem_nhdsWithin.and ((hw.eventually (gt_mem_nhds zero_lt_one)).and
      (hzw.eventually (gt_mem_nhds zero_lt_one)))).exists
  have := dil_iso he hz
  have := dil_iso he hw
  have h := dil_small he hf (mul_ne_zero hz hw) hzw
  rw [dil_mul he, D_comp_real (dil_pivot hf _) (dil_pivot hf _), dil_small he hf hw hws,
    norm_mul, log_mul (by simpa) (by simpa), mul_add, add_left_inj] at h
  rw [← h, coe_toReal_D]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det
