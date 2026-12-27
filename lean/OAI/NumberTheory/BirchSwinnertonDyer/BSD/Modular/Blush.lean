module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Primitive
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Mellin transform for a cusp form
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Filter Auto UpperHalfPlane CongruenceSubgroup Asymptotics
open scoped Topology Real MatrixGroups OnePoint ModularForm

local notation "I" => Complex.I

theorem vertical_cusp_top :
    Tendsto (fun y : ℝ => ofComplex (I*y)) atTop (cuspFilter ∞) := by
  rw [cuspFilter_infty, atImInfty, tendsto_comap_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp [ofComplex_apply_of_im_pos (z := I*y) (by simpa)]

theorem vertical_cusp_zero :
    Tendsto (fun y : ℝ => ofComplex (I*y)) (𝓝[>] 0) (cuspFilter (0:ℚ)) := by
  have h := (tendsto_cuspFilter GQ.rot ∞).comp (vertical_cusp_top.comp tendsto_inv_nhdsGT_zero)
  rw [GQ.rot_infty] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  rw [Function.comp_apply, Function.comp_apply,
    ofComplex_apply_of_im_pos (by simpa), ofComplex_apply_of_im_pos (by simpa)]
  apply UpperHalfPlane.ext
  simp [GQ.moeb, div_eq_mul_inv, mul_comm]

theorem vertical_cusp (x : ℚ) :
    Tendsto (fun y : ℝ => ofComplex (x+I*y)) (𝓝[>] 0) (cuspFilter x) := by
  have h := (tendsto_cuspFilter (GQ.upper x) (0:ℚ)).comp vertical_cusp_zero
  rw [show GQ.upper x • ((0:ℚ) : OnePoint ℚ) = x by simp [GQ.smul_coe]] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Function.comp_apply, ofComplex_apply_of_im_pos (by simpa), ofComplex_apply_of_im_pos (by simpa)]
  apply UpperHalfPlane.ext
  simp [GQ.moeb, add_comm]

/-- Values on the imaginary axis (junk off domain). -/
def plumb (f : ℍ → ℂ) (y : ℝ) : ℂ := f (ofComplex (I*y))

variable {f : ℍ → ℂ} {N : ℕ} [NeZero N]

theorem Controlled.continuousOn_plumb (h : Controlled f) :
    ContinuousOn (plumb f) (Set.Ioi 0) := by
  intro y hy
  have hz : 0 < (I*y).im := by simpa
  exact ((mdifferentiableAt_iff.mp (h.holo ⟨_,hz⟩)).continuousAt.comp
    (f:=fun y : ℝ => I*y) (by fun_prop)).continuousWithinAt

namespace IsCuspForm

variable (h : IsCuspForm (Gamma N) 2 f)
include h

theorem plumb_top (r : ℝ) : plumb f =O[atTop] (fun y => y ^ r) := by
  have hz := h.vanishing 1
  rw [SlashAction.slash_one] at hz
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh := IsZeroAtImInfty.exp_decay_atImInfty hz hN
    (h.form.qseries.period hN.ne').periodic h.controlled.holo (h.form.qseries.bounded hN)
  have ht := vertical_cusp_top
  rw [cuspFilter_infty] at ht
  refine IsBigO.trans ?_
    (isLittleO_exp_neg_mul_rpow_atTop (show 0 < 2 * π / N by positivity) _).isBigO
  refine (hh.comp_tendsto ht).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  simp [ofComplex_apply_of_im_pos (z:=I*y) (by simpa)]
  ring

omit h in
theorem plumb_flip (f : ℍ → ℂ) {y : ℝ} (hy : 0 < y) :
    plumb (f ∣[(2:ℤ)] GQ.rot) y * (-((y:ℂ)^2)) = plumb f y⁻¹ := by
  have h : GQ.rot.real • ofComplex (I*y) = ofComplex (I*(y⁻¹:ℝ)) := by
    rw [ofComplex_apply_of_im_pos (by simpa), ofComplex_apply_of_im_pos (by simpa)]
    apply UpperHalfPlane.ext
    simp [GQ.moeb, div_eq_mul_inv, mul_comm]
  rw [plumb, GQ.slash_apply, h, plumb, ofComplex_apply_of_im_pos (z:=I*y) (by simpa)]
  rw [zpow_neg, zpow_ofNat]
  simp [mul_pow]
  rw [inv_mul_cancel_right₀ (by simp [hy.ne'])]

theorem plumb_zero (r : ℝ) : plumb f =O[𝓝[>] 0] (fun y => y ^ r) := by
  have hs : IsCuspForm (Gamma N) 2 (f ∣[(2:ℤ)] GQ.rot) := by
    rw [GQ.rot, GQ.slash_int]
    exact h.slash_gamma _
  have hsq : (fun y : ℝ => -((y:ℂ)^2)) =O[atTop] (fun y => y^(2:ℝ)) :=
    isBigO_of_le _ fun y => by simp
  refine (((hs.plumb_top (-r-2)).mul hsq).comp_tendsto tendsto_inv_nhdsGT_zero).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Function.comp_apply, plumb_flip _ (by simpa), inv_inv]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 < y at hy
    rw [Function.comp_apply, ←Real.rpow_add (by simpa), sub_add_cancel,
      Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv]

theorem conv_plumb (s : ℂ) : MellinConvergent (plumb f) s :=
  mellinConvergent_of_isBigO_rpow
    (h.controlled.continuousOn_plumb.locallyIntegrableOn measurableSet_Ioi)
    (h.plumb_top _) (lt_add_one _) (h.plumb_zero _) (sub_one_lt _)

theorem diff_mellin_plumb : Differentiable ℂ (mellin (plumb f)) :=
  fun _ => mellin_differentiableAt_of_isBigO_rpow
    (h.controlled.continuousOn_plumb.locallyIntegrableOn measurableSet_Ioi)
    (h.plumb_top _) (lt_add_one _) (h.plumb_zero _) (sub_one_lt _)

end IsCuspForm

theorem QSeries.hasSum_plumb {a} (h : QSeries 1 f a) (ha : a 0 = 0)
    {s : ℂ} (hs : 0 < s.re) (hsum : Summable (fun n => a n / (n:ℂ)^s)) :
    HasSum (fun n => a n / (n:ℂ)^s) ((2*π:ℂ)^s / Complex.Gamma s * mellin (plumb f) s) := by
  have hpos (n : ℕ) : a n = 0 ∨ 0 < 2 * π * n := by
    rcases n with _|n
    · exact .inl ha
    · right; positivity
  have hM := hasSum_mellin (F:=plumb f) hpos hs
  refine ((hM ?_ ?_).mul_left _).congr_fun ?_
  · intro t ht
    rw [plumb, ofComplex_apply_of_im_pos (by simpa)]
    refine (h _).congr_fun fun n => ?_
    simp [Function.Periodic.qParam, ←Complex.exp_nat_mul]
    left
    congr 1
    linear_combination -(2*π*n*t:ℂ) * Complex.I_sq
  · refine (hsum.norm.div_const ((2*π)^s.re)).congr fun n => ?_
    rcases n.eq_zero_or_pos with rfl | h
    · simp [ha]
    rw [norm_div, Complex.norm_natCast_cpow_of_pos h, div_right_comm, div_div,
      ←Real.mul_rpow (by positivity) (by positivity)]
  · intro n
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    push_cast
    have hpi : (2*π:ℂ)^s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, Real.pi_ne_zero]
    have := Complex.Gamma_ne_zero_of_re_pos hs
    field_simp

open MeasureTheory

theorem IsPrimitive.deriv_plumb {F} (h : IsPrimitive f F) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (plumb F) (-2*π * plumb f y) y := by
  have hi : 0 < (I*y).im := by simpa
  convert! ((h ⟨_,hi⟩).comp _ (h:=fun y : ℂ => I*y)
    ((hasDerivAt_id' (y:ℂ)).const_mul I)).comp_ofReal using 1
  rw [plumb, ofComplex_apply_of_im_pos hi]
  linear_combination -(2*π*f ⟨_,hi⟩) * Complex.I_sq

theorem IsCuspForm.plumb_center (h : IsCuspForm (Gamma N) 2 f) :
    2 * π * mellin (plumb f) 1 = edge ∞ (0:ℚ) f := by
  obtain ⟨F,hF,-,ht⟩ := h.primitive
  rw [←cuspFilter_infty] at ht
  obtain ⟨c,hc⟩ := hF.limit h (0:ℚ)
  let g (y : ℝ) := if 0 < y then plumb F y else c
  have gc : ContinuousWithinAt g (Set.Ici 0) 0 := by
    rw [←continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,
      show g 0 = c by simp [g]]
    exact (hc.comp vertical_cusp_zero).congr'
      ((show ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y from self_mem_nhdsWithin).mono fun y hy => (_root_.ite_eq_left hy).symm)
  have gt : Tendsto g atTop (𝓝 0) :=
    (ht.comp vertical_cusp_top).congr'
      ((eventually_gt_atTop _).mono fun y hy => (_root_.ite_eq_left hy).symm)
  have gd : ∀ y ∈ Set.Ioi 0, HasDerivAt g (-2*π * plumb f y) y :=
    fun y hy => (hF.deriv_plumb hy).congr_of_eventuallyEq
      ((eventually_gt_nhds hy).mono fun x hx => _root_.ite_eq_left hx)
  have hi : IntegrableOn (plumb f) (Set.Ioi 0) := by
    simpa [MellinConvergent] using h.conv_plumb 1
  have e := integral_Ioi_of_hasDerivAt_of_tendsto gc
    (f' := fun y => -2*π * plumb f y) gd (hi.const_mul _) gt
  rw [integral_const_mul, show g 0 = c by simp [g]] at e
  rw [hF.edge_eq ht hc, mellin]
  simp only [sub_self, Complex.cpow_zero, one_smul, sub_zero]
  linear_combination -e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
