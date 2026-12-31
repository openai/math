module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereArea
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVolume
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar

/-!
# Round area and stereographic coordinates

The true (unnormalised) area on the sphere is the volume measure of its
round metric. Proved in every dimension, including dimension zero, by
computing the Jacobian in shell coordinates. We specialize change of
variables to a single chart (covering a.e. in positive dimension).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ}

def dens (q : sph n) : ℝ := Real.sqrt (round q).det

lemma dens_eq (q : sph n) : dens q = denom (side q) q.1 ^ n := by
  rw [dens, round_eq, det_smul, det_one, mul_one, Fintype.card_fin,
    pow_right_comm]
  exact Real.sqrt_sq (pow_nonneg (zero_le_one.trans (denom_side q)) _)

lemma dens_pos (q : sph n) : 0 < dens q := by
  rw [dens_eq]
  exact pow_pos (zero_lt_one.trans_le (denom_side q)) _

lemma dens_stereo (b : Bool) (x : V n) :
    dens ((stereo b).symm x) *
      |(jac (flat n) (sph n) (stereo b).symm x).det| = factor x ^ n := by
  have h := congrArg Matrix.det (round_in_stereo b x)
  rw [det_mul, det_mul, det_transpose, det_smul, det_one, mul_one,
    Fintype.card_fin, pow_right_comm, mul_comm _ (round _).det,
    mul_assoc, ← sq] at h
  apply_fun Real.sqrt at h
  rwa [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (pow_nonneg (factor_pos x).le _)] at h

private lemma dot_param (b : Bool) (y : V n) : param b y ⬝ᵥ param b y = 1 :=
  ((stereo b).symm y).2

private lemma dot_param_fd (b : Bool) (y v : V n) :
    param b y ⬝ᵥ fderiv ℝ (param b) y v = 0 := by
  rw [← frame_jac_stereo_symm, ← mulVec_mulVec]
  exact dot_frame ((stereo b).symm y) _

lemma me_stereo_symm (b : Bool) : MeasurableEmbedding (stereo (n := n) b).symm := by
  have hi : Function.Injective (stereo (n := n) b).symm :=
    fun _ _ => (stereo b).symm.injOn trivial trivial
  exact (continuous_stereo_symm b).measurableEmbedding hi

private def shell (b : Bool) (p : V n × ℝ) : V (n+1) :=
  p.2 • param b p.1

private lemma cd_shell (b : Bool) : Cd (flat n ×ᵐ line) (flat (n+1)) 1 (shell b) :=
  (cd_snd line.reg_one).smul (((cd_incl 1).comp (cd_stereo_symm b 1)).comp
    (cd_fst (flat n).reg_one))

private lemma shell_mulVec (b : Bool) (x : V n) (r : ℝ) (v : V n × V 1) :
    jac (flat n ×ᵐ line) (flat (n+1)) (shell b) (x,r) *ᵥ vprod n 1 v =
      r • fderiv ℝ (param b) x v.1 + v.2 0 • param b x := by
  rw [jac_mulVec_vprod (cd_shell b _), jac_flat_mulVec, jac_mulVec]
  have hd := (contDiff_param b 1).differentiable one_ne_zero x
  congr 1
  · change fderiv ℝ (r • param b) x v.1 = _
    rw [fderiv_const_smul hd]; rfl
  · change fderiv ℝ (fun t => id t • param b x) r (v.2 0) = _
    rw [fderiv_smul_const differentiableAt_id, fderiv_id]
    rfl

private lemma shell_det (b : Bool) (x : V n) {r : ℝ} (hr : 0 ≤ r) :
    |(jac (flat n ×ᵐ line) (flat (n+1)) (shell b) (x,r)).det| =
      (factor x * r)^n := by
  apply (sq_eq_sq₀ (abs_nonneg _) (pow_nonneg (mul_nonneg (factor_pos _).le hr) _)).mp
  let J := jac (flat n ×ᵐ line) (flat (n+1)) (shell b) (x,r)
  have h : (Jᵀ * J).det = (J.det)^2 := by rw [det_mul, det_transpose, sq]
  rw [sq_abs, ← h]
  rw [det_of_vprod_dot (m := n) (n := 1) _ ((factor x * r)^2 • (1 : Mat n n)) 1]
  · rw [det_smul, det_one, det_one, Fintype.card_fin, mul_one, mul_one, pow_right_comm]
  intro v w
  have hl : v.2 ⬝ᵥ w.2 = v.2 0 * w.2 0 := by simp [dotProduct]
  unfold J
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    shell_mulVec, shell_mulVec, one_mulVec, smul_mulVec, one_mulVec, hl]
  rw [add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [dotProduct_smul, smul_dotProduct, dot_fderiv_param, dot_param_fd,
    dot_param, smul_eq_mul]
  rw [dotProduct_comm (fderiv ℝ (param b) x v.1) (param b x), dot_param_fd]
  ring

private lemma rad_shell (b : Bool) (x : V n) {r : ℝ} (hr : 0 < r) :
    rad (shell b (x,r)) = r := by
  rw [shell, rad_smul, abs_of_pos hr, rad_eq_one.mpr (dot_param b x), mul_one]

private lemma dir_shell (b : Bool) (x : V n) {r : ℝ} (hr : 0 < r) :
    dir (shell b (x,r)) = incl ((stereo b).symm x) := by
  rw [shell, dir_smul hr, dir, rad_eq_one.mpr (dot_param b x), inv_one, one_smul]
  rfl

private lemma inj_shell (b : Bool) (s : Set (V n)) :
    InjOn (shell b) (s ×ˢ Ioo 0 1) := by
  rintro ⟨x,r⟩ ⟨_,hr,_⟩ ⟨y,t⟩ ⟨_,ht,_⟩ h
  have hxy := congrArg dir h
  rw [dir_shell b x hr, dir_shell b y ht] at hxy
  have he := congrArg rad h
  rw [rad_shell b x hr, rad_shell b y ht] at he
  exact Prod.ext ((me_stereo_symm b).injective (me_incl.injective hxy)) he

private lemma image_shell (b : Bool) (s : Set (V n)) :
    shell b '' (s ×ˢ Ioo 0 1) =
      (fun x => (rad x, dir x)) ⁻¹' (Ioo 0 1 ×ˢ (incl '' ((stereo b).symm '' s))) := by
  ext z
  rw [mem_preimage, mem_prod]
  constructor
  · rintro ⟨⟨x,r⟩,⟨hx,hr⟩,rfl⟩
    rw [rad_shell b x hr.1, dir_shell b x hr.1]
    exact ⟨hr, mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
  · rintro ⟨hr,_,⟨x,hx,rfl⟩,h⟩
    refine ⟨(x,rad z), ⟨hx,hr⟩, ?_⟩
    change rad z • incl ((stereo b).symm x) = z
    rw [h, rad_smul_dir]

lemma area_image_stereo (b : Bool) {s : Set (V n)} (hs : MeasurableSet s) :
    area n ((stereo b).symm '' s) =
      ∫⁻ x in s, ENNReal.ofReal (factor x ^ n) := by
  let c := radialLaw (n+1) (Ioo 0 1)
  have cval : c = ENNReal.ofReal ((1:ℝ)^(n+1) / (n+1 : ℕ)) := by
    refine Eq.trans ?_ (Round.radial_Iio zero_le_one)
    exact measure_congr (Round.radial_ae.mono fun x hx =>
      propext (show x ∈ Ioo (0:ℝ) 1 ↔ x ∈ Iio 1 from and_iff_right hx))
  have cint : c = ∫⁻ r in Ioo (0:ℝ) 1, ENNReal.ofReal (r ^ n) := by
    unfold c radialLaw
    rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left Ioo_subset_Ioi_self, Nat.add_sub_cancel]
  have c0 : c ≠ 0 := by rw [cval]; positivity
  have ct : c ≠ ⊤ := by rw [cval]; exact ENNReal.ofReal_ne_top
  let w := s ×ˢ Ioo (0:ℝ) 1
  have ms := me_incl.measurableSet_image' ((me_stereo_symm b).measurableSet_image' hs)
  let d := fun p : V n × ℝ => (factor p.1 * p.2)^n
  have cd : Continuous d :=
    (((contDiff_factor 1).continuous.comp continuous_fst).mul continuous_snd).pow _
  apply (ENNReal.mul_right_inj c0 ct).mp
  calc
    _ = volume (shell b '' w) := by
      rw [area_apply, image_shell, Round.split.measure_preimage
        (measurableSet_Ioo.prod ms).nullMeasurableSet, Measure.prod_prod]
    _ = ∫⁻ p in w, ENNReal.ofReal (d p) ∂(volume.prod volume) := by
      have h := (isVol_flat.prod isVol_line).lintegral_image isVol_flat
        (hs.prod measurableSet_Ioo)
        (fun p _ => ((cd_shell b p).hasJacAt le_rfl).hasJacWithinAt) (inj_shell b s)
        (d := d) (fun (x,r) hp => by simp only [shell_det b x hp.2.1.le, one_mul, d])
        (fun _ => 1)
      simpa only [setLIntegral_one, mul_one] using h
    _ = _ := by
      rw [setLIntegral_prod _ cd.measurable.ennreal_ofReal.aemeasurable,
        ← lintegral_const_mul' _ _ ct]
      refine setLIntegral_congr_fun hs fun x _ => ?_
      rw [mul_comm c, cint, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun r => by
        rw [← ENNReal.ofReal_mul (pow_nonneg (factor_pos _).le _), ← mul_pow]

lemma mp_stereo_symm' (b : Bool) :
    MeasurePreserving (stereo b).symm
      (volume.withDensity fun x => ENNReal.ofReal (factor x ^ n))
      ((area n).restrict (stereo b).source) := by
  have m := (me_stereo_symm (n := n) b).measurable
  refine ⟨m, ?_⟩
  ext t ht
  rw [Measure.map_apply m ht, Measure.restrict_apply ht,
    withDensity_apply _ (m ht), ← area_image_stereo b (m ht),
    image_preimage_eq_inter_range, range_stereo_symm]

lemma change_stereo' (b : Bool) :
    Change volume univ (stereo b).symm (fun x => factor x ^ n)
      ((area n).restrict (stereo b).source) := by
  have hd : Continuous (fun x : V n => factor x ^ n) := (contDiff_factor (n := n) 1).continuous.pow n
  refine ⟨MeasurableSet.univ, (continuous_stereo_symm b).continuousOn,
    (me_stereo_symm b).injective.injOn, fun x _ => pow_nonneg (factor_pos x).le _,
    hd.continuousOn, ?_⟩
  intro g hg
  rw [← (mp_stereo_symm' b).lintegral_comp hg,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), Measure.restrict_univ]
  rfl

lemma isVol : IsVol (sph n) dens (area n) := by
  refine .of_chart dens_pos fun p => ?_
  rw [chart, stereo_target]
  exact (change_stereo' _).congr (fun _ _ => rfl) fun x _ => dens_stereo _ x

section PositiveDimension
variable [NeZero n]

lemma ae_stereo (b : Bool) : ∀ᵐ x ∂area n, x ∈ (stereo b).source := by
  exact ((area n).ae_ne _).mono fun x => (mem_stereo_iff_ne_pole b x).mpr

lemma mp_stereo_symm (b : Bool) :
    MeasurePreserving (stereo b).symm
      (volume.withDensity fun x => ENNReal.ofReal (factor x ^ n))
      (area n) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_stereo (n := n) b)]
  exact mp_stereo_symm' b

lemma change_stereo (b : Bool) :
    Change volume univ (stereo b).symm (fun x => factor x ^ n) (area n) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_stereo (n := n) b)]
  exact change_stereo' b

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_stereo (b : Bool) (f : sph n → E) :
    ∫ q, f q ∂area n = ∫ x, factor x ^ n • f ((stereo b).symm x) := by
  rw [(change_stereo b).integral, Measure.restrict_univ]

lemma integrable_stereo (b : Bool) (f : sph n → E) :
    Integrable f (area n) ↔ Integrable (fun x => factor x ^ n • f ((stereo b).symm x)) := by
  rw [(change_stereo b).integrable, integrableOn_univ]

end PositiveDimension

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.sph
