module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyHalf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereAreaStereo
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Area formulas in sphere and cylinder coordinates

Unnormalized area:
* S² longitude and height, dφ dz
* S³ exponential coordinates, sinc²χ; polar coordinates, sin²χ dχ dA;
  latitude coordinates, √(1 − z²) dz dA
* ESU exponential and stereographic coordinates (including time)

`Change` supplies the measure content as well as integral
identities. Bochner integrals require no hypotheses when using a
single integral on both sides (`Change.integral`); we give convenient
Fubini versions too. Statements with intervals use interval integrals
(`∫ x in a..b, ...`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
public section
noncomputable section

open Set Filter Matrix MeasureTheory
open scoped ENNReal ContDiff Topology

namespace sph

lemma mp_radial (n : ℕ) :
    MeasurePreserving (fun p : ℝ × sph n => p.1 • p.2.1)
      ((radialLaw (n+1)).prod (area n)) volume :=
  Round.polar.comp ((MeasurePreserving.id _).prod mp_incl)

lemma rad_smul_val {n : ℕ} {r : ℝ} (q : sph n) (hr : 0 ≤ r) :
    rad (r • q.1) = r := by
  rw [rad_smul, abs_of_nonneg hr, rad_eq_one.mpr q.2, mul_one]

lemma change_radial (n : ℕ) :
    Change (volume.prod (area n)) (Ioi 0 ×ˢ univ)
      (fun p : ℝ × sph n => p.1 • p.2.1) (fun p => p.1 ^ n) volume := by
  have mp := mp_radial n
  have cd : Continuous (fun p : ℝ × sph n => p.1 ^ n) := continuous_fst.pow n
  refine ⟨measurableSet_Ioi.prod MeasurableSet.univ,
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).continuousOn,
    ?_, fun _ hr => pow_nonneg (le_of_lt hr.1) _, cd.continuousOn, ?_⟩
  · rintro ⟨r,q⟩ ⟨hr : 0 < r,_⟩ ⟨t,p⟩ ⟨ht : 0 < t,_⟩ (he : r • q.1 = t • p.1)
    have : r = t := by
      rw [← rad_smul_val q hr.le, he, rad_smul_val p ht.le]
    subst t
    exact Prod.ext rfl (Subtype.ext (smul_right_injective _ hr.ne' he))
  · intro g mg
    have mf : Measurable (fun x : ℝ × sph n => g (x.1 • x.2.1)) := mg.comp mp.measurable
    rw [← mp.lintegral_comp mg, setLIntegral_prod
        (fun x : ℝ × sph n => ENNReal.ofReal (x.1^n) * g (x.1 • x.2.1))
        (cd.measurable.ennreal_ofReal.mul mf).aemeasurable,
      lintegral_prod _ mf.aemeasurable,
      radialLaw, lintegral_withDensity_eq_lintegral_mul _
        ((measurable_id').pow_const _).ennreal_ofReal mf.lintegral_prod_right',
      Nat.add_sub_cancel, Measure.restrict_univ]
    exact lintegral_congr fun _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

end sph

lemma IsVol.change_ae {n : ℕ} {M N : Mfd n} [MeasurableSpace M] [MeasurableSpace N]
    [BorelSpace M] [PolishSpace M] [BorelSpace N]
    {ρ : M → ℝ} {σ : N → ℝ} {μ : Measure M} {ν : Measure N}
    (hM : IsVol M ρ μ) (hN : IsVol N σ ν) {s : Set M} (hs : MeasurableSet s)
    {f : M → N} (hf : ∀ x ∈ s, CdAt M N 1 f x) (hi : InjOn f s)
    (ha : ∀ᵐ y ∂ν, y ∈ f '' s) {d : M → ℝ} (cd : ContinuousOn d s)
    (hd : ∀ x ∈ s, σ (f x) * |(jac M N f x).det| = ρ x * d x) :
    Change μ s f d ν := by
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact hM.change hN hs (fun x hx => ((hf x hx).hasJacAt le_rfl).hasJacWithinAt) hi cd hd

namespace ADS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "π" => Real.pi

/-! ### 3-sphere -/

namespace S3

lemma ae_chi : ∀ᵐ q ∂area3, chi q < π :=
  (sph.ae_stereo true).mono fun q h => by
    have : -1 < z q := lt_of_le_of_ne (z_mem q).1 fun he => h (by
      change 1 + 1 * z q = 0
      rw [← he]; norm_num)
    exact Real.arccos_lt_pi.mpr this

lemma dens_eq_abs (q : S3) : sph.dens q = |(coframe q).det| := by
  rw [sph.dens, ← coframe_gram, det_mul, det_transpose, ← sq, Real.sqrt_sq_eq_abs]

lemma change_exp :
    Change volume {x | rad x < π} exp (fun x => Real.sinc (rad x) ^ 2) area3 := by
  refine isVol_flat.change_ae sph.isVol logChart.open_target.measurableSet
    (fun x _ => cd_exp x) logChart.symm.injOn
    (ae_chi.mono fun q h => ⟨_, logChart.map_source h, exp_log h⟩)
    (((Real.continuous_sinc.comp continuous_rad).pow 2).continuousOn) ?_
  intro x _
  rw [dens_eq_abs, ← abs_mul, ← det_mul, ← expJac, expJac_det,
    abs_of_nonneg (sq_nonneg _), one_mul]

lemma integral_exp (f : S3 → E) :
    ∫ q, f q ∂area3 = ∫ x in {x | rad x < π}, Real.sinc (rad x) ^ 2 • f (exp x) :=
  change_exp.integral f

lemma change_polar :
    Change (volume.prod area2) (Ioo 0 π ×ˢ univ)
      (fun p => polar p.1 p.2) (fun p => Real.sin p.1 ^ 2) area3 := by
  have he : Ioo 0 π ×ˢ univ = Ioi 0 ×ˢ univ ∩
      (fun p : ℝ × S2 => p.1 • p.2.1) ⁻¹' {x | rad x < π} := by
    ext ⟨r,n⟩
    simp only [mem_prod, mem_univ, and_true, mem_Ioo, mem_inter_iff, mem_Ioi, mem_preimage,
      mem_ofPred_eq]
    exact and_congr_right fun hr => by rw [sph.rad_smul_val n hr.le]
  rw [he]
  refine (change_exp.comp_cut (sph.change_radial 2)).congr
    (fun p _ => polar_exp ..) (fun p hp => ?_)
  dsimp only
  rw [sph.rad_smul_val p.2 (le_of_lt hp.1.1), mul_comm, ← mul_pow, sinc_mul_self]

lemma integral_polar {f : S3 → E} (hf : Integrable f area3) :
    ∫ q, f q ∂area3 = ∫ r in (0:ℝ)..π, Real.sin r ^ 2 • ∫ u, f (polar r u) ∂area2 := by
  rw [change_polar.integral, setIntegral_prod _ ((change_polar.integrable _).mp hf),
    Measure.restrict_univ, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo]
  simp_rw [integral_smul]

private lemma arccos_image : Real.arccos '' Ioo (-1) 1 = Ioo 0 π := by
  refine subset_antisymm (image_subset_iff.mpr fun t h =>
    ⟨Real.arccos_pos.mpr h.2, Real.arccos_lt_pi.mpr h.1⟩) fun y hy => ?_
  have e := Real.arccos_cos hy.1.le hy.2.le
  exact ⟨Real.cos y, ⟨Real.arccos_lt_pi.mp (e.trans_lt hy.2), Real.arccos_pos.mp (hy.1.trans_eq e.symm)⟩, e⟩

private lemma stretch_pos {x : ℝ} (hx : x ∈ Ioo (-1) 1) : 0 < √(1-x^2) := by
  rw [← Real.sin_arccos]
  exact Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hx.2) (Real.arccos_lt_pi.mpr hx.1)

private lemma change_arccos :
    Change volume (Ioo (-1) 1) Real.arccos (fun t => 1 / √(1-t^2)) (volume.restrict (Ioo 0 π)) := by
  have h := Real.strictAntiOn_arccos.mono Ioo_subset_Icc_self
  refine ⟨measurableSet_Ioo, Real.continuous_arccos.continuousOn, h.injOn,
    fun t _ => by positivity,
    continuousOn_const.div (by fun_prop) (fun _ hx => (stretch_pos hx).ne'), ?_⟩
  intro g _
  rw [← arccos_image, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioo
    (f' := fun t => -(1 / √(1-t^2)))
    (fun t ht => (Real.hasDerivAt_arccos ht.1.ne' ht.2.ne).hasDerivWithinAt) h.antitoneOn g]
  simp only [neg_neg]

lemma change_latitude :
    Change (volume.prod area2) (Ioo (-1) 1 ×ˢ univ)
      (fun p => latitude p.2 p.1) (fun p => √(1-p.1^2)) area3 := by
  have h := change_arccos.prod (Change.ofMP
    (MeasurePreserving.id (area2.restrict univ)) MeasurableSet.univ
    continuousOn_id (injOn_id _))
  rw [Measure.prod_restrict] at h
  refine (change_polar.comp h (fun p hp =>
    ⟨arccos_image ▸ mem_image_of_mem _ hp.1, trivial⟩)).congr (fun p _ => rfl) (fun p hp => ?_)
  change _ = 1 / √(1-p.1^2) * 1 * Real.sin (Real.arccos p.1) ^ 2
  rw [mul_one, Real.sin_arccos, one_div, sq (Real.sqrt _), ← mul_assoc,
    inv_mul_cancel₀ (stretch_pos hp.1).ne', one_mul]

lemma integral_latitude {f : S3 → E} (hf : Integrable f area3) :
    ∫ q, f q ∂area3 = ∫ t in (-1:ℝ)..1, √(1-t^2) • ∫ u, f (latitude u t) ∂area2 := by
  rw [change_latitude.integral, setIntegral_prod _ ((change_latitude.integrable _).mp hf),
    Measure.restrict_univ, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]
  simp_rw [integral_smul]

lemma cd_polar_uncurry {k : ℕ∞ω} : Cd (line ×ᵐ S2) S3 k (fun p => polar p.1 p.2) :=
  fun p => cdAt_polar ((cd_fst reg_line).cm p) (cd_snd S2.reg p)

lemma cdAt_latitude {k : ℕ∞ω} {m : ℕ} {M : Mfd m} {u : M → S2} {t : M → ℝ} {x : M}
    (hu : CdAt M S2 k u x) (ht : CmAt M k t x) (h : t x ∈ Ioo (-1) 1) :
    CdAt M S3 k (fun x => latitude (u x) (t x)) x :=
  cdAt_polar (ht.postcomp (Real.contDiffAt_arccos h.1.ne' h.2.ne)) hu

lemma continuous_latitude : Continuous (fun p : ℝ × S2 => latitude p.2 p.1) := by
  have hc := (cd_polar_uncurry (k := 1)).continuous.comp
    ((Real.continuous_arccos.comp continuous_fst).prodMk continuous_snd)
  exact hc

open Metric

private lemma half_le_sinc {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : 1 / 2 ≤ Real.sinc r := by
  rcases hr.eq_or_lt with h|h
  · rw [← h, Real.sinc_zero]; norm_num
  trans 2 / π
  · rw [div_le_div_iff₀ (by norm_num : (0:ℝ)<2) Real.pi_pos]
    linarith [Real.pi_le_four]
  rw [Real.sinc_of_ne_zero h.ne', le_div_iff₀ h]
  exact Real.mul_le_sin hr (by linarith [Real.two_le_pi])

private lemma vol_cube {s : ℝ} (hs : 0 ≤ s) :
    volume.real (closedBall (0 : V 3) s) = (2*s)^3 := by
  rw [Measure.real_def, volume_pi_closedBall _ hs, ENNReal.toReal_prod]
  simp_rw [← Measure.real_def, Real.volume_real_closedBall hs]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma area_closedBall (p : S3) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    area3.real (closedBall p r) ∈ Icc (r^3/4) (512*r^3) := by
  let t := (· * p) ⁻¹' closedBall p r
  let s := {x | rad x < π} ∩ exp ⁻¹' t
  let F := fun x : V 3 => Real.sinc (rad x) ^ 2
  have mp := area_mp_mul_right p
  have hg := change_exp.cut (t := t) (mp.measurable measurableSet_closedBall)
  have hf : Continuous F := (Real.continuous_sinc.comp continuous_rad).pow _
  have he := hg.integral (fun _ => (1:ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at he
  have e : area3.real t = area3.real (closedBall p r) :=
    congrArg ENNReal.toReal (mp.measure_preimage measurableSet_closedBall.nullMeasurableSet)
  rw [← e, he]
  change (∫ x in s, F x) ∈ _
  have ch (x) : rad ((exp x).1 - oneQ) = rad ((exp x * p).1 - p.1) := by
    simpa only [one_mul, val_one] using (chord_right (exp x) 1 p).symm
  have h₁ (x : V 3) (hx : x ∈ closedBall 0 (r/2)) : rad x ≤ r := by
    rw [mem_closedBall, dist_zero_right] at hx
    have hc : √((3:ℕ):ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    exact (rad_le _).trans ((mul_le_mul hc hx (norm_nonneg _) (by norm_num)).trans (by linarith))
  have si : closedBall 0 (r/2) ⊆ s := by
    intro x hx
    have hxr := h₁ x hx
    refine ⟨hxr.trans_lt (by linarith [Real.two_le_pi]), ?_⟩
    change dist (exp x * p).1 p.1 ≤ r
    rw [dist_eq_norm]
    refine (norm_le_rad _).trans ?_
    rw [← ch]
    exact (chord_exp_le x).trans hxr
  have so : s ⊆ closedBall 0 (4*r) := by
    intro x hx
    have h : ‖(exp x * p).1 - p.1‖ ≤ r := by rw [← dist_eq_norm]; exact hx.2
    have hc : √((4:ℕ):ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have ha := (rad_le _).trans (mul_le_mul hc h (norm_nonneg _) (by norm_num))
    rw [← ch] at ha
    rw [mem_closedBall, dist_zero_right]
    linarith only [ha, norm_le_rad x, chord_exp_ge x (le_of_lt hx.1)]
  have fi (s) : IntegrableOn F (closedBall 0 s) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have ci (s c) : IntegrableOn (fun _ => (c:ℝ)) (closedBall (0:V 3) s) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  have nn (t : Set (V 3)) : 0 ≤ᵐ[volume.restrict t] F :=
    .of_forall fun _ => sq_nonneg _
  constructor
  · calc
      _ = ∫ _x in closedBall (0:V 3) (r/2), (1/2:ℝ)^2 := by
        rw [setIntegral_const, vol_cube (by positivity), smul_eq_mul]; ring
      _ ≤ ∫ x in closedBall 0 (r/2), F x :=
        setIntegral_mono_on (ci ..) (fi _) measurableSet_closedBall fun x hx =>
          pow_le_pow_left₀ (by norm_num) (half_le_sinc (rad_nonneg _) ((h₁ x hx).trans hr')) _
      _ ≤ _ := setIntegral_mono_set ((fi _).mono_set so) (nn _) (Eventually.of_forall si)
  · calc
      _ ≤ ∫ x in closedBall 0 (4*r), F x :=
        setIntegral_mono_set (fi _) (nn _) (Eventually.of_forall so)
      _ ≤ ∫ _x in closedBall (0:V 3) (4*r), (1:ℝ)^2 :=
        setIntegral_mono_on (fi _) (ci ..) measurableSet_closedBall fun x _ =>
          sq_le_sq.mpr (by rw [abs_one]; exact Real.abs_sinc_le_one _)
      _ = _ := by rw [setIntegral_const, vol_cube (by positivity), smul_eq_mul]; ring

end S3

/-! ### Cylinder -/

namespace ESU

lemma isVol : IsVol ESU (fun p => 1 * sph.dens p.2) volESU :=
  isVol_line.prod sph.isVol

lemma ae_chi : ∀ᵐ p ∂volESU, chi p < π :=
  Measure.quasiMeasurePreserving_snd.ae S3.ae_chi

lemma change_exp :
    Change volume {x | rad (space x) < π} exp
      (fun x => Real.sinc (rad (space x)) ^ 2) volESU := by
  have c := (cm_space (k := 0)).continuous
  refine isVol_flat.change_ae isVol logChart.open_target.measurableSet
    (fun x _ => cd_exp x) logChart.symm.injOn
    (ae_chi.mono fun q h => ⟨_, logChart.map_source h, exp_log h⟩)
    (((Real.continuous_sinc.comp (continuous_rad.comp c)).pow 2).continuousOn) ?_
  intro x _
  unfold exp
  rw [one_mul, one_mul, jac_of_space (S3.cd_exp (space x)), spatialBlock_det]
  dsimp only
  rw [S3.dens_eq_abs, ← abs_mul, ← det_mul, ← S3.expJac, S3.expJac_det, abs_of_nonneg (sq_nonneg _)]

lemma change_stereo :
    Change volume univ stereo.symm
      (fun x => sph.factor (space x) ^ 3) volESU := by
  have ae : ∀ᵐ q ∂volESU, q ∈ stereo.source := by
    have h : ∀ᵐ q ∂volESU, q.2 ∈ (sph.stereo true).source :=
      Measure.quasiMeasurePreserving_snd.ae (sph.ae_stereo true)
    refine h.mono fun q h => mem_stereo.mpr ?_
    change 1 + 1 * z q ≠ 0 at h
    rwa [one_mul] at h
  have c := (cm_space (k := 0)).continuous
  rw [← stereo_target]
  refine isVol_flat.change_ae isVol stereo.open_target.measurableSet
    (fun x _ => cd_stereo_symm x) stereo.symm.injOn
    (ae.mono fun q h => ⟨_, stereo.map_source h, stereo.left_inv h⟩)
    ((((sph.contDiff_factor 1).continuous.comp c).pow 3).continuousOn) ?_
  intro x _
  rw [one_mul, one_mul, funext stereo_symm,
    jac_of_space (sph.cd_stereo_symm true 1 (space x)), spatialBlock_det]
  exact sph.dens_stereo true (space x)

end ESU

/-! ### Rotation averaging -/

namespace S2

lemma exists_rotate (u v : S2) : ∃ q : S3, rotate q u = v := by
  have aux (a b : S2) (hab : a.1 + b.1 ≠ 0) : ∃ q : S3, rotate q a = b := by
    let q : S3 := ⟨packQ (dir (a.1 + b.1)) 0, by
      rw [dot_packQ, rad_eq_one.mp (rad_dir hab), mul_zero, add_zero]⟩
    have h : mulQ q.1 (packQ a.1 0) = mulQ (packQ b.1 0) q.1 := by
      dsimp only [q]
      rw [mulQ_mul_pure, mulQ_mul_pure, dir, smul_cross3, cross3_smul,
        add_cross3, cross3_add, cross3_self, cross3_self, zero_add, add_zero,
        smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, a.2, b.2, add_comm 1]
    refine ⟨q, Subtype.ext ?_⟩
    change S3.rotate q *ᵥ a.1 = _
    rw [S3.rotate_mulVec, S3.adj, h, mulQ_assoc, S3.mulQ_inv_right, mulQ_one, imQ_packQ]
  obtain ⟨b, hb, hb'⟩ := ((prob2.ae_ne (-u)).and (prob2.ae_ne (-v))).exists
  obtain ⟨q, hq⟩ := aux u b (fun e => hb (Subtype.ext (add_eq_zero_iff_neg_eq.mp e).symm))
  obtain ⟨p, hp⟩ := aux b v (fun e => hb' (Subtype.ext (add_eq_zero_iff_eq_neg.mp e)))
  exact ⟨p*q, by rw [rotate_mul, hq, hp]⟩

lemma prob_mp_spin (u : S2) : MeasurePreserving (fun q => rotate q u) prob3 prob2 := by
  have m := (cd_spin (k := 0) u).continuous.measurable
  refine ⟨m, (Measure.ext_iff_lintegral prob2).mpr fun f mf => ?_⟩
  have h : Measurable (fun q => f (rotate q u)) := mf.comp m
  have hd : Cd (S2 ×ᵐ S3) S2 0 (fun p => rotate p.2 p.1) :=
    (cd_snd S3.reg).rotateS2 (cd_fst reg)
  rw [lintegral_map mf m]
  calc
    _ = ∫⁻ _v, ∫⁻ q, f (rotate q u) ∂prob3 ∂prob2 := by rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ v, ∫⁻ q, f (rotate q v) ∂prob3 ∂prob2 := by
      refine lintegral_congr fun v => ?_
      obtain ⟨p,rfl⟩ := exists_rotate u v
      simp_rw [← rotate_mul]
      exact ((S3.prob_mp_mul_right p).lintegral_comp h).symm
    _ = ∫⁻ q, ∫⁻ v, f (rotate q v) ∂prob2 ∂prob3 :=
      lintegral_lintegral_swap (mf.comp hd.continuous.measurable).aemeasurable
    _ = _ := by
      simp_rw [(prob_mp_rotate _).lintegral_comp mf]
      rw [lintegral_const, measure_univ, mul_one]

/-! ### Longitude -/

lemma longitude_z (φ : ℝ) {z : ℝ} (hz : z ∈ Icc (-1) 1) :
    (longitude φ z).1 2 = z := by
  change min 1 (max (-1) z) = z
  rw [max_eq_right hz.1, min_eq_right hz.2]

lemma continuous_longitude : Continuous (fun x : ℝ × ℝ => longitude x.1 x.2) := by
  apply Continuous.subtype_mk
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, arr3_0, arr3_1, arr3_2] <;>
    fun_prop

lemma cdAt_longitude {k : ℕ∞ω} (φ : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1) 1) :
    CdAt (line ×ᵐ line) S2 k (fun x => longitude x.1 x.2) (φ,z) := by
  apply sph.cdAt_iff_incl.mpr
  apply (cdAt_iff_contDiffAt (line ×ᵐ line) (flat 3)).mpr
  let x := (φ,z)
  have hφ : ContDiffAt ℝ k Prod.fst x := contDiffAt_fst
  have hz' : ContDiffAt ℝ k Prod.snd x := contDiffAt_snd
  have h := (contDiffAt_const (c := (1:ℝ)) |>.sub (hz'.pow 2)).sqrt
    (Real.sqrt_pos.mp (S3.stretch_pos hz)).ne'
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h.mul hφ.cos
  · exact h.mul hφ.sin
  · exact hz'.congr_of_eventuallyEq
      ((continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hz)).mono
        fun _ ht => longitude_z _ (Ioo_subset_Icc_self ht))

lemma hasDerivAt_longitude_left (φ z : ℝ) :
    HasDerivAt (fun θ => (longitude θ z).1)
      (arr3 (√(1-z^2) * - Real.sin φ) (√(1-z^2) * Real.cos φ) 0) φ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos φ).const_mul _
  · exact (Real.hasDerivAt_sin φ).const_mul _
  · exact hasDerivAt_const _ _

lemma hasDerivAt_longitude_right (φ : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1) 1) :
    HasDerivAt (fun t => (longitude φ t).1)
      (arr3 (-z / √(1-z^2) * Real.cos φ) (-z / √(1-z^2) * Real.sin φ) 1) z := by
  have h : HasDerivAt (fun t => √(1-t^2)) (-z / √(1-z^2)) z := by
    refine (((hasDerivAt_const _ (1:ℝ)).sub ((hasDerivAt_id' z).pow 2)).sqrt
      (Real.sqrt_pos.mp (S3.stretch_pos hz)).ne').congr_deriv ?_
    dsimp
    ring
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact h.mul_const _
  · exact h.mul_const _
  · exact (hasDerivAt_id' z).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun _ ht => longitude_z _ (Ioo_subset_Icc_self ht))

lemma dens_longitude (φ : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1) 1) :
    sph.dens (longitude φ z) *
      |(jac (line ×ᵐ line) S2 (fun x => longitude x.1 x.2) (φ,z)).det| = 1 := by
  let J := jac (line ×ᵐ line) S2 (fun x => longitude x.1 x.2) (φ,z)
  let M := sph.frame (longitude φ z) * J
  let c := Real.cos φ
  let s := Real.sin φ
  let R := √(1-z^2)
  let a := arr3 (R * -s) (R*c) 0
  let b := arr3 (-z/R*c) (-z/R*s) 1
  have rp : R ≠ 0 := (S3.stretch_pos hz).ne'
  have rsq : R^2 = 1-z^2 := Real.sq_sqrt (Real.sqrt_pos.mp (S3.stretch_pos hz)).le
  have cs : c^2 + s^2 = 1 := Real.cos_sq_add_sin_sq φ
  have act (v : V 1 × V 1) :
      M *ᵥ vprod 1 1 v = v.1 0 • a + v.2 0 • b := by
    have h := cdAt_longitude (k := 1) φ hz
    have hm := jac_mulVec_vprod (sph.cdAt_iff_incl.mp h) v
    rw [jac_mulVec_eq_mderiv, jac_mulVec, jac_mulVec,
      fderiv_eq_smul_deriv, fderiv_eq_smul_deriv] at hm
    dsimp only [Function.comp_apply] at hm
    unfold M J
    rw [← mulVec_mulVec, sph.frame_jac h]
    unfold a b c s R
    rw [← (hasDerivAt_longitude_left φ z).deriv, ← (hasDerivAt_longitude_right φ hz).deriv]
    exact hm
  have aa : a ⬝ᵥ a = R^2 := by
    simp only [a, dotProduct, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2]
    linear_combination R^2 * cs
  have bb : b ⬝ᵥ b = (R^2)⁻¹ := by
    simp only [b, dotProduct, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2]
    field_simp
    linear_combination z^2 * cs + rsq
  have ab : a ⬝ᵥ b = 0 := by
    simp only [a, b, dotProduct, Fin.sum_univ_three, arr3_0, arr3_1, arr3_2]
    ring
  have ba := (dotProduct_comm b a).trans ab
  have d : (Mᵀ * M).det = 1 := by
    rw [det_of_vprod_dot (m := 1) (n := 1) _
      (R^2 • (1 : Mat 1 1)) ((R^2)⁻¹ • (1 : Mat 1 1))]
    · simp only [det_smul, Fintype.card_fin, pow_one, det_one, mul_one]
      exact mul_inv_cancel₀ (pow_ne_zero _ rp)
    intro v w
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, act, act,
      smul_mulVec, one_mulVec, smul_mulVec, one_mulVec]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      aa, bb, ab, ba, smul_eq_mul]
    simp only [dotProduct, Fin.sum_univ_one]
    ring
  unfold M at d
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sph.frame _)ᵀ,
    ← sph.round, det_mul, det_mul, det_transpose, mul_comm (det J),
    mul_assoc, ← sq] at d
  rw [sph.dens, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul' _ (sq_nonneg _), d, Real.sqrt_one]

lemma injOn_longitude (α : ℝ) :
    InjOn (fun p => longitude p.1 p.2) (Ioc α (α+2*π) ×ˢ Ioo (-1) 1) := by
  rintro ⟨x,z⟩ ⟨⟨hx, hx'⟩,hz⟩ ⟨y,t⟩ ⟨⟨hy, hy'⟩,ht⟩ (h : longitude x z = longitude y t)
  have he : z = t := by
    dsimp only at hz ht
    rw [← longitude_z x (Ioo_subset_Icc_self hz), h, longitude_z y (Ioo_subset_Icc_self ht)]
  subst t
  have hc : Real.cos x = Real.cos y :=
    mul_left_cancel₀ (S3.stretch_pos hz).ne' (congrArg (fun p => p.1 0) h)
  have hs : Real.sin x = Real.sin y :=
    mul_left_cancel₀ (S3.stretch_pos hz).ne' (congrArg (fun p => p.1 1) h)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (x-y)).mp (by
    rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq])
  have pp : 0 < 2 * π := by positivity
  dsimp only at hx hy hx' hy'
  have hl : -1 < n := by
    have : (-1:ℝ) < n := (mul_lt_mul_iff_left₀ pp).mp (by linarith)
    exact_mod_cast this
  have hh : n < 1 := by
    have : (n:ℝ) < 1 := (mul_lt_mul_iff_left₀ pp).mp (by linarith)
    exact_mod_cast this
  rw [show n = 0 by omega, Int.cast_zero, zero_mul] at hn
  rw [sub_eq_zero.mp hn.symm]

lemma change_longitude (α : ℝ) :
    Change (volume.prod volume) (Ioc α (α+2*π) ×ˢ Ioo (-1) 1)
      (fun p => longitude p.1 p.2) (fun _ => 1) area2 := by
  have h := (isVol_line.prod isVol_line).change sph.isVol
    (measurableSet_Ioc.prod measurableSet_Ioo)
    (fun x hx => ((cdAt_longitude x.1 hx.2).hasJacAt le_rfl).hasJacWithinAt) (injOn_longitude α)
    (d := fun _ => 1) continuousOn_const (D := jac (line ×ᵐ line) S2 _)
    (fun x hx => by rw [dens_longitude x.1 hx.2, one_mul, one_mul])
  let s := (fun p => longitude p.1 p.2) '' (Ioc α (α+2*π) ×ˢ Ioo (-1) 1)
  suffices area2.restrict s = area2 by rw [← this]; exact h
  apply Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self
  have m := h.lintegral (fun _ => 1)
  simp only [ENNReal.ofReal_one, one_mul, setLIntegral_one] at m
  rw [Measure.restrict_apply_univ]
  unfold s
  rw [m, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo, sph.area_two,
    add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma mp_longitude (α : ℝ) :
    MeasurePreserving (fun p => longitude p.1 p.2)
      ((volume.restrict (Ioc α (α+2*π))).prod (volume.restrict (Ioo (-1) 1))) area2 := by
  rw [Measure.prod_restrict]
  have h := (change_longitude α).mp continuous_longitude.measurable measurable_const
  simpa using h

lemma integral_longitude {f : S2 → E} (hf : Integrable f area2) (α : ℝ) :
    ∫ q, f q ∂area2 = ∫ φ in α..α+2*π, ∫ z in (-1:ℝ)..1, f (longitude φ z) := by
  rw [(change_longitude α).integral, setIntegral_prod _ (((change_longitude α).integrable _).mp hf),
    intervalIntegral.integral_of_le (le_add_of_nonneg_right (by positivity))]
  simp_rw [one_smul, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]

lemma area_mp_height :
    MeasurePreserving (fun q : S2 => q.1 2) area2
      (ENNReal.ofReal (2*π) • volume.restrict (Ioo (-1) 1)) := by
  have h := mp_longitude 0
  rw [zero_add] at h
  have m : Measurable (fun q : S2 => q.1 2) :=
    (measurable_pi_apply 2).comp measurable_subtype_coe
  refine ⟨m, ?_⟩
  rw [← h.map_eq, Measure.map_map m h.measurable, Measure.map_congr (g := Prod.snd),
    Measure.map_snd_prod, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)).mono
    fun p hp => longitude_z _ (Ioo_subset_Icc_self hp.2)

lemma prob_mp_height :
    MeasurePreserving (fun q : S2 => q.1 2) prob2
      (ENNReal.ofReal (1/2) • volume.restrict (Ioo (-1) 1)) := by
  have h := area_mp_height.smul_measure (area2 univ)⁻¹
  have e : (area2 univ)⁻¹ * ENNReal.ofReal (2*π) = ENNReal.ofReal (1/2) := by
    rw [sph.area_two, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [smul_smul, e] at h
  exact h

lemma area_mp_neg : MeasurePreserving (fun q : S2 => -q) area2 area2 :=
  sph.mp_orthogonal (-LinearMap.id) (fun x => rad_neg x) (fun _ => rfl)

lemma prob_mp_neg : MeasurePreserving (fun q : S2 => -q) prob2 prob2 :=
  area_mp_neg.smul_measure _

end S2

/-! ### Hemisphere -/

namespace S3

lemma measurableSet_hemi : MeasurableSet {q | 0 ≤ z q} :=
  (cm_z (k := 0)).continuous.measurable measurableSet_Ici

lemma change_polar_half :
    Change (volume.prod area2) (Ioc 0 (π/2) ×ˢ univ)
      (fun p => polar p.1 p.2) (fun p => Real.sin p.1 ^ 2)
      (area3.restrict {q | 0 ≤ z q}) := by
  convert change_polar.cut measurableSet_hemi using 1
  ext ⟨r,n⟩
  simp only [mem_prod, mem_univ, and_true, mem_Ioc, mem_inter_iff, mem_Ioo, mem_preimage,
    mem_ofPred_eq, z_polar]
  have h₂ := half_lt_self Real.pi_pos
  have h : π/2 ∈ Icc 0 π := ⟨by positivity, h₂.le⟩
  constructor
  · rintro ⟨hr, hr'⟩
    refine ⟨⟨hr, hr'.trans_lt h₂⟩, ?_⟩
    rw [← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hr.le, hr'.trans h₂.le⟩ h hr'
  · rintro ⟨hr, hc⟩
    exact ⟨hr.1, (Real.strictAntiOn_cos.le_iff_ge h ⟨hr.1.le, hr.2.le⟩).mp
      (Real.cos_pi_div_two.trans_le hc)⟩

lemma change_latitude_half :
    Change (volume.prod area2) (Ico 0 1 ×ˢ univ)
      (fun p => latitude p.2 p.1) (fun p => √(1-p.1^2))
      (area3.restrict {q | 0 ≤ z q}) := by
  convert change_latitude.cut measurableSet_hemi using 1
  ext ⟨r,n⟩
  simp only [mem_prod, mem_univ, and_true, mem_Ico, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨hr, hr'⟩
    have h : r ∈ Ioo (-1) 1 := ⟨by linarith, hr'⟩
    exact ⟨h, by rwa [z_latitude n (Ioo_subset_Icc_self h)]⟩
  · rintro ⟨hr, hz⟩
    rw [z_latitude n (Ioo_subset_Icc_self hr)] at hz
    exact ⟨hz, hr.2⟩

lemma integral_polar_half {f : S3 → E} (hf : IntegrableOn f {q | 0 ≤ z q} area3) :
    ∫ q in {q | 0 ≤ z q}, f q ∂area3 =
    ∫ r in (0:ℝ)..π/2, Real.sin r ^ 2 • ∫ u, f (polar r u) ∂area2 := by
  rw [change_polar_half.integral, setIntegral_prod _ ((change_polar_half.integrable _).mp hf),
    Measure.restrict_univ, intervalIntegral.integral_of_le (by positivity)]
  simp_rw [integral_smul]

lemma integral_latitude_half {f : S3 → E} (hf : IntegrableOn f {q | 0 ≤ z q} area3) :
    ∫ q in {q | 0 ≤ z q}, f q ∂area3 =
    ∫ t in (0:ℝ)..1, √(1-t^2) • ∫ u, f (latitude u t) ∂area2 := by
  rw [change_latitude_half.integral,
    setIntegral_prod _ ((change_latitude_half.integrable _).mp hf),
    Measure.restrict_univ, intervalIntegral.integral_of_le (by norm_num),
    integral_Ico_eq_integral_Ioc]
  simp_rw [integral_smul]

end S3
end ADS

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
