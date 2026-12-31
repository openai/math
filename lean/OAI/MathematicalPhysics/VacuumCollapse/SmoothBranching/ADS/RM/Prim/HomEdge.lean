module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim.HomConstant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Osc.CapsHomOsc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsHomLag
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU

/-!
# Velocity and the leading symbol

Homotopy in ADS `xlocal`. We take Lag kernels with prescribed short-lag
value: a contraction times a velocity density. Here we compute its Abel
symbol in terms of a vector h. This vector is smooth at nonzero
frequencies; it is real when the denominator stays away from zero
on velocity support.

Both wall reflections (wall and inversion in our notation) act on
velocity by the same orthogonal transformation. We check compatibility
with the lag geometry and its wall-transversality. Also the averaging
and fiber algebra for the reflection step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open CEFE Action
open scoped Topology ContDiff Matrix ComplexConjugate
open scoped FastInstances FastInstances.Normed

variable {μ : S3 → V 3 → ℝ}

theorem density_comp (h : Lag.Density μ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → S3} {v : X → V 3} {x}
    (hf : ContDiffAt ℝ ∞ (sph.incl ∘ f) x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun y => μ (f y) (v y)) x := by
  simpa only [Function.comp_def, sph.toSph_incl] using
    (h.smooth (f x) (v x)).comp x (hf.prodMk hv)

theorem density_cd (h : Lag.Density μ) (q) : ContDiff ℝ ∞ (μ q) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    density_comp (f := fun _ => q) h contDiffAt_const contDiffAt_id

public theorem density_compact (h : Lag.Density μ) (q) : HasCompactSupport (μ q) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_rad_le (1 / 16)) (fun _ => h.supp)

public theorem density_integrable (h : Lag.Density μ) (q) : Integrable (μ q) :=
  (density_cd h q).continuous.integrable_of_hasCompactSupport (density_compact h q)

theorem cd_incl_to {x : V 4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (sph.incl ∘ sph.toSph) x :=
  (contDiffAt_dir hx).congr_of_eventuallyEq (sph.eventually_incl_toSph hx)

theorem dot_ray (ζ : V 4) (v) : ζ ⬝ᵥ vecT 1 v = ζ 0 + space ζ ⬝ᵥ v := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp
  rw [dotProduct]
  exact Finset.sum_congr rfl fun i _ => by fin_cases i <;> rfl

theorem ray_ne {ζ : V 4} (hζ : ζ ≠ 0) (ht : rad (space ζ) ≤ 2 * |ζ 0|)
    {v} (hv : Lag.slow v) : ζ ⬝ᵥ vecT 1 v ≠ 0 := by
  intro he
  rw [dot_ray, ← eq_neg_iff_add_eq_zero] at he
  have h : |ζ 0| ≤ (2 * |ζ 0|) * (1 / 16) := by
    calc
      _ = |space ζ ⬝ᵥ v| := by rw [he, abs_neg]
      _ ≤ _ := (abs_dotProduct_le _ _).trans
        (mul_le_mul ht hv (rad_nonneg _) (by positivity))
  have h₀ : |ζ 0| = 0 := by linarith [abs_nonneg (ζ 0)]
  have hs : space ζ = 0 := rad_eq_zero.mp (by linarith [rad_nonneg (space ζ)])
  exact hζ (funext (Fin.cases (abs_eq_zero.mp h₀) (congrFun hs)))

/-! ## Vector via Abel value -/

@[expose] public def ray (μ : S3 → V 3 → ℝ) (q : S3) (v : V 3) : V 4 :=
  μ q v • vecT 1 v

def aim (μ : S3 → V 3 → ℝ) (q : S3) (v : V 3) : Fin 4 → ℂ :=
  Icon.cx (μ q v • vecT 1 v)

open Classical in
public def needle (μ : S3 → V 3 → ℝ) (q : S3) (ζ : V 4) (i : Fin 4) : ℂ :=
  if ζ = 0 then 0 else Complex.I * Osc.abel (fun v => aim μ q v i) ζ

theorem needle_zero (q) : needle μ q 0 = 0 :=
  funext fun _ => ite_eq_left rfl

theorem needle_apply (q) {ζ} (hz : ζ ≠ 0) (i) :
    needle μ q ζ i = Complex.I * Osc.abel (fun v => aim μ q v i) ζ :=
  ite_eq_right hz

theorem cd_coord (i) : ContDiff ℝ ∞ (fun v : V 3 => vecT 1 v i) := by
  fin_cases i
  · exact contDiff_const
  · exact (contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := V 3) (n := ∞))) 0
  · exact (contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := V 3) (n := ∞))) 1
  · exact (contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := V 3) (n := ∞))) 2

section
variable (h : Lag.Density μ)
include h

theorem aim_cd (q i) : ContDiff ℝ ∞ (fun v => aim μ q v i) :=
  Complex.ofRealCLM.contDiff.comp ((density_cd h q).mul (cd_coord i))

theorem aim_supp (q i) : tsupport (fun v => aim μ q v i) ⊆ {v | rad v ≤ 1 / 16} := by
  refine closure_minimal ?_ (isCompact_rad_le _).isClosed
  intro v hv
  apply h.supp (q := q)
  intro he
  exact hv (by simp [aim, Icon.cx, he])

theorem aim_compact (q i) : HasCompactSupport (fun v => aim μ q v i) :=
  (isCompact_rad_le _).of_isClosed_subset (isClosed_tsupport _) (aim_supp h q i)

variable [Osc.API]

theorem needle_cd (q : S3) {ζ} (hz : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : V 4 × V 4 => needle μ (sph.toSph z.1) z.2) (q.1, ζ) := by
  refine contDiffAt_pi.mpr fun i => ?_
  have s : IsOpen {x : V 4 | x ≠ 0} := isOpen_ne_fun continuous_id continuous_const
  have ha : ContDiffOn ℝ ∞ (fun w : V 4 × V 3 => aim μ (sph.toSph w.1) w.2 i)
      ({x : V 4 | x ≠ 0} ×ˢ univ) := by
    intro w hw
    have hc := density_comp h (x := w) (f := fun z : V 4 × V 3 => sph.toSph z.1)
      ((cd_incl_to hw.1).comp w contDiffAt_fst) contDiffAt_snd
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w
      (hc.mul ((cd_coord i).contDiffAt.comp w contDiffAt_snd))).contDiffWithinAt
  have he := Osc.contDiffAt_abel (x := q.1) s ha (isCompact_rad_le _)
    (fun x _ => (subset_tsupport _).trans (aim_supp h (sph.toSph x) i)) (sph.incl_ne_zero q) hz
  refine ((contDiffAt_const (c := Complex.I)).mul he).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hz)] with z hz
  exact needle_apply _ hz _

/-- Applying a covector to h. -/
theorem probe_needle (L : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) (q) {ζ} (hz : ζ ≠ 0) :
    Osc.abel (fun v => L (aim μ q v)) ζ =
      -Complex.I * L (needle μ q ζ) := by
  let b (i : Fin 4) := L (Pi.single i 1)
  have he (x) : L x = ∑ i, b i * x i := by
    calc
      _ = L (∑ i, x i • Pi.single i 1) := by
        congr 1
        funext i
        simp [Pi.single_apply]
      _ = _ := by simp [map_sum, b, mul_comm]
  simp only [he, needle_apply q hz, Finset.mul_sum]
  rw [Osc.abel_sum (b := fun i v => b i * aim μ q v i)
    (fun i _ => contDiff_const.mul (aim_cd h q i))
    (fun i _ => (aim_compact h q i).mul_left) hz]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Osc.abel_mul (aim_cd h q i) (aim_compact h q i) _ hz, mul_left_comm (-Complex.I),
    ← mul_assoc (-Complex.I), neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem dot_needle (q) {ζ} (hz : ζ ≠ 0) :
    Icon.cx ζ ⬝ᵥ needle μ q ζ = 1 := by
  let L : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => Complex.I * (Icon.cx ζ ⬝ᵥ x)
      map_add' := by intros; rw [dotProduct_add, mul_add]
      map_smul' := by intros; rw [dotProduct_smul, mul_smul_comm]; rfl }
  have he (v) : L (aim μ q v) =
      Complex.I * (ζ ⬝ᵥ vecT 1 v : ℝ) * μ q v := by
    change Complex.I * _ = _
    have hdx (x) : Icon.cx ζ ⬝ᵥ Icon.cx x = (ζ ⬝ᵥ x : ℝ) := by
      simp [Icon.cx, dotProduct]
    rw [aim, hdx, dotProduct_smul, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hc : HasCompactSupport (fun v => (μ q v : ℂ)) :=
    (density_compact h q).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have ht := probe_needle h L q hz
  rw [funext he, Osc.abel_phase (B := fun v => μ q v)
    (Complex.ofRealCLM.contDiff.comp (density_cd h q)) hc hz] at ht
  change (∫ v, (μ q v : ℂ)) = -Complex.I * (Complex.I * _) at ht
  rw [integral_complex_ofReal, h.mass, Complex.ofReal_one, ← mul_assoc,
    neg_mul, Complex.I_mul_I, neg_neg, one_mul] at ht
  exact ht.symm

theorem needle_hom (q ζ) {r : ℝ} (hr : 0 < r) :
    needle μ q (r • ζ) = r⁻¹ • needle μ q ζ := by
  obtain rfl | hz := eq_or_ne ζ 0
  · rw [smul_zero, needle_zero, smul_zero]
  funext i
  rw [Pi.smul_apply, needle_apply q (smul_ne_zero hr.ne' hz), needle_apply q hz,
    Osc.abel_smul (aim_cd h q i) (aim_compact h q i) hz hr, mul_smul_comm]

theorem needle_neg (q ζ) :
    needle μ q (-ζ) = -star (needle μ q ζ) := by
  obtain rfl | hz := eq_or_ne ζ 0
  · rw [neg_zero, needle_zero, star_zero, neg_zero]
  funext i
  have he := Osc.abel_conj (aim_cd h q i) (aim_compact h q i) hz
  have hc (v) : conj (aim μ q v i) = aim μ q v i := Complex.conj_ofReal _
  simp only [hc] at he
  rw [Pi.neg_apply, Pi.star_apply, needle_apply q (neg_ne_zero.mpr hz), needle_apply q hz,
    Complex.star_def, map_mul, Complex.conj_I, neg_mul, neg_neg, he]

theorem needle_real (q) {ζ} (ht : rad (space ζ) ≤ 2 * |ζ 0|) :
    star (needle μ q ζ) = needle μ q ζ := by
  obtain rfl | hz := eq_or_ne ζ 0
  · rw [needle_zero, star_zero]
  funext i
  rw [Pi.star_apply, needle_apply q hz,
    Osc.abel_eq_resolvent (aim_cd h q i) (aim_compact h q i) hz
      (fun _ hv => ray_ne hz ht (aim_supp h q i hv)),
    Osc.resolvent, Complex.star_def, map_mul, Complex.conj_I, ← integral_conj]
  have hc (v) : conj (aim μ q v i) = aim μ q v i := Complex.conj_ofReal _
  simp [map_div₀, hc, div_neg, integral_neg]

public theorem primitiveSymbol_needle [Primitive] (he : primitiveSym = needle μ) :
    PrimitiveSymbol := by
  constructor
  · rw [he]; exact fun {_ _} => needle_cd h _
  · rw [he]; exact fun {_ _} => dot_needle h _
  · rw [he]; exact needle_hom h
  · rw [he]; exact needle_neg h
  · rw [he]; exact needle_real h

/-- The Abel symbol formula with a linear edge. -/
public theorem matrix_needle {I J : Type}
    {M : (Fin 4 → ℂ) → Matrix J I ℂ} (hm : IsLinearMap ℂ M)
    (q) {ζ} (hz : ζ ≠ 0) (j i) :
    Osc.abel (fun v => M (Icon.cx (ray μ q v)) j i) ζ =
      (-Complex.I • M (needle μ q ζ)) j i := by
  let L : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => M x j i
      map_add' := by intros; rw [hm.map_add]; rfl
      map_smul' := by intros; rw [hm.map_smul]; rfl }
  exact probe_needle h L q hz

end

/-! ## Velocity under reflections -/

open Matrix Reflection

@[expose] public def vel (q : S3) (v : V 3) : V 3 := rot q *ᵥ v

theorem vel_eq (q v) : vel q v = -(S3.rotate q⁻¹ *ᵥ v) := neg_mulVec ..

public theorem rad_vel (q v) : rad (vel q v) = rad v := by
  rw [vel_eq, rad_neg, S3.rotate_rad]

public theorem slow_vel (q v) : Lag.slow (vel q v) ↔ Lag.slow v := by
  unfold Lag.slow; rw [rad_vel]

public theorem xyz_vel (r : Reflection) (q v) :
    |S3.xyz (r.space q) ⬝ᵥ vel q v| = |S3.xyz q ⬝ᵥ v| := by
  have hx : S3.rotate q⁻¹ *ᵥ imQ q.1 = imQ q.1 := by
    rw [← S3.adj_im, S3.adj, S3.mulQ_inv_left, one_mulQ, inv_inv]
  have hd := S3.rotate_dot (a := q⁻¹) (u := imQ q.1) (v := v)
  rw [hx] at hd
  rw [vel_eq]
  cases r
  · change |(- -imQ q.1) ⬝ᵥ _| = _
    rw [neg_neg, dotProduct_neg, abs_neg, hd]; rfl
  · change |(-imQ q.1) ⬝ᵥ _| = _
    rw [dotProduct_neg, neg_dotProduct, hd, neg_neg]; rfl

theorem vel_smul (q v) (a : ℝ) : vel q (a • v) = a • vel q v :=
  mulVec_smul ..

theorem factor_vel (q v) : sph.factor (vel q v) = sph.factor v := by
  unfold sph.factor
  rw [vel_eq, neg_dotProduct, dotProduct_neg, neg_neg, S3.rotate_dot]

theorem adj_param (q : S3) (v) :
    S3.adj q⁻¹ (conjQ (sph.param true v)) = sph.param true (vel q v) := by
  have h (u : V 3) : sph.param true u =
      packQ (sph.factor u • u) (1 * (sph.factor u - 1)) := by
    funext i
    fin_cases i <;> rfl
  rw [h, h, conjQ, imQ_packQ, reQ_packQ, S3.adj_packQ, mulVec_neg, mulVec_smul,
    factor_vel, vel_eq, smul_neg]

theorem stereo_inv (q : S3) (v) :
    q⁻¹ * (Lag.stereo v)⁻¹ = Lag.stereo (vel q v) * q⁻¹ := by
  apply mul_right_cancel (b := q)
  rw [mul_assoc (Lag.stereo _), inv_mul_cancel, mul_one]
  conv_lhs =>
    arg 2
    rw [← inv_inv q]
  apply Subtype.ext
  change S3.adj _ (conjQ (sph.param true ((1 / 2 : ℝ) • v))) = _
  rw [adj_param, vel_smul]
  rfl

public theorem sample_space (r : Reflection) (q l v) :
    r.space (Lag.sample q l v) = Lag.sample (r.space q) l (vel q v) := by
  unfold Lag.sample
  have hi : (Lag.stereo (-l • v) * q)⁻¹ = Lag.stereo (-l • vel q v) * q⁻¹ := by
    rw [_root_.mul_inv_rev, stereo_inv, vel_smul]
  cases r
  · change -(_ * q)⁻¹ = _ * -q⁻¹
    rw [hi]
    exact Subtype.ext (mulQ_neg ..).symm
  · exact hi

section
variable [ReflectionAPI]
open Action.ReflectionAPI

public theorem vel_space_vel (r : Reflection) (q v) : vel (r.space q) (vel q v) = v := by
  unfold vel
  rw [rot_space, mulVec_mulVec, rot_orth, one_mulVec]

public theorem integral_vel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q) (f : V 3 → E) : (∫ v, f (vel q v)) = ∫ v, f v := by
  have hm : MeasurePreserving (vel q) := by
    constructor
    · exact (toLin' (rot q)).continuous_of_finiteDimensional.measurable
    · have h := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := rot q)
        (by rw [rot_det]; simp)
      simp [rot_det] at h
      exact h
  exact hm.integral_comp (hm.measurable.measurableEmbedding
    (Function.LeftInverse.injective (vel_space_vel .wall q))) f

public theorem integral_space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : Reflection) (f : S3 → E) :
    (∫ q, f (r.space q) ∂prob3) = ∫ q, f q ∂prob3 := by
  have hm : MeasurePreserving r.space prob3 prob3 := by
    cases r
    · exact S3.prob_mp_mirror
    · exact S3.prob_mp_inv
  exact hm.integral_comp (hm.measurable.measurableEmbedding
    (Function.LeftInverse.injective (space_inv r))) f

end

/-! ### Density operations -/

section
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : X → S3} {x : X}

public theorem cd_sphere_comp {f : S3 → E} (hf : Cm S3 ∞ f)
    (hg : ContDiffAt ℝ ∞ (sph.incl ∘ g) x) :
    ContDiffAt ℝ ∞ (f ∘ g) x := by
  have hc : ContDiffAt ℝ ∞ (f ∘ sph.toSph) (sph.incl (g x)) :=
    cmAt_flat_iff.mp ((hf _).comp _ (sph.cdAt_toSph (sph.incl_ne_zero _)))
  simpa only [Function.comp_def, sph.toSph_incl] using hc.comp x hg

variable [ReflectionAPI]

public theorem cd_space (r : Reflection) (hg : ContDiffAt ℝ ∞ (sph.incl ∘ g) x) :
    ContDiffAt ℝ ∞ (sph.incl ∘ (r.space ∘ g)) x := by
  have hc := (sph.cd_incl ∞).comp (ReflectionAPI.space_smooth r)
  exact cd_sphere_comp (f := sph.incl ∘ r.space) (fun p => (cdAt_iff_cmAt _).mp (hc p)) hg

public theorem cd_vel (hg : ContDiffAt ℝ ∞ (sph.incl ∘ g) x) {f}
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => vel (g y) (f y)) x := by
  have h : Cm S3 ∞ (fun q i j => rot q i j) := ReflectionAPI.rot_smooth
  have hc := cd_sphere_comp h hg
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ ∞ (fun y => ∑ j, rot (g y) i j * f y j) _
  exact .sum fun j _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hc i) j).mul (contDiffAt_pi.mp hf j)

end

@[expose] public def half {E : Type} [AddCommGroup E] [Module ℝ E] (x y : E) : E :=
  (2⁻¹ : ℝ) • (x + y)

public theorem half_self {E : Type} [AddCommGroup E] [Module ℝ E] (x : E) :
    half x x = x := by
  rw [half, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

section
variable {ν : S3 → V 3 → ℝ}

public theorem density_half (h : Lag.Density μ) (k : Lag.Density ν) :
    Lag.Density (half μ ν) where
  smooth q v := (contDiffAt_const (c := (2⁻¹ : ℝ))).smul ((h.smooth q v).add (k.smooth q v))
  nonneg q v := mul_nonneg (by norm_num) (add_nonneg (h.nonneg q v) (k.nonneg q v))
  supp {q v} := by
    contrapose!
    intro hv
    change half (μ q v) (ν q v) = 0
    rw [not_ne_iff.mp (mt h.supp hv), not_ne_iff.mp (mt k.supp hv), half_self]
  mass q := by
    change (∫ v, (2⁻¹ : ℝ) • (μ q v + ν q v)) = _
    rw [integral_smul, integral_add (density_integrable h q) (density_integrable k q),
      h.mass, k.mass]
    exact half_self _

public theorem ray_half (μ ν q v) :
    ray (half μ ν) q v = half (ray μ q v) (ray ν q v) := by
  change ((2⁻¹ : ℝ) * (_ + _)) • _ = _
  rw [mul_smul, add_smul]
  rfl

@[expose] public def flipμ (r : Reflection) (μ : S3 → V 3 → ℝ) (q : S3) (v : V 3) : ℝ :=
  μ (r.space q) (vel q v)

variable [ReflectionAPI]
open Action.ReflectionAPI

public theorem flipμ_twice (r μ) : flipμ r (flipμ r μ) = μ := by
  funext q v
  rw [flipμ, flipμ, vel_space_vel, space_inv]

public theorem flipμ_comm (r s μ) : flipμ r (flipμ s μ) = flipμ s (flipμ r μ) := by
  funext q v
  simp only [flipμ, vel_space_vel]
  rw [space_comm]

public theorem density_flip (r : Reflection) (h : Lag.Density μ) :
    Lag.Density (flipμ r μ) where
  smooth q v := by
    have hc := (cd_incl_to (sph.incl_ne_zero q)).comp (q.1, v) contDiffAt_fst
    exact density_comp h (cd_space r hc) (cd_vel hc contDiffAt_snd)
  nonneg _ _ := h.nonneg _ _
  supp {q v} hn := (slow_vel q v).mp (h.supp hn)
  mass q := (integral_vel q (μ _)).trans (h.mass _)

end

public theorem ray_flip (r μ q v) :
    rot4 q *ᵥ ray (flipμ r μ) q v = ray μ (r.space q) (vel q v) := by
  rw [ray, mulVec_smul, rot4, ESU.spatialBlock_mulVec_vecT]
  rfl

/-! ## Reflection averaging -/

@[expose] public section

section
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

theorem half_comm (x y : E) : half x y = half y x := by rw [half, half, add_comm]

theorem half_add (x y z w : E) : half x y + half z w = half (x + z) (y + w) := by
  rw [half, half, half, ← smul_add, add_add_add_comm]

theorem map_half {L : E → F} (h : IsLinearMap ℝ L) (x y : E) :
    L (half x y) = half (L x) (L y) := by
  rw [half, half, h.map_smul, h.map_add]

theorem half_apply {α : Type} (x y : α → E) (z) : half x y z = half (x z) (y z) := rfl

/-- Two successive averages for commuting symmetries. -/
def sym (f : Reflection → E → E) (x : E) : E :=
  let y := half x (f .wall x)
  half y (f .inversion y)

theorem sym_fixed (f : Reflection → E → E)
    (hi : ∀ r x, f r (f r x) = x)
    (hc : ∀ r s x, f r (f s x) = f s (f r x))
    (hm : ∀ r x y, f r (half x y) = half (f r x) (f r y))
    (r) (x) :
    f r (sym f x) = sym f x := by
  have hh r y : f r (half y (f r y)) = half y (f r y) := by rw [hm, hi, half_comm]
  dsimp only [sym]
  cases r
  · rw [hm, hc .wall .inversion, hh]
  · rw [hh]

end

theorem sym_density_fixed [ReflectionAPI] (r μ) :
    flipμ r (sym flipμ μ) = sym flipμ μ :=
  sym_fixed flipμ flipμ_twice flipμ_comm (fun _ _ _ => rfl) r μ

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Type of raw operators before extension to piecewise smooth data.
At this point they only need to have the desired properties on smooth data. -/
abbrev Raw (E F : Type) := (ESU → E) → ESU → F

/-- Equivariance on smooth data. -/
def Respects (A : S3 → E → E) (B : S3 → F → F) (T : Raw E F) : Prop :=
  ∀ (r : Reflection) {f}, Cm ESU ∞ f → T (r.pull A f) = r.pull B (T f)

def bist (A : S3 → E → E) (B : S3 → F → F) (r : Reflection) (T : Raw E F) : Raw E F :=
  r.pull B ∘ T ∘ r.pull A

variable {A : S3 → E → E} {B : S3 → F → F} {m n : ℕ}

theorem pull_linear (ha : Turns A m) (r : Reflection) : IsLinearMap ℝ (r.pull A) where
  map_add _ _ := funext fun _ => (ha.lin _).map_add _ _
  map_smul _ _ := funext fun _ => (ha.lin _).map_smul _ _

open Action.ReflectionAPI
section
variable [ReflectionAPI]

theorem pull_cm [FiniteDimensional ℝ E] (ha : Turns A m)
    (r : Reflection) {f} (hf : Cm ESU ∞ f) :
    Cm ESU ∞ (r.pull A f) :=
  fun _ => pull_smooth le_rfl ha r (hf _)

theorem pull_inj (ha : Turns A m) (r : Reflection) : Function.Injective (r.pull A) :=
  Function.LeftInverse.injective (pull_inv ha r)

theorem pull_comm' (ha : Turns A m) (r s : Reflection) (f) :
    r.pull A (s.pull A f) = s.pull A (r.pull A f) :=
  pull_comm (T := fun _ => A) (fun r s q x => (ha.inv r q x).trans (ha.inv s q x).symm) r s f

theorem sym_bist (ha : Turns A m) (hb : Turns B n) (T : Raw E F) :
    Respects A B (sym (bist A B) T) := by
  intro r f _
  apply pull_inj hb r
  rw [pull_inv hb]
  change bist A B r (sym (bist A B) T) f = _
  refine congrFun (sym_fixed _ ?_ ?_ ?_ r T) f
  · intro s x
    funext y
    simp only [bist, Function.comp_apply, pull_inv ha, pull_inv hb]
  · intro s t x
    funext y
    simp only [bist, Function.comp_apply]
    rw [pull_comm' hb s t, pull_comm' ha s t]
  · intro s x y
    funext z
    exact map_half (pull_linear hb s) (x _) (y _)

/-! ### Leading edge of reflected kernels -/

section
variable [IconAPI]

theorem i₁_flip (ha : Turns A m) (r : Reflection) (μ q v x) :
    A q (Icon.i₁ (ray μ (r.space q) (vel q v)) (turnOne A (r.space q) x)) =
      Icon.i₁ (ray (flipμ r μ) q v) x := by
  rw [turnOne, (Icon.real E).i₁_pull, ← ray_flip, rot4_space,
    mulVec_mulVec, rot4_orth, one_mulVec]
  let L := (ha.lin q).mk'
  change L (Icon.i₁ _ _) = _
  rw [Icon.map_i₁]
  congr 1
  exact funext fun _ => ha.inv r q _

variable [FiniteDimensional ℝ E]

theorem i₂_flip (ha : Turns A m) (r : Reflection) (μ q v x) :
    turnOne A q (Icon.i₂ (ray μ (r.space q) (vel q v)) (turnTwo A (r.space q) x)) =
      Icon.i₂ (ray (flipμ r μ) q v) x := by
  refine Eq.trans (congrArg (turnOne A q) ?_) ((turnOne_turns ha).inv r q _)
  rw [turnTwo, (Icon.real E).i₂_pull, ← ray_flip, mulVec_mulVec]
  rw [show rot4 (r.space q) * rot4 q = 1 by rw [rot4_space, rot4_orth], one_mulVec, turnOne]
  exact congrArg _ (Icon.map_i₂ (ha.lin (r.space q)).mk' _ x).symm

theorem i₃_flip (ha : Turns A m) (r : Reflection) (μ q v x) :
    turnTwo A q (Icon.i₃ (ray μ (r.space q) (vel q v)) (turnTri A (r.space q) x)) =
      Icon.i₃ (ray (flipμ r μ) q v) x := by
  refine Eq.trans (congrArg (turnTwo A q) ?_) ((turnTwo_turns ha).inv r q _)
  rw [turnTri, (Icon.real E).i₃_pull, ← ray_flip, mulVec_mulVec]
  rw [show rot4 (r.space q) * rot4 q = 1 by rw [rot4_space, rot4_orth], one_mulVec, turnTwo]
  exact congrArg _ (Icon.map_i₃ (ha.lin (r.space q)).mk' _ x).symm

end

end

/-! ### Intertwining multipliers -/

def Interlocks (A : S3 → E → E) (B : S3 → F → F) (L : ESU → E →ₗ[ℝ] F) : Prop :=
  ∀ (r : Reflection) (p : ESU) x, L p (A p.2 x) = B p.2 (L (r.map p) x)

namespace Interlocks
variable {L : ESU → E →ₗ[ℝ] F} (h : Interlocks A B L)
include h

theorem on_pull (r : Reflection) (f) :
    onField L (r.pull A f) = r.pull B (onField L f) :=
  funext fun p => h r p _

theorem respects : Respects A B (onField L) :=
  fun r _ _ => h.on_pull r _

theorem one : Interlocks (turnOne A) (turnOne B) (fun p => lift1 (L p)) := by
  intro r p x
  rw [turnOne, turnOne, Icon.map_pull₁]
  exact congrArg _ (funext fun _ => h r p _)

theorem two : Interlocks (turnTwo A) (turnTwo B) (fun p => lift2 (L p)) := by
  intro r p x
  rw [turnTwo, turnTwo, Icon.map_pull₂]
  exact congrArg _ (Prod.ext (funext fun _ => h r p _) (funext fun _ => h r p _))

theorem tri : Interlocks (turnTri A) (turnTri B) (fun p => lift1 (L p)) := by
  intro r p x
  rw [turnTri, turnTri, Icon.map_pull₃]
  exact congrArg _ (funext fun _ => h r p _)

end Interlocks

theorem inter_in : Interlocks turnLor turnAlg (fun _ => in₀) := by
  intro r p x
  let M := (rot4 p.2)ᵀ
  change _ = (0, M *ᵥ 0, M *ᵥ 0, _)
  rw [mulVec_zero]
  rfl

theorem inter_out : Interlocks turnAlg turnLor (fun _ => out₀) :=
  fun _ _ _ => rfl

theorem inter_pr [CovarianceAPI] [StabilizerAPI] :
    Interlocks turnAlg turnAlg pr₀ :=
  CovarianceAPI.projectAlg_turn

/-- The time component. -/
def timeGet : Frm E →ₗ[ℝ] E := LinearMap.proj 0

/-- dt inclusion. -/
def timePut : E →ₗ[ℝ] Frm E where
  toFun := Icon.w₀ (ESU.leg 0)
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' _ _ := funext fun _ => smul_comm _ _ _

theorem get_put (x : E) : timeGet (timePut x) = x :=
  show (ESU.leg 0 0) • x = x by simp [ESU.leg]

theorem get_lift (L : E →ₗ[ℝ] F) (x) : timeGet (lift1 L x) = L (timeGet x) := rfl
theorem lift_put (L : E →ₗ[ℝ] F) (x) : lift1 L (timePut x) = timePut (L x) :=
  Icon.map_w₀ L _ x

theorem inter_get : Interlocks (turnOne A) A (fun _ => timeGet) := by
  intro r p x
  change turnOne A p.2 x 0 = A p.2 (x 0)
  rw [turnOne, pull₁, push, sum4_eq, Fin.sum_univ_succ]
  simp [rot4, ESU.spatialBlock_zero_zero, ESU.spatialBlock_succ_zero]

theorem inter_put [IconAPI] (ha : Turns A m) :
    Interlocks A (turnOne A) (fun _ => timePut) := by
  intro r p x
  have h : (rot4 p.2)ᵀ *ᵥ ESU.leg 0 = ESU.leg 0 := by
    have h₀ : ESU.leg 0 = vecT 1 0 := by funext i; fin_cases i <;> rfl
    rw [h₀, rot4, ← ESU.spatialBlock_transpose, ESU.spatialBlock_mulVec_vecT, mulVec_zero]
  let L := (ha.lin p.2).mk'
  change _ = pull₁ (rot4 p.2) (lift1 L (Icon.w₀ _ x))
  rw [Icon.map_w₀, ← (Icon.real E).w₀_pull, h]
  rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Prim
