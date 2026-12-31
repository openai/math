module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import Mathlib.Analysis.Fourier.PoissonSummation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SpatBuild.Roll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyWindows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral

/-!
# Tensoring spatial quantization with temporal smoothing

Suppose we do spatial left quantization at each time. Precede this
by a spectral gate (spatial and temporal cutoffs near scale p).
Under suitable symbol estimates, the product belongs to the
spacetime principal calculus. See `Packet.gate`.

* Key exact identity (`FiberSymbol.tensor`): preceding spatial
  quantization by temporal smoothing with sufficiently local kernel
  yields one spacetime quantization. This uses asymmetric cutoffs
  in the temporal partition of unity.
* Also, multiplying on the left by a continuous scalar function
  simply multiplies the symbol (`FiberSymbol.left`).
* We work at one scale at a time. Symbols are smooth with spatial
  frequency support in an annulus (`Packet`). These can for example
  come from decomposing an order-m spatial symbol (`packet_ring`).
  We'll also low pass these symbols in time, which gives exact
  bandwidth at a cost of lower order errors.
* We then apply the exact identity to get spacetime estimates, by
  factoring the temporal cutoff of the gate through a smoothing
  with local kernel.

Used for the construction `SpatAPI.shoot`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SpatBuild

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open Micro Ultra Set Filter MeasureTheory
open scoped ComplexConjugate ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped SchwartzMap FourierTransform Real
sb_fix_matrix

/-! ## A temporal multiplier with small kernel support -/

/-- A smooth kernel supported in a short interval about zero, and
its multiplier on the real line. -/
structure Short where
  φ : 𝓢(ℝ,ℂ)
  k : 𝓢(ℝ,ℂ)
  small : ∀ x, 1/8 ≤ |x| → k x = 0
  eq : ∀ r, φ r = ∫ x, Complex.exp (↑(-x*r) * Complex.I) * k x

def dil (f : 𝓢(ℝ,ℂ)) (c : ℝ) (hc : c ≠ 0) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    ((Units.mk0 c hc) • ContinuousLinearEquiv.refl ℝ ℝ) f

theorem dil_apply (f : 𝓢(ℝ,ℂ)) (c : ℝ) (hc : c ≠ 0) (x) : dil f c hc x = f (c*x) := rfl

theorem exists_short (R : ℝ) (hR : 8 ≤ R) : ∃ s : Short, ∀ r, |r| ≤ R → s.φ r ≠ 0 := by
  let f := fun x : ℝ => Real.smoothTransition (1 - (x * R)^2)
  let g := fun x => (f x : ℂ)
  have gzero (x) (hx : 1 ≤ |x| * R) : g x = 0 := by
    have : 1 ≤ (x * R)^2 := by
      rw [← sq_abs, abs_mul, abs_of_pos (by positivity : 0 < R)]
      exact one_le_pow₀ hx
    exact Complex.ofReal_eq_zero.mpr (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr this))
  have small (x : ℝ) (hx : 1/8 ≤ |x|) := gzero x (by
    calc 1 = (1/8 : ℝ)*8 := by norm_num
         _ ≤ _ := by gcongr)
  have hgs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun x hx =>
      abs_le.mp (not_lt.mp fun h => hx (small x h.le)))
  have hgc : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))
  let k := hgs.toSchwartzMap hgc
  let φ := dil (𝓕 k) (2*π)⁻¹ (by positivity)
  have eq (r) : φ r = ∫ x, Complex.exp (↑(-x*r) * Complex.I) * k x := by
    rw [dil_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [Real.inner_apply, smul_eq_mul]
    congr 4
    field_simp
  refine ⟨⟨φ, k, small, eq⟩, fun r hr => ?_⟩
  change φ r ≠ 0
  suffices 0 < (φ r).re from fun e => (by rw [e] at this; exact lt_irrefl _ this)
  let F := fun x => Complex.exp (↑(-x*r) * Complex.I) * g x
  have fc : Continuous F := Continuous.mul (by fun_prop) hgc.continuous
  have fi : Integrable F := fc.integrable_of_hasCompactSupport (hgs.mul_left)
  rw [eq]
  refine lt_of_lt_of_eq ?_ (integral_re fi)
  refine integral_pos_of_integrable_nonneg_nonzero (Complex.continuous_re.comp fc) fi.re (fun x => ?_) (x := 0) ?_
  · change 0 ≤ (Complex.exp _ * g x).re
    by_cases hx : 1 ≤ |x| * R
    · rw [gzero x hx, mul_zero, Complex.zero_re]
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp only [g, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have h : |-x*r| ≤ π/2 := calc
      |-x*r| = |x| * |r| := by rw [abs_mul, abs_neg]
      _ ≤ |x| * R := by gcongr
      _ ≤ 1 := (not_le.mp hx).le
      _ ≤ π/2 := by linarith only [Real.two_le_pi]
    exact mul_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp h).1 (abs_le.mp h).2)
      (Real.smoothTransition.nonneg _)
  · simp [F, g, f, Real.smoothTransition.one_of_one_le]

namespace Short
variable (s : Short)

theorem scaled {p : ℝ} (hp : 0 < p) (r : ℝ) :
    s.φ (r/p) = ∫ x, Complex.exp (↑(-x*r) * Complex.I) * (p * s.k (p*x)) := by
  rw [s.eq]
  symm
  let f := fun x : ℝ => Complex.exp (↑(-x*(r/p)) * Complex.I) * s.k x
  calc
    _ = p • ∫ x, f (p * x) := by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [f, show -(p*x) * (r/p) = -x*r by field_simp, Complex.real_smul]
      rw [mul_left_comm]
    _ = ∫ x, f x := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity), smul_inv_smul₀ hp.ne']

def scale {p : ℝ} (hp : 1 ≤ p) : Short where
  φ := dil s.φ p⁻¹ (by positivity)
  k := p • dil s.k p (by positivity)
  small x hx := by
    rw [smul_apply, dil_apply, s.small, smul_zero]
    rw [abs_mul, abs_of_pos (by positivity : 0 < p)]
    exact hx.trans (le_mul_of_one_le_left (abs_nonneg _) hp)
  eq r := by rw [dil_apply, ← div_eq_inv_mul, s.scaled (by positivity)]; rfl

theorem scale_φ {p : ℝ} (hp : 1 ≤ p) (r : ℝ) :
    (s.scale hp).φ r = s.φ (r/p) := by rw [div_eq_inv_mul]; rfl

/-- Temporal factor in the torus kernel series, summed. -/
theorem poisson (t : ℝ) (ht : |t| ≤ 1/2) :
    (∑' l : ℤ, s.φ (2*π*l/8) * Complex.exp (↑(2*π*l*t) * Complex.I)) =
      8 * s.k (8*t) := by
  let f := (s.scale (by norm_num : (1:ℝ) ≤ 8)).k
  have ff (l : ℝ) : 𝓕 f l = s.φ (2*π*l/8) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', s.scaled (by norm_num)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [Real.inner_apply, show -2 * π * (x * l) = -x * (2*π*l) by ring]
    rfl
  trans ∑' l : ℤ, f (t + l)
  · rw [f.tsum_eq_tsum_fourier]
    refine tsum_congr fun l => ?_
    rw [ff, fourier_coe_apply]
    push_cast
    ring_nf
  rw [tsum_eq_single 0]
  · change (↑(8:ℝ) : ℂ) * s.k _ = _
    simp
  · intro l hl
    apply Short.small
    have hl' : 1 ≤ |(l:ℝ)| := by exact_mod_cast (show 1 ≤ |l| by have := abs_pos.mpr hl; omega)
    have := abs_add_le (-t) (t + (l:ℝ))
    rw [neg_add_cancel_left, abs_neg] at this
    linarith only [ht, hl', this]

open Period

theorem len_lower [Period] : 4 ≤ len := calc
  4 = (2:ℝ)*2*1 := by norm_num
  _ ≤ 2*π*Period.rad := mul_le_mul (by gcongr; exact Real.two_le_pi) valid (by norm_num) (by positivity)

/-- The same multiplier sampled on the cylinder. -/
theorem integral_mode [Period] (t : ℝ) (l : ℤ) :
    (∫ u, s.k (fold (t-u)) * tmode l u ∂timeVol) = s.φ (-tau l) * tmode l t := by
  let f := fun v => s.k (fold v) * tmode l (t-v)
  have per : Function.Periodic f len := by
    intro x
    simp only [f, fold_periodic x, ← sub_sub]
    rw [(periodic_tmode l).sub_eq]
  trans ∫ u in 0..len, f (t-u)
  · rw [intervalIntegral.integral_of_le len_pos.le, timeVol]
    simp only [f, sub_sub_cancel]
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  conv_lhs => arg 3; rw [← sub_add_cancel t len]
  rw [per.intervalIntegral_add_eq _ (-(len/2)),
    show -(len/2) + len = len/2 by ring,
    intervalIntegral.integral_of_le (by linarith [len_lower]),
    ← integral_Ico_eq_integral_Ioc]
  rw [s.eq, ← integral_mul_const]
  symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ico (-(len/2)) (len/2))]
  · refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    have hx' : fold x = x := by
      rw [fold, toIcoMod_eq_self]
      rwa [show -(len/2)+len = len/2 by ring]
    simp only [f, hx', sub_eq_add_neg, tmode_add, tchar]
    push_cast
    ring_nf
  · intro x hx
    have : len/2 ≤ |x| := not_lt.mp fun h => hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2⟩
    rw [s.small x (by linarith only [len_lower, this]), mul_zero, zero_mul]

end Short

/-! ## Cutoffs in the mesh -/

namespace Tensor

def hat (t : ℝ) := Real.smoothTransition (2 - (t / (7/8))^2)

def iCut (x : V 4) := spMesh (space x) * hat (8 * x 0)

def oCut [Period] (x : V 4) := mesh x * gridBump (8 * x 0 / paneStep)

theorem hat_one {t : ℝ} (h : |t| ≤ 7/8) : hat t = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith only [sq_abs t, pow_le_pow_left₀ (abs_nonneg _) h 2])

theorem hat_small {t : ℝ} (h : hat t ≠ 0) : |t| < 5/4 := by
  contrapose! h
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])

theorem grid_cd : ContDiff ℝ ∞ gridBump := by
  unfold gridBump gridRamp
  have := Real.smoothTransition.contDiff (n := ⊤)
  fun_prop

section
variable [LocalGeoAPI]

theorem iCut_cd : ContDiff ℝ ∞ iCut := by
  refine (contDiff_spMesh.comp ?_).mul (Real.smoothTransition.contDiff.comp ?_)
  · unfold space; fun_prop
  · fun_prop

theorem oCut_cd [Period] : ContDiff ℝ ∞ oCut :=
  contDiff_mesh.mul (grid_cd.comp (by fun_prop))

theorem iCut_zero (x : V 4) (h : 1/4 < ‖x‖) : iCut x = 0 := by
  by_contra e
  obtain ⟨hs,ht⟩ := mul_ne_zero_iff.mp e
  apply h.not_ge
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_
  intro i
  cases i using Fin.cases with
  | zero =>
    have := hat_small ht
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)] at this
    rw [Real.norm_eq_abs]
    linarith only [this]
  | succ i =>
    have : ‖space x‖ < 1/8 := not_le.mp fun h => hs (spMesh_eq_zero h)
    exact (norm_le_pi_norm (space x) i).trans (by linarith only [this])

theorem iCut_bump (b : Budget) : Bump b 1 iCut :=
  .of_standard b iCut_cd (by norm_num) iCut_zero

theorem oCut_bump [HPeriod] (b : Budget) : Bump b 1 oCut := by
  have G (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 25/64)) :
      AllJetAt b 1 (fun y => gridBump (8 * y 0 / paneStep)) x := by
    let f := fun z : V 4 × ℝ => gridBump (8 * z.1 0 / z.2)
    have h : Ev ((x, paneStep) ∈ Metric.closedBall 0 (25/64) ×ˢ Icc (1/2) 1) := by
      filter_upwards [hx] with i hi
      exact ⟨by simpa using hi, paneStep_ge, paneStep_le⟩
    have j : AllJetAt b 1 f (x, paneStep) := by
      refine .of_compact ((isCompact_closedBall ..).prod isCompact_Icc) (fun y hy => ?_) h
      refine grid_cd.contDiffAt.comp y ?_
      have := hy.2.1
      fun_prop (disch := positivity)
    refine ((AllJetAt.id ?_).prodMk (.const (c := paneStep) ?_)).comp_left j
    · refine .of_le (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hx] with i hi
      linarith only [hi]
    · exact .of_le (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs, abs_of_pos paneStep_pos]; exact paneStep_le)
  unfold oCut
  simpa only [one_mul] using (bump_mesh b).product G

theorem spCap : spMesh * meshCap = spMesh := by
  funext x
  rw [Pi.mul_apply]
  rcases lt_or_ge ‖x‖ (1/8) with h|h
  · rw [meshCap_eq_one (by linarith), mul_one]
  · rw [spMesh_eq_zero h, zero_mul]

variable [Period]

theorem oCap : oCut * meshCap = oCut := by
  funext x
  rw [Pi.mul_apply, oCut]
  rcases lt_or_ge ‖x‖ (1/8) with h|h
  · rw [meshCap_eq_one (by linarith), mul_one]
  · rw [mesh_eq_zero h, zero_mul, zero_mul]

theorem partition_aux : oCut * iCut * meshCap = mesh ^ 2 := by
  rw [mul_right_comm, oCap]
  funext x
  rw [Pi.mul_apply, Pi.pow_apply, oCut, mesh, iCut]
  by_cases e : 3/4 ≤ |8 * x 0 / paneStep|
  · rw [gridBump_zero e]; ring
  rw [abs_div, abs_of_pos paneStep_pos, not_le, div_lt_iff₀ paneStep_pos] at e
  rw [hat_one (by linarith only [e, paneStep_le])]
  ring

theorem partition (q : ESU) :
    ∑ i, (meshChart i).weight (oCut * iCut * meshCap) q = 1 := by
  rw [partition_aux]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (sum_mesh q)
  simp only [Patch.weight, Pi.pow_apply]
  split
  · rfl
  · norm_num

end

section
variable [Period]

def ft (i : Pane) (x : ℝ) := fold (x - mark i)

theorem ow (i : Pane) (j : Bool) (x : ESU) :
    (meshChart (i,j)).weight oCut x =
      tileFn i x.1 * (spChart j).weight spMesh x.2 := by
  classical
  rw [Patch.weight, Patch.valid, SPatch.weight, meshChart]
  simp only [oCut, mesh, Patch.focus, vecT_zero, space_vecT,
    show ∀ a : ℝ, 8 * (a / 8) = a from fun a => by ring, tileFn, window]
  split <;> ring

theorem iw (i : Pane) (j : Bool) (x : ESU) :
    (meshChart (i,j)).weight iCut x =
      hat (ft i x.1) * (spChart j).weight spMesh x.2 := by
  classical
  rw [Patch.weight, Patch.valid, SPatch.weight, meshChart]
  simp only [iCut, Patch.focus, vecT_zero, space_vecT,
    show ∀ a : ℝ, 8 * (a / 8) = a from fun a => by ring, ft]
  split <;> ring

def series (s : Short) (t : ℝ) :=
  ∑' l : ℤ, s.φ (2*π*l/8) * Complex.exp (↑(2*π*l*t) * Complex.I)

/-- Completing the temporal sum. The input cutoff is harmless by
support of the temporal kernel and the output cutoff. -/
theorem series_eq (s : Short) (i : Pane) (x y : ℝ) (hx : tileFn i x ≠ 0) :
    ↑(hat (ft i y)) * series s (ft i x / 8 - ft i y / 8) =
      8 * s.k (fold (x-y)) := by
  have xsmall : |ft i x| < 3/4 := not_le.mp fun h =>
    hx (by rw [tileFn, window_zero h]; norm_num)
  have hk : s.k (fold (x-y)) ≠ 0 → hat (ft i y) = 1 := by
    intro h
    have hxy : arc x y < 1/8 := not_le.mp fun g => h (s.small _ g)
    change arc x (mark i) < _ at xsmall
    apply hat_one
    change arc y (mark i) ≤ _
    exact (arc_triangle _ x _).trans (by rw [arc_comm y]; linarith only [hxy,xsmall])
  by_cases e : hat (ft i y) = 0
  · have : s.k (fold (x-y)) = 0 := not_ne_iff.mp fun h => zero_ne_one (e.symm.trans (hk h))
    rw [e, this, Complex.ofReal_zero, zero_mul, mul_zero]
  have lt : |ft i x - ft i y| < 2 := (abs_sub _ _).trans_lt (by
    linarith only [xsmall, hat_small e])
  have eq : ft i x - ft i y = fold (x-y) := by
    rw [← fold_self (lt.trans_le (by linarith only [Short.len_lower]))]
    obtain ⟨m,hm⟩ := exists_fold (x - mark i)
    obtain ⟨n,hn⟩ := exists_fold (y - mark i)
    rw [ft, ft, hm, hn, add_sub_add_comm, ← sub_smul, fold_add_zsmul, sub_sub_sub_cancel_right]
  rw [← sub_div, series, s.poisson _ (by rw [abs_div]; norm_num; linarith only [lt])]
  rw [show ∀ a : ℝ, 8 * (a / 8) = a from fun a => by ring, eq]
  by_cases h : s.k (fold (x-y)) = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hk h, Complex.ofReal_one, one_mul]

end

/-! ## Separating variables in each cell -/

theorem separate {A B C E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℝ E] {h : C → E} (e : A × B ≃ C) (hs : Summable h)
    {f : A → ℂ} {g : B → E} (eq : ∀ a b, h (e (a,b)) = f a • g b) :
    ∑' c, h c = (∑' a, f a) • ∑' b, g b := by
  rw [← e.tsum_eq h]
  have hg := e.summable_iff.mpr hs
  simp only [Function.comp_def] at hg
  rw [hg.tsum_prod]
  have hall := hg.prod
  simp only [eq, tsum_const_smul''] at hall ⊢
  by_cases z : ∑' b, g b = 0
  · simp [z]
  have hf : Summable f := by
    refine .of_norm ((hall.norm.div_const ‖∑' b, g b‖).congr (fun a => ?_))
    rw [norm_smul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr z)]
  exact hf.tsum_smul_const _

def split : ℤ × Λ 3 ≃ Λ 4 where
  toFun k := vecT k.1 k.2
  invFun k := (k 0, space k)
  left_inv k := Prod.ext rfl (space_vecT k.1 k.2)
  right_inv := vecT_space

theorem osc_split (l : ℤ) (k : Λ 3) (z : V 4) :
    osc (vecT l k) z = Complex.exp (↑(2*π*l*z 0) * Complex.I) * osc k (space z) := by
  unfold osc cis
  rw [dotProduct, Fin.sum_univ_succ, Complex.ofReal_add, mul_add, Complex.exp_add]
  simp only [freq, vecT_zero, vecT_succ]
  rw [mul_comm Complex.I]
  rfl

theorem freq_split (l : ℤ) (k : Λ 3) (m : Patch) (u : V 4) :
    m.freq u *ᵥ freq (vecT l k) =
      vecT (2*π*l/8) (m.sp.freq (space u) *ᵥ freq k) := by
  funext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    simp [Patch.freq, Patch.block, freq, vecT_succ]
    ring
  | succ i =>
    simp [Patch.freq, Patch.block, freq, vecT_succ]
    rfl

variable {I J : Type} {a : ESU → V 3 → Matrix J I ℂ}

def lift (s : Short) (b : ESU → V 3 → Matrix J I ℂ) : FSym I J :=
  fun x ζ => s.φ (ζ 0) • b x (space ζ)

section
variable [Period] [Fintype I] [Fintype J] [KernelAPI] {s : Short}

theorem series_split (ha : CellDecay .cyl (lift s a))
    (m : Patch) (x : ESU) (u v : V 4) :
    ∑' k, osc k (u-v) • lift s a x (m.freq u *ᵥ freq k) =
      series s (u 0 - v 0) •
        ∑' k, osc k (space u - space v) • a x (m.sp.freq (space u) *ᵥ freq k) := by
  refine separate split (ha.summable m x u (u-v)) (fun l k => ?_)
  change osc (vecT l k) _ • lift _ _ _ (m.freq u *ᵥ freq (vecT l k)) = _
  rw [osc_split, freq_split, lift, vecT_zero, space_vecT]
  rw [smul_comm]
  simp only [mul_smul]
  rfl

theorem cell_split (ha : CellDecay .cyl (lift s a)) (x y : ESU) (i : Pane) (j : Bool) :
    cellKernel .cyl (meshChart (i,j)) oCut iCut (lift s a) x y =
      tileFn i x.1 • s.k (fold (x.1-y.1)) •
        cellKernel .space (spChart j) spMesh spMesh (fun p => a (x.1,p)) x.2 y.2 := by
  simp only [cellKernel, Page.weight, Page.half, Page.focus, Page.freq, ow, iw]
  rw [series_split ha]
  simp only [Patch.half, meshChart, Patch.focus, space_vecT, vecT_zero]
  by_cases hx : tileFn i x.1 = 0
  · rw [hx, zero_mul, zero_div, zero_mul, zero_smul, zero_smul]
  simp only [← Complex.coe_smul, smul_smul]
  refine congrArg (· • _) ?_
  rw [show s.k (fold (x.1-y.1)) = _ from (eq_div_iff (by norm_num : (8:ℂ) ≠ 0)).mpr
    ((mul_comm _ _).trans (series_eq s i x.1 y.1 hx).symm)]
  rw [div_mul_div_comm, mul_mul_mul_comm (√8), Real.mul_self_sqrt (by norm_num)]
  unfold ft
  push_cast
  ring

end

/-! ## The full kernels -/

def quant [Period] : FSym I J →ₗ[ℂ] COp I J :=
  leftAsym (fun _ => oCut) (fun _ => iCut)

section
variable [Period] [Fintype I] [Fintype J] [KernelAPI] [LocalGeoAPI]

theorem spatial {b : Page.space.Sym I J} (hb : CellDecay .space b) :
    RegularKernel .space (sleftRaw b) ∧
      kernel .space (sleftRaw b) =
        ∑ j, cellKernel .space (spChart j) spMesh spMesh b := by
  have hc : InCube (meshCap (n := 3)) := fun x h => meshCap_eq_zero (by linarith only [h])
  have hm : InCube spMesh := fun x h => spMesh_eq_zero (by linarith only [h])
  have H (j) := kernel_implant (spChart j) hm hm hc contDiff_spMesh.continuous
    contDiff_spMesh.continuous contDiff_meshCap.continuous hb
  simp only [spCap] at H
  rw [sleftRaw, LinearMap.sum_apply, kernel_sum]
  exact ⟨.sum (fun j _ => (H j).1), Finset.sum_congr rfl (fun j _ => (H j).2)⟩

theorem spacetime {b : FSym I J} (hb : CellDecay .cyl b) :
    RegularKernel .cyl (quant b) ∧
      kernel .cyl (quant b) =
        ∑ i, cellKernel .cyl (meshChart i) oCut iCut b := by
  have hc : InCube (meshCap (n := 4)) := fun x h => meshCap_eq_zero (by linarith only [h])
  have ho : InCube oCut := fun x h => by
    rw [oCut, mesh_eq_zero (by linarith only [h]), zero_mul]
  have hi : InCube iCut := fun x h => iCut_zero _ (by linarith only [h])
  have H (i) := kernel_implant (meshChart i) ho hi hc oCut_cd.continuous
    iCut_cd.continuous contDiff_meshCap.continuous hb
  simp only [oCap] at H
  rw [quant, leftAsym, LinearMap.sum_apply, kernel_sum]
  exact ⟨.sum (fun i _ => (H i).1), Finset.sum_congr rfl (fun i _ => (H i).2)⟩

theorem split_kernel [PaneAPI] {s : Short} (ha : CellDecay .cyl (lift s a))
    (hs : ∀ t, CellDecay .space (fun p => a (t,p))) (x y : ESU) :
    kernel .cyl (quant (lift s a)) x y =
      s.k (fold (x.1-y.1)) • kernel .space (sleftRaw (fun p => a (x.1,p))) x.2 y.2 := by
  rw [(spacetime ha).2, (spatial (hs x.1)).2, Fintype.sum_prod_type]
  simp only [Finset.sum_apply, cell_split ha, ← Finset.smul_sum, ← Finset.sum_smul,
    sum_tileFn, one_smul]

end

/-- An operator with such a kernel is exactly an instant operator
preceded by a temporal multiplier. Apply to one mode at a time. -/
theorem eq_instant [Period] [Fintype I] [Fintype J] [KernelAPI] [BaseAPI] [TimeAPI]
    {X : COp I J} {Y : ℝ → SOp I J} (hX : RegularKernel .cyl X)
    (hY : ∀ t, RegularKernel .space (Y t)) (s : Short)
    (eq : ∀ x y : ESU, kernel .cyl X x y =
      s.k (fold (x.1-y.1)) • kernel .space (Y x.1) x.2 y.2) :
    X = instantOp Y ⊚ MatOp.diag (fun q => s.φ (-tau q.1.1)) := by
  refine MatOp.ext fun r q => ?_
  rcases q with ⟨⟨l,n⟩,i⟩
  have phys (t) :
      (fun p => toFn (X.col ((l,n),i)) (t,p)) =
        s.φ (-tau l) • tmode l t • stoFn ((Y t).col (n,i)) := by
    funext p j
    simp only [Pi.smul_apply, smul_eq_mul]
    refine (hX.col_eval (l,n) i (t,p) j).trans ?_
    change _ = _ * (_ * Page.space.waves.fn _ _ _)
    have : SFinite Page.space.waves.μ := inferInstanceAs (SFinite area3)
    rw [(hY t).col_eval, ← mul_assoc, ← s.integral_mode, ← integral_prod_mul]
    change (∫ y : ESU, kernel .cyl X (t,p) y j i * cmode (l,n) y ∂cylVol) = _
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [eq, Matrix.smul_apply, smul_eq_mul, cmode, mul_mul_mul_comm]
    rfl
  rw [MatOp.mul_diag_get, mul_comm]
  suffices X.col ((l,n),i) = s.φ (-tau l) • (instantOp Y).col ((l,n),i) from congrFun this r
  obtain ⟨_,hb⟩ := hX.exists_mbd
  have hx := (hb.col ((l,n),i)).fits
  rw [instantOp_col, ← map_smul, ← coeff_toFn hx,
    ← byTime_scoeff ((CRep.to_fn hx).memLp.integrable (by norm_num))]
  refine congrArg byTime (funext fun t => ?_)
  obtain ⟨_,hg⟩ := (hY t).exists_mbd
  rw [phys, map_smul, map_smul, scoeff_stoFn (hg.col (n,i)).fits]
  rfl

end Tensor

section
variable {I J : Type}

def sliceQuant (a : ESU → V 3 → Matrix J I ℂ) (t : ℝ) : SOp I J :=
  sleftRaw fun p => a (t,p)

def fiberQuant [Period] (a : ESU → V 3 → Matrix J I ℂ) : COp I J :=
  instantOp (sliceQuant a)

theorem space_add (ζ : V 4) : ‖ζ‖ ≤ ‖ζ 0‖ + ‖space ζ‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  cases i using Fin.cases with
  | zero => exact le_add_of_nonneg_right (norm_nonneg _)
  | succ i => exact le_add_of_nonneg_of_le (norm_nonneg _) (norm_le_pi_norm (space ζ) i)

section
variable [Period] [Fintype I] [Fintype J] {a : ESU → V 3 → Matrix J I ℂ}

structure FiberSymbol (b : ESU → V 3 → Matrix J I ℂ) : Prop where
  per : Per b
  cont : Continuous (Function.uncurry b)
  supp : ∃ R, ∀ x ξ, R < ‖ξ‖ → b x ξ = 0

namespace FiberSymbol
variable [BaseAPI]

theorem bound (ha : FiberSymbol a) :
    ∃ C, ∀ x ξ, (1 + ‖ξ‖)^5 * ‖a x ξ‖ ≤ C := by
  obtain ⟨R,hR⟩ := ha.supp
  have hc : Continuous (fun z : ESU × V 3 => (1 + ‖z.2‖)^5 * ‖a z.1 z.2‖) :=
    Continuous.mul (by fun_prop) ha.cont.norm
  obtain ⟨C,hC⟩ := (((isCompact_Icc (a := 0) (b := Period.len)).prod isCompact_univ).prod
    (isCompact_closedBall 0 R)).bddAbove_image hc.continuousOn
  refine ⟨max C 0, fun x ξ => ?_⟩
  rcases lt_or_ge R ‖ξ‖ with h|h
  · rw [hR _ _ h, norm_zero, mul_zero]
    exact le_max_right ..
  rw [← ha.per.wrap x]
  refine le_max_of_le_left (hC ⟨(cylWrap x, ξ), ⟨⟨?_, trivial⟩, by simpa using h⟩, rfl⟩)
  exact Ioc_subset_Icc_self (by simpa only [zero_add, cylWrap, timeWrap] using toIocMod_mem_Ioc Period.len_pos 0 x.1)

theorem slice (ha : FiberSymbol a) (t : ℝ) : CellDecay .space (fun p => a (t,p)) where
  per := trivial
  cont := ha.cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  decay := by
    obtain ⟨C,hC⟩ := ha.bound
    exact ⟨C, fun p ξ => (le_div_iff₀' (by positivity)).mpr (hC _ _)⟩

theorem lift (ha : FiberSymbol a) (s : Short) : CellDecay .cyl (Tensor.lift s a) where
  per x := funext fun ζ => by rw [Tensor.lift, Tensor.lift, ha.per x]
  cont := by
    refine Continuous.smul (s.φ.continuous.comp ?_) (ha.cont.comp (continuous_fst.prodMk ?_))
    · fun_prop
    · fun_prop
  decay := by
    obtain ⟨C,hC⟩ := ha.bound
    have hb := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (5,0)) le_rfl le_rfl s.φ
    simp only [norm_iteratedFDeriv_zero] at hb
    obtain ⟨D,hD⟩ : ∃ D, ∀ r, (1+‖r‖)^5 * ‖s.φ r‖ ≤ D := ⟨_,hb⟩
    refine ⟨D * C, fun x ζ => (le_div_iff₀' (by positivity)).mpr ?_⟩
    rw [Tensor.lift, norm_smul]
    apply le_trans _ (mul_le_mul (hD (ζ 0)) (hC x (space ζ)) (by positivity)
      (le_trans (by positivity) (hD 0)))
    rw [mul_mul_mul_comm _ ‖s.φ _‖, ← mul_pow]
    gcongr
    nlinarith only [space_add ζ, mul_nonneg (norm_nonneg (ζ 0)) (norm_nonneg (space ζ))]

theorem tensor [TimeAPI] [KernelAPI] [LocalGeoAPI] [PaneAPI]
    (ha : FiberSymbol a) (s : Short) :
    fiberQuant a ⊚ MatOp.diag (fun q => s.φ (-tau q.1.1)) =
      Tensor.quant (Tensor.lift s a) :=
  (Tensor.eq_instant (Tensor.spacetime (ha.lift s)).1
    (fun t => (Tensor.spatial (ha.slice t)).1)
    s (Tensor.split_kernel (ha.lift s) ha.slice)).symm

/-! ## Exact left multiplication -/

variable {m : ESU → ℂ}

omit [BaseAPI] [Fintype I] [Fintype J] in
theorem smul (ha : FiberSymbol a) (hp : Per m) (hc : Continuous m) :
    FiberSymbol (fun x ξ => m x • a x ξ) where
  per x := funext fun _ => by beta_reduce; rw [hp x, ha.per x]
  cont := (hc.comp continuous_fst).smul ha.cont
  supp := by
    obtain ⟨r,h⟩ := ha.supp
    exact ⟨r, fun x ξ he => by rw [h x ξ he, smul_zero]⟩

open Tensor

theorem tensor_left [KernelAPI] [LocalGeoAPI] (ha : FiberSymbol a)
    (hp : Per m) (hc : Continuous m) (s : Short) :
    scalarOp m ⊚ quant (Tensor.lift s a) =
      quant (Tensor.lift s (fun x ξ => m x • a x ξ)) := by
  classical
  have p : Page.cyl.Per (fun x => scalarMat (I := J) (m x)) :=
    fun x => congrArg _ (hp x)
  have c := (scalarMat (I := J)).continuous_of_finiteDimensional.comp hc
  obtain ⟨r,e⟩ := spacetime (ha.lift s)
  obtain ⟨r',e'⟩ := spacetime ((ha.smul hp hc).lift s)
  refine (r.mop_mul p c).eq.symm.trans ((congrArg _ (funext fun x => funext fun y => ?_)).trans r'.eq)
  rw [r.kernel_mop_mul p c, scalarMat_eq, Matrix.smul_mul, Matrix.one_mul, e, e']
  simp only [Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [cellKernel, Tensor.lift]
  rw [smul_comm, ← tsum_const_smul'']
  refine congrArg (_ • ·) (tsum_congr fun k => ?_)
  rw [smul_comm (m x), smul_comm (m x)]

/-- Apply the tensor identity with multiplier nonvanishing at
a given input frequency; then use the kernel formula. -/
theorem left [TimeAPI] [KernelAPI] [LocalGeoAPI] [PaneAPI] (ha : FiberSymbol a)
    (hp : Per m) (hc : Continuous m) :
    scalarOp m ⊚ fiberQuant a = fiberQuant (fun x ξ => m x • a x ξ) := by
  refine MatOp.ext fun r q => ?_
  obtain ⟨s,h⟩ := exists_short (max 8 |-tau q.1.1|) (le_max_left ..)
  have eq := ha.tensor_left hp hc s
  rw [← ha.tensor, ← (ha.smul hp hc).tensor, ← MatOp.mul_assoc_diag] at eq
  apply mul_right_cancel₀ (h (-tau q.1.1) (le_max_right ..))
  simpa only [MatOp.mul_diag_get] using congrArg (fun X => X.get r q) eq

end FiberSymbol
end

theorem Tensor.principal [HPeriod] [LocalGeoAPI] [SymbolAPI]
    [Fintype I] [Fintype J] {b : Budget} {A : Hy ℝ} {r : ℝ} {a : Hy (FSym I J)}
    (ha : GlobalSymbol b A r a) :
    Principal b A r (quant a) a :=
  SymbolAPI.principal_leftAsym ha (fun _ => oCut_bump b) (fun _ => iCut_bump b)
    (Eventually.of_forall fun _ => partition)

end

open scoped Topology

variable {I J : Type} [Fintype I] [Fintype J]
variable {b : Budget} {A B p : Hy ℝ}

/-! ## Smooth annular symbols in normalized variables -/

/-- Smooth estimates of size B and support in a standard annulus, on
spatial symbols in normalized variables (scale already factored out). -/
structure Packet [HPeriod] (b : Budget) (B : Hy ℝ) (a : Hy (SpatialSym I J)) : Prop where
  per : Ev (Per a)
  supp : ∃ L : ℝ, 1 ≤ L ∧ Ev (∀ x ξ, a x ξ ≠ 0 → ‖ξ‖ ∈ Icc L⁻¹ L)
  jet (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) (ξ : Hy (V 3)) :
    AllJetAt b B (fun z : V 4 × V 3 => a (s.pt (x + z.1)) (ξ + z.2)) 0

/-- Return to physical frequencies at scale p. -/
def expand (p : ℝ) (a : SpatialSym I J) : SpatialSym I J :=
  fun q ξ => a q (p⁻¹ • ξ)

def ringA (χ : ℝ → ℝ) (p : ℝ) (a : SpatialSym I J) : SpatialSym I J :=
  fun q ξ => χ (rad ξ) • a q (p • ξ)

variable {a a' : Hy (SpatialSym I J)}

theorem uncenter {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Hy E} {f : Hy (E → F)}
    (h : AllJetAt b B (fun z => f (x+z)) 0) : AllJetAt b B f x := by
  have : AllJetAt b B (fun z => f (x+z)) (-x+x) := by simpa only [neg_add_cancel]
  simpa only [add_neg_cancel_left] using AllJetAt.comp_add_left (-x) this

section
variable [HPeriod]

namespace Packet

theorem mono (ha : Packet b A a) (le : A ≲[b] B) : Packet b B a where
  per := ha.per
  supp := ha.supp
  jet s x hx ξ := (ha.jet s x hx ξ).mono le

theorem congr (ha : Packet b B a) (e : Ev (a = a')) : Packet b B a' where
  per := by filter_upwards [ha.per, e] with i h e; rwa [← e]
  supp := by
    obtain ⟨L,h,hL⟩ := ha.supp
    refine ⟨L,h,?_⟩
    filter_upwards [hL, e] with i h' e
    rwa [← e]
  jet s x hx ξ := (ha.jet s x hx ξ).congr (e.mono fun e => by rw [e])

theorem neg (ha : Packet b B a) : Packet b B (-a) where
  per := ha.per.mono fun h => h.neg
  supp := by simpa using ha.supp
  jet s x hx ξ := (ha.jet s x hx ξ).neg

theorem add (ha : Packet b B a) (ha' : Packet b B a') : Packet b B (a+a') where
  per := (ha.per.and ha'.per).mono fun h => h.1.add h.2
  supp := by
    obtain ⟨L,h,hL⟩ := ha.supp
    obtain ⟨K,g,gK⟩ := ha'.supp
    refine ⟨max L K, le_max_of_le_left h, ?_⟩
    filter_upwards [hL, gK] with i hL gK
    simp only [Pi.add_apply]
    intro x ξ ne
    by_cases e : a x ξ = 0
    · rw [e, zero_add] at ne
      exact Icc_subset_Icc (by gcongr; exact le_max_right ..) (le_max_right ..) (gK x ξ ne)
    exact Icc_subset_Icc (by gcongr; exact le_max_left ..) (le_max_left ..) (hL x ξ e)
  jet s x hx ξ := (ha.jet s x hx ξ).add (ha'.jet s x hx ξ)

/-- Uncentering. -/
theorem direct (ha : Packet b B a) (s : Hy Patch) (x : Hy (V 4))
    (hx : Ev (‖x‖ ≤ 1/4)) (ξ : Hy (V 3)) :
    AllJetAt b B (fun z : V 4 × V 3 => a (s.pt z.1) z.2) (x, ξ) :=
  uncenter (ha.jet s x hx ξ)

theorem continuous [LocalGeoAPI] (ha : Packet b B a) :
    Ev (Continuous (Function.uncurry a)) := by
  have h : Ev (∀ (s : Patch) (x : V 4), ‖x‖ ≤ 1/4 → ∀ ξ,
      ContinuousAt (fun z : V 4 × V 3 => a (s.pt z.1) z.2) (x,ξ)) :=
    ev_forall.mpr fun s => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun ξ => (ha.direct s x hx ξ 0).cd.mono fun g => g.continuousAt
  filter_upwards [h] with i h
  rw [continuous_iff_continuousAt]
  rintro ⟨q,ξ⟩
  obtain ⟨s,x,hx,rfl⟩ := Patch.cover q
  let f := fun z : ESU × V 3 => (s.loc z.1, z.2)
  have hc : ContinuousAt f (s.pt x, ξ) :=
    ContinuousAt.prodMk ((s.cdAt_loc (s.valid_pt x)).continuousAt.comp
      (x := (s.pt x,ξ)) (f := Prod.fst) continuousAt_fst) continuousAt_snd
  have := h s x (by linarith) ξ
  rw [← show f (s.pt x, ξ) = (x,ξ) by simp [f, s.loc_pt]] at this
  refine (this.comp hc).congr ?_
  filter_upwards [continuousAt_fst.eventually (s.isOpen_valid.mem_nhds (s.valid_pt x))]
    with z hz
  change a (s.pt (s.loc z.1)) z.2 = _
  rw [s.pt_loc hz]; rfl

theorem fiber [LocalGeoAPI] (ha : Packet b B a) (hp : Ev (0 < p)) :
    Ev (FiberSymbol (expand p a)) := by
  obtain ⟨L,_,h⟩ := ha.supp
  filter_upwards [ha.per, ha.continuous, h, hp] with i per cont h hp
  refine ⟨fun x => funext fun ξ => congrFun (per x) _, cont.comp
    (continuous_fst.prodMk ((continuous_const (y := p⁻¹)).smul continuous_snd)), p*L, ?_⟩
  intro x ξ he
  by_contra e
  have := (h x _ e).2
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hp] at this
  exact this.not_gt he

end Packet

end

theorem radJ (ξ : V 3) : rad ξ ≤ 2 * ‖ξ‖ :=
  (rad_le ξ).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (norm_nonneg ξ))

variable {χ : ℝ → ℝ}

theorem support_ring (hχ : RingCut χ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ ξ : V 3, χ (rad ξ) ≠ 0 → ‖ξ‖ ∈ Icc L⁻¹ L := by
  obtain ⟨K,hK,h⟩ := hχ.supp
  refine ⟨2*K, by bound, fun ξ he => ?_⟩
  rw [mul_inv]
  constructor
  · exact (inv_mul_le_iff₀ zero_lt_two).mpr ((h _ he).1.trans (radJ ξ))
  · exact (norm_le_rad ξ).trans ((h _ he).2.trans (by linarith only [hK]))

theorem jetId (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Budget) :
    AllJetAt b 1 (fun x : E => x) 0 := .id (by simp only [norm_zero]; exact .zero)

theorem brkAnn {L p : ℝ} (hL : 1 ≤ L) (hp : 1 ≤ p)
    {ξ : V 3} (hξ : ‖ξ‖ ∈ Icc L⁻¹ L) :
    Near (1 + 3 * L) (brk (p • ξ)) p := by
  have eq : ‖p • ξ‖ = ‖ξ‖ * p := by rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
  have : 0 < L := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul (by linarith only [hL] : L ≤ _) (norm_le_brk _)
      (by positivity) (by positivity))
    rw [← inv_mul_le_iff₀ this, eq]
    exact mul_le_mul_of_nonneg_right hξ.1 (by positivity)
  · apply (brk_le _).trans
    rw [Fintype.card_fin, eq, add_mul, mul_assoc]
    norm_num
    gcongr
    exact hξ.2

theorem near_ratio {L : ℝ} (hL : 1 ≤ L) {x y : Hy ℝ}
    (h : Ev (Near L x y)) (hy : Ev (0 < y)) :
    x / y ≲[b] 1 := by
  refine Budget.Bound.trans (.of_abs_le ?_) (.const L)
  filter_upwards [h,hy] with i h hy
  have hh := (near_iff hL hy).mp h
  rw [abs_of_pos ((show 0 < L⁻¹ by positivity).trans_le hh.1)]
  exact hh.2.trans (le_abs_self _)

section
variable [HPeriod] {m : ℝ}

theorem packet_jet {L : ℝ} (ha : SpatialSymbol b A m a) (hp : Ev (1 ≤ p))
    (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4))
    (hL : 1 ≤ L) (ξ : Hy (V 3)) (hξ : Ev (‖ξ‖ ∈ Icc L⁻¹ L)) :
    AllJetAt b (A * p^m)
      (fun z : V 4 × V 3 => a (s.pt (x + z.1)) (p • (ξ + z.2))) 0 := by
  let d : Hy ℝ := brk (p • ξ)
  have e : Ev (Near (1 + 3 * L) d p) :=
    (hp.and hξ).mono fun h => brkAnn hL h.1 h.2
  have hD : 1 ≤ 1 + 3 * L := by bound
  have j := ha.jet s x hx L⁻¹ (by positivity) (p • ξ) (by
    filter_upwards [hp,hξ] with i hp hξ
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact hξ.1.trans (le_mul_of_one_le_left (norm_nonneg _) hp))
  have hd : Ev (0 < d) := .of_forall (brk_pos _)
  have t : AllJetAt b 1 (fun z : V 4 × V 3 => (p/d) • z.2) 0 := by
    simpa only [one_mul] using
      (jetId _ b).snd.const_smul (near_ratio hD (e.mono fun h => h.symm) hd)
  have jc := ((jetId _ b).fst.prodMk t).comp_left
    (j.congr_point (.of_forall (by intro; exact Prod.ext rfl (smul_zero _).symm)))
  refine (jc.mono (.mul .rfl (near_power hD e (hp.mono fun h => by positivity) m))).congr ?_
  refine hd.mono fun hd => Eventually.of_forall fun z => ?_
  dsimp [d]
  rw [smul_smul, mul_div_cancel₀ _ hd.ne', smul_add]

/-- An annular piece of a spatial symbol satisfies packet estimates. -/
theorem packet_ring (ha : SpatialSymbol b A m a) (hp : Ev (1 ≤ p)) (hχ : RingCut χ) :
    Packet b (A * p^m) (ringA χ p a) := by
  obtain ⟨L,hL,h⟩ := support_ring hχ
  have lo : 0 < L⁻¹ := by positivity
  constructor
  · filter_upwards [ha.per,hp] with i per hp
    intro x; funext ξ
    simp only [ringA]
    by_cases e : χ (rad ξ) = 0
    · simp [e]
    congr 1
    exact per _ (smul_ne_zero (by positivity) (norm_pos_iff.mp (lo.trans_le (h ξ e).1))) x
  · exact ⟨L,hL,.of_forall (fun _ ξ ne => h ξ (left_ne_zero_of_smul ne))⟩
  intro s x hx ξ
  by_cases e : Ev (‖ξ‖ ∈ Icc L⁻¹ L)
  · have c : AllJetAt b 1 (fun η : V 3 => χ (rad η)) ξ :=
      .of_compact (isCompact_closedBall (0 : V 3) L |>.of_isClosed_subset
        (isClosed_Icc.preimage continuous_norm)
        (fun η (h : ‖η‖ ∈ Icc L⁻¹ L) => by simpa using h.2))
        (fun η h => hχ.smooth.contDiffAt.comp η
          (contDiffAt_rad (norm_pos_iff.mp (lo.trans_le h.1)))) e
    have cz := (jetId (V 4 × V 3) b).snd.comp_left
      (AllJetAt.comp_add_left ξ (c.congr_point (.of_forall (by simp))))
    simpa only [one_mul, ringA] using! cz.smul (packet_jet ha hp s x hx hL ξ e)
  · refine AllJetAt.zero.congr ((ev_not.mpr e).mono fun e => ?_)
    have f : Continuous (fun z : V 4 × V 3 => ‖ξ + z.2‖) := by fun_prop
    filter_upwards [f.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds (by simpa using e))]
      with z hz
    rw [ringA, not_ne_iff.mp (mt (h _) hz), zero_smul]

end

/-! ## The low pass -/

def lowFn (δ : ℝ) : ℝ → ℂ :=
  fun t => Real.smoothTransition (1 - (t / δ)^2)

section
variable {δ : ℝ}

theorem lowFn_supp (hδ : 0 < δ) {t : ℝ} (h : lowFn δ t ≠ 0) : |t| ≤ δ := by
  contrapose! h
  exact Complex.ofReal_eq_zero.mpr (Real.smoothTransition.zero_of_nonpos (by
    rw [← sq_abs, abs_div, abs_of_pos hδ, sub_nonpos]
    exact one_le_pow₀ ((one_le_div hδ).mpr h.le)))

theorem lowFn_compact (hδ : 0 < δ) : HasCompactSupport (lowFn δ) :=
  .of_support_subset_isCompact isCompact_Icc (fun _ h => abs_le.mp (lowFn_supp hδ h))

theorem lowFn_cd : ContDiff ℝ ∞ (lowFn δ) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem lowFn_zero : lowFn δ 0 = 1 := by simp [lowFn]

variable [Period]

def kfun (δ p : ℝ) (s : ℝ) : ℂ := clipKernel (lowFn δ) p (0-s)

/-- Temporal low pass of a symbol; bandwidth δp.
Integral form convenient for differentiating; also a finite
trigonometric polynomial (`low_trig`). -/
def low (δ p : ℝ) (a : SpatialSym I J) : SpatialSym I J :=
  fun x ξ => ∫ s, kfun δ p s • a (x.1+s,x.2) ξ ∂timeVol

variable [BaseAPI]

def notes (u : ℝ) : Finset ℤ := (finite_tau u).toFinset

theorem mem_notes {u : ℝ} {k : ℤ} : k ∈ notes u ↔ |tau k| ≤ u := Finite.mem_toFinset _

variable {p : ℝ} (hδ : 0 < δ) (hp : 0 < p)
include hδ hp

theorem kfun_eq :
    kfun δ p = fun s =>
      ∑ k ∈ notes (δ*p), (lowFn δ (tau k / p) / Period.len) * tchar (-k) s := by
  funext s
  rw [kfun, clipKernel, tsum_eq_sum (s := notes (δ*p)), Finset.sum_div]
  · simp only [zero_sub, tchar_neg, div_mul_eq_mul_div]
  · intro k hk
    by_contra h
    have e := lowFn_supp hδ (left_ne_zero_of_mul h)
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at e
    exact hk (mem_notes.mpr e)

variable [TimeAPI]

theorem kfun_cd : ContDiff ℝ ∞ (kfun δ p) := by
  rw [kfun_eq hδ hp]
  exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_tchar _)

theorem kfun_mass : (∫ s, kfun δ p s ∂timeVol) = 1 := by
  rw [kfun_eq hδ hp, integral_finsetSum]
  · trans ∑ k ∈ notes (δ*p), lowFn δ (tau k / p) * tmean (tchar (-k)) 0
    · apply Finset.sum_congr rfl
      intro k hk
      simp only [integral_const_mul, tmean, neg_zero, tchar_freq_zero, smul_eq_mul,
        one_mul, div_eq_mul_inv, mul_assoc]
    · have hz : (0 : ℤ) ∈ notes (δ*p) := mem_notes.mpr (by rw [tau_zero, abs_zero]; positivity)
      simp [tmean_tchar, unit, Pi.single_apply, hz, lowFn_zero,
        show ∀ x : ℤ, 0 = -x ↔ x = 0 from fun _ => eq_comm.trans neg_eq_zero]
  · exact fun _ _ =>
      (memLp_timeVol (continuous_const.mul (contDiff_tchar _).continuous)).integrable le_rfl

omit hδ hp [BaseAPI] in
private theorem changeTime {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) (hf' : Function.Periodic f Period.len) (t : ℝ) :
    (∫ s, f (t + s) ∂timeVol) = ∫ s, f s ∂timeVol := by
  rw [timeVol, ← intervalIntegral.integral_of_le Period.len_pos.le,
    intervalIntegral.integral_comp_add_left, add_zero]
  exact time_integral hf' ((memLp_timeVol hf).integrable le_rfl) _

variable {a : SpatialSym I J}

theorem low_trig (cont : Continuous (Function.uncurry a)) (per : Per a) :
    ∃ c : ℤ → S3 → V 3 → Matrix J I ℂ, ∀ t q ξ,
      low δ p a (t,q) ξ = ∑ k ∈ notes (δ*p), tchar k t • c k q ξ := by
  let b := fun k => lowFn δ (tau k / p) / Period.len
  let f := fun k q ξ t => (b k * tchar (-k) t) • a (t,q) ξ
  refine ⟨fun k q ξ => ∫ s, f k q ξ s ∂timeVol, fun t q ξ => ?_⟩
  have ca : Continuous (fun s : ℝ => a (s,q) ξ) :=
    cont.comp ((continuous_id.prodMk (continuous_const (y := q))).prodMk
      (continuous_const (y := ξ)))
  simp only [low, kfun_eq hδ hp, Finset.sum_smul]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [← changeTime (f := f k q ξ) _ _ t, ← integral_smul]
    · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [f, tchar_add, smul_smul, mul_left_comm (tchar k t) (b k),
        ← mul_assoc (tchar k t) (tchar (-k) t), ← tchar_freq_add, add_neg_cancel,
        tchar_freq_zero, one_mul]
      rfl
    · exact (continuous_const.mul (contDiff_tchar _).continuous).smul ca
    · intro s
      unfold f
      rw [periodic_tchar (-k) s]
      congr 1
      exact congrFun (per (s,q)) ξ
  · intro k _
    exact (memLp_timeVol ((continuous_const.mul (contDiff_tchar _).continuous).smul
      (ca.comp ((continuous_const (y := t)).add continuous_id)))).integrable le_rfl

theorem low_sub (cont : Continuous (Function.uncurry a)) (x : ESU) (ξ : V 3) :
    low δ p a x ξ - a x ξ =
      ∫ s, kfun δ p s • (a (x.1+s,x.2) ξ - a x ξ) ∂timeVol := by
  have k := (kfun_cd hδ hp).continuous
  simp only [smul_sub]
  rw [integral_sub, integral_smul_const, kfun_mass hδ hp, one_smul, low]
  · have ca : Continuous (fun s : ℝ => a (x.1+s,x.2) ξ) :=
      cont.comp ((((continuous_const (y := x.1)).add continuous_id).prodMk
        (continuous_const (y := x.2))).prodMk (continuous_const (y := ξ)))
    exact (memLp_timeVol (k.smul ca)).integrable le_rfl
  · exact (memLp_timeVol (k.smul continuous_const)).integrable le_rfl

end

/-! ## Estimates for the low pass -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [HPeriod]

-- Weighted jet bound. Integrate a compact joint family over time.
-- Bound a jet of the integral by control of the jet at each fixed
-- parameter, instead of joint jets (those could hit a sharp kernel).

private theorem kernel_jet {f : Hy (E → ℝ → F)} {x : Hy E} {g : Hy (ℝ → ℝ)}
    (hg : Ev (∀ t, 0 ≤ g t)) (gi : Ev (Continuous g)) (mass : (∫ t, g t ∂timeVol) ≲[b] 1)
    (hc : ∀ (t : Hy ℝ) (k : ℕ), Ev (ContDiffAt ℝ k (Function.uncurry f) (x, t)))
    (bound : ∀ t : Hy ℝ, AllJetAt b (A * g t) (fun z => f z t) x) :
    AllJetAt b A (fun z => ∫ t, f z t ∂timeVol) x := by
  intro k
  obtain ⟨C, hb, _, hC⟩ := jetAt_uniform b (fun _ => True) (fun _ => k) (fun t => A * g t)
    (fun t z => f z t) (fun _ => x) (fun t _ => bound t k)
  refine JetAt.of_bound (hb.mul_left ?_ : C * (|A| * ∫ t, g t ∂timeVol) ≲[b] A) ?_
  · simpa only [mul_one] using (Budget.Bound.refl (b := b) A).abs.mul mass
  have hc' : Ev (∀ t, ContDiffAt ℝ k (Function.uncurry f) (x, t)) :=
    ev_forall.mpr fun t => hc t k
  filter_upwards [hC, hc', hg, gi] with i hC hc hg gi
  simp only [timeVol, ← integral_Icc_eq_integral_Ioc]
  refine ⟨contDiffAt_setIntegral_compact isCompact_Icc (fun t _ => hc t) (by simp), ?_⟩
  rw [← integral_const_mul, ← integral_const_mul]
  apply jnorm_le_iff.mpr
  intro j hj
  rw [iteratedFDeriv_setIntegral_compact isCompact_Icc
    (fun t _ => (hc t).of_le (by exact_mod_cast hj))]
  apply norm_integral_le_of_norm_le
    ((continuous_const.mul (continuous_const.mul gi)).continuousOn.integrableOn_compact isCompact_Icc)
  refine .of_forall fun t => (iteratedFDeriv_le_jnorm hj).trans ((hC t trivial).2.trans ?_)
  rw [abs_mul, abs_of_nonneg (hg t)]
  exact le_rfl

end

abbrev Pair := V 4 × V 3

-- Local chart expression with extra parameter for time translation.

def probe (a : SpatialSym I J) (s : Patch) (x : V 4) (ξ : V 3)
    (w : Pair × ℝ) : Matrix J I ℂ :=
  let q := s.pt (x + w.1.1)
  a (q.1 + w.2, q.2) (ξ + w.1.2)

namespace Packet
variable [HPeriod] (ha : Packet b B a)
  (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) (ξ : Hy (V 3))
include ha hx

-- Joint estimates with time translation, even at edge of cube:
-- measured at (zero chart variation, arbitrary translation) via
-- translating the center of the patch.

theorem jet_probe (t : Hy ℝ) : AllJetAt b B (probe a s x ξ) (0,t) := by
  let v : V 4 := Pi.single 0 (1/8)
  let f (w : Pair × ℝ) := (w.1.1 + w.2 • v, w.1.2)
  have j : AllJetAt b 1 f 0 := .of_near (by unfold f; fun_prop) tendsto_const_nhds
  have j' := ha.jet ⟨s.sp, s.t + t⟩ x hx ξ
  have j'' := j.comp_left (j'.congr_point (.of_forall (by intro; ext <;> simp [f])))
  apply uncenter
  refine j''.congr (.of_forall (Eventually.of_forall fun w => ?_))
  have e : space (x + (w.1.1 + w.2 • v)) = space (x+w.1.1) := by
    ext i
    simp [space, v]
  simp only [probe, Patch.pt, Prod.fst_add, Prod.snd_add, zero_add, f, e,
    Pi.add_apply, Pi.smul_apply, v, Pi.single_eq_same, smul_eq_mul]
  ring_nf

-- Difference of the jets costs an extra factor of time arc.

theorem jet_diff (t : Hy ℝ) :
    AllJetAt b (B * arc 0 t)
      (fun z => probe a s x ξ (z,t) - probe a s x ξ (z,0)) 0 := by
  have hf (u : Hy ℝ) : AllJetAt b 1 (fun z : Pair => (z,u) - (0,u)) 0 := by
    simp only [Prod.mk_sub_mk, sub_zero, sub_self]
    exact (jetId _ b).prodMk .zero
  have j := AllJetAt.comp_sub_centered (A := arc 0 t)
    (f := fun z => (z,fold t)) (g := fun z => (z,0))
    (by
      simp only [Prod.mk_sub_mk, sub_self, sub_zero]
      exact AllJetAt.zero.prodMk (.const (.of_ev_eq
        (.of_forall (by intro; rw [arc_comm, arc, sub_zero, Real.norm_eq_abs])))))
    (hf _) (hf _)
    (fun w hw => (ha.jet_probe s x hx ξ w.2).congr_point (hw.mono fun h => by
      refine Prod.ext ?_ rfl
      obtain ⟨_,_,_,_,_,e⟩ := h
      rw [← e]
      simp))
  refine j.congr (ha.per.mono fun per => Eventually.of_forall fun z => ?_)
  obtain ⟨n,e⟩ := exists_fold t
  simp only [probe,e,← add_assoc]
  congr 1
  exact congrFun ((per.periodic _).zsmul n _).symm _

end Packet

theorem cont_arc [Period] : Continuous (arc 0) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => ?_)).continuous
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  apply le_trans _ (arc_le x y)
  have hy := arc_triangle 0 y x
  rw [arc_comm y] at hy
  exact abs_le.mpr ⟨by linarith only [arc_triangle 0 x y], by linarith only [hy]⟩

namespace Packet
variable [HPeriod] [LocalGeoAPI] [BaseAPI] [TimeAPI] [StarFacts.Kernel]
  {δ : ℝ} (ha : Packet b B a) (hp : Ev (1 ≤ p)) (hδ : 0 < δ)
include ha hp hδ

-- Integrate these differences against the low pass kernel.

theorem errorJet (s : Hy Patch) (x : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1/4)) (ξ : Hy (V 3)) :
    AllJetAt b (B * p⁻¹)
      (fun z : Pair => (low δ p a - a) (s.pt (x + z.1)) (ξ + z.2)) 0 := by
  let g : Hy (ℝ → ℝ) := fun t => (1 + p * arc 0 t) * ‖kfun δ p t‖
  let P : Hy (Pair × ℝ → Matrix J I ℂ) := probe a s x ξ
  let f : Hy (Pair → ℝ → Matrix J I ℂ) := fun z t => kfun δ p t • (P (z,t) - P (z,0))
  have hn : Ev (∀ t, 0 ≤ g t) := by
    filter_upwards [hp] with i hp
    intro t
    have := arc_nonneg 0 t
    unfold g
    positivity
  have hg : Ev (Continuous g) :=
    hp.mono fun h => (continuous_const.add (continuous_const.mul cont_arc)).mul
      (kfun_cd hδ (by positivity)).continuous.norm
  have mass : (∫ t, g t ∂timeVol) ≲[b] 1 := by
    obtain ⟨C,hC⟩ := clipKernel_mass lowFn_cd (lowFn_compact hδ) 1
    simp only [pow_one] at hC
    exact Budget.Bound.trans (.of_le (hn.mono fun h => integral_nonneg h)
      (hp.mono fun h => hC h 0)) (.const C)
  suffices j : AllJetAt b (B * p⁻¹) (fun z => ∫ t, f z t ∂timeVol) 0 by
    apply j.congr
    filter_upwards [hp,ha.continuous] with i hp cont
    simp only [Pi.sub_apply, low_sub hδ (by positivity : 0 < p) cont, f, P, probe, add_zero,
      Prod.mk.eta]
    rfl
  apply kernel_jet hn hg mass
  · intro t k
    have hc (u : Hy ℝ) : Ev (ContDiffAt ℝ k P (0,u)) :=
      (ha.jet_probe s x hx ξ u k).cd
    filter_upwards [hc t, hc 0, hp] with i ht h0 hp
    exact ((contDiff_infty.mp (kfun_cd hδ (by positivity : 0 < p)) k).comp
      contDiff_snd).contDiffAt.smul
      (ht.sub (h0.comp (0,t) (contDiffAt_fst.prodMk contDiffAt_const)))
  · intro t
    refine (AllJetAt.bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
      (.const (.refl ‖kfun δ p t‖)) (ha.jet_diff s x hx ξ t)).mono ?_
    apply Budget.Bound.of_abs_le
    filter_upwards [hp] with i hp
    have h : 0 < p := by positivity
    unfold g
    rw [mul_assoc, mul_comm _ (B * _), mul_assoc, abs_mul, abs_mul B,
      ← mul_assoc p⁻¹, inv_mul_eq_div]
    have he : arc 0 t ≤ (1 + p * arc 0 t) / p :=
      (le_div_iff₀' h).mpr (le_add_of_nonneg_left zero_le_one)
    rw [abs_mul, abs_mul (_ / _), abs_of_nonneg (arc_nonneg ..),
      abs_of_nonneg ((arc_nonneg ..).trans he)]
    gcongr

/-- Low pass equals identity plus a packet error one power smaller. -/
theorem error : Packet b (B * p⁻¹) (low δ p a - a) where
  per := by
    filter_upwards [ha.per, ha.continuous, hp] with i per cont hp
    obtain ⟨c,e⟩ := low_trig hδ (by positivity : 0 < p) cont per
    refine Per.sub ?_ per
    intro ⟨t,q⟩
    funext ξ
    change low _ _ _ (t+_,q) ξ = _
    simp only [e, tchar_add, tchar_len, mul_one]
  supp := by
    obtain ⟨L,hL,h⟩ := ha.supp
    refine ⟨L,hL,h.mono fun h x ξ => ?_⟩
    contrapose!
    intro hξ
    have e (y) : a y ξ = 0 := not_ne_iff.mp (mt (h _ _) hξ)
    simp [low,e]
  jet := ha.errorJet hp hδ

end Packet

/-! ## Strict temporal bandwidth -/

/-- Multiply on the left by a spatial scalar. -/
def paint (m : S3 → ℂ) (a : SpatialSym I J) : SpatialSym I J :=
  fun q ξ => m q.2 • a q ξ

section
variable [Period]

/-- Exact time bandwidth of a spatial family. -/
structure Slim (r : ℝ) (Y : ℝ → SOp I J) : Prop where
  per : Function.Periodic Y Period.len
  cont (j i) : Continuous (fun t => (Y t).get j i)
  band (j i) (h : (instantOp Y).get j i ≠ 0) :
    |tau j.1.1 - tau i.1.1| ≤ r

variable [BaseAPI] [TimeAPI]

omit [Fintype I] [Fintype J] in
theorem slim_of_trig {r : ℝ} (c : ℤ → SOp I J) :
    Slim r (fun t => ∑ k ∈ notes r, tchar k t • c k) where
  per t := by simp [tchar_add]
  cont j i := by
    simp only [MatOp.sum_get, MatOp.smul_get]
    exact continuous_finsetSum _ fun _ _ => (contDiff_tchar _).continuous.smul continuous_const
  band j i := by
    rw [← tau_sub, ← mem_notes]
    contrapose!
    intro h
    rw [instantOp_get]
    apply mul_eq_zero_of_right
    simp only [MatOp.sum_get, MatOp.smul_get]
    let v (k) := (Period.len.sqrt : ℂ) * (c k).get (j.1.2,j.2) (i.1.2,i.2)
    have e (k t) :
        tchar k t • (c k).get (j.1.2,j.2) (i.1.2,i.2) = (v k • tmode k) t := by
      have : (√Period.len : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr Period.len_pos).ne'
      simp only [Pi.smul_apply, smul_eq_mul, v, tmode]
      field_simp
    simp only [e, ← Finset.sum_apply, map_sum, map_smul, tcoeff_tmode]
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun k hk => by
      simp [unit, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hk h).symm]

/-- Low pass, also dropping a bounded initial range of scales. -/
def clipLow (δ Q p : ℝ) (a : SpatialSym I J) : SpatialSym I J :=
  if Q < p then low δ p a else 0

theorem slim_clip {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p) {a : SpatialSym I J}
    (cont : Continuous (Function.uncurry a)) (per : Per a) (m : S3 → ℂ) (Q : ℝ) :
    Slim (δ*p) (sliceQuant (paint m (expand p (clipLow δ Q p a)))) := by
  have trig : ∃ c : ℤ → S3 → V 3 → Matrix J I ℂ, ∀ t q ξ,
      clipLow δ Q p a (t,q) ξ = ∑ k ∈ notes (δ*p), tchar k t • c k q ξ := by
    unfold clipLow
    split
    · exact low_trig hδ hp cont per
    · exact ⟨0, by simp⟩
  obtain ⟨c,e⟩ := trig
  let f := fun k q ξ => m q • c k q (p⁻¹ • ξ)
  convert slim_of_trig (fun k => sleftRaw (f k)) using 1
  funext t
  simp only [sliceQuant, ← map_smul, ← map_sum]
  congr 1
  funext q ξ
  simp only [paint, expand, e, Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, f,
    smul_comm (m q)]
end

theorem inv_small (hp : Ev (1 ≤ p)) : p⁻¹ ≲[b] 1 := by
  apply Budget.Bound.of_abs_le
  filter_upwards [hp] with i hp
  rw [abs_of_pos (by positivity), abs_one]
  exact inv_le_one_of_one_le₀ hp

namespace Packet

variable [HPeriod] [LocalGeoAPI] [BaseAPI] [TimeAPI] [StarFacts.Kernel] {δ : ℝ}

theorem clipError (ha : Packet b B a) (hp : Ev (1 ≤ p)) (hδ : 0 < δ) (Q : ℝ) :
    Packet b (B * p⁻¹) (clipLow δ Q p a - a) := by
  by_cases e : Ev (Q < p)
  · exact (ha.error hp hδ).congr (e.mono fun h => by rw [clipLow, ite_eq_left h])
  refine (ha.neg.mono ?_).congr ((ev_not.mpr e).mono fun h => by rw [clipLow, ite_eq_right h, zero_sub])
  refine Budget.Bound.trans (.of_abs_le ?_) ((Budget.Bound.const Q).mul_left .rfl)
  filter_upwards [hp, ev_not.mpr e] with i hp h
  have ht : p ≤ |Q| := (not_lt.mp h).trans (le_abs_self _)
  rw [mul_left_comm, ← div_eq_mul_inv, abs_mul, abs_div, abs_of_pos (by positivity : 0 < p)]
  exact le_mul_of_one_le_right (abs_nonneg _) ((one_le_div (by positivity)).mpr ht)

theorem clip (ha : Packet b B a) (hp : Ev (1 ≤ p)) (hδ : 0 < δ) (Q : ℝ) :
    Packet b B (clipLow δ Q p a) := by
  simpa only [sub_add_cancel] using
    ((ha.clipError hp hδ Q).mono (.mul_right .rfl (inv_small hp))).add ha

end Packet

/-! ## Temporal smoothing yields full cylinder principal estimates -/

theorem falling (b : Budget) (φ : 𝓢(ℝ,ℂ)) (x : Hy ℝ) (m : ℝ) :
    AllJetAt b ((1+‖x‖)^m) φ x := by
  intro k
  let n := ⌈-m⌉₊
  obtain ⟨C,hC⟩ : ∃ C, ∀ j ≤ k, ∀ y,
      (1+‖y‖)^n * ‖iteratedFDeriv ℝ j φ y‖ ≤ C :=
    ⟨_, fun _ hj => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (n,k)) le_rfl hj φ⟩
  refine .of_bound ((Budget.Bound.const C).mul_left .rfl)
    (.of_forall ⟨(contDiff_infty.mp (φ.smooth _) k).contDiffAt, jnorm_le_iff.mpr fun j hj => ?_⟩)
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _),
    div_eq_inv_mul, ← Real.rpow_neg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hC _ hj x)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)

-- Change frequency scale by a factor t, where all powers have been budgeted.

private theorem jetDil {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (PS 4 → E)} {L : ℝ} (hL : 1 ≤ L) (t : Hy ℝ) (ht : Ev (1 ≤ L*t))
    (hf : ∀ m : ℝ, AllJetAt b (t^m * B) f 0) (m : ℝ) :
    AllJetAt b (t^m * B) (fun z : PS 4 => f (z.1, t • z.2)) 0 := by
  intro k
  let P : Hy (PS 4 →L[ℝ] PS 4) := (ContinuousLinearMap.id ..).prodMap
    (t • ContinuousLinearMap.id ..)
  have pos : Ev (0 < t) := ht.mono fun h => pos_of_mul_pos_right (by positivity) (by positivity)
  have j : JetAt b k ((L*t)^k * (t^(m-k)*B)) (fun z => f (P z)) 0 := by
    have c := (hf (m-k) k).congr_point (.of_forall (map_zero P).symm)
    apply JetAt.of_bound (.mul .rfl c.bound)
    filter_upwards [ht, pos, c.cd] with i h p cd
    refine ⟨cd.comp 0 P.contDiff.contDiffAt, (jnorm_comp_clm P cd).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (jnorm_nonneg ..))⟩
    refine max_le h (P.opNorm_le_bound (by positivity) fun z => ?_)
    change ‖(z.1,t • z.2)‖ ≤ _
    rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg p.le]
    exact max_le ((norm_fst_le z).trans (le_mul_of_one_le_left (norm_nonneg _) h))
      (mul_le_mul (le_mul_of_one_le_left p.le hL) (norm_snd_le z) (norm_nonneg _) (by positivity))
  refine j.mono (Budget.Bound.trans (.of_ev_eq ?_) ((Budget.Bound.const (L^k)).mul_left .rfl))
  filter_upwards [pos] with i p
  rw [mul_pow, mul_assoc, ← mul_assoc (t^k), ← Real.rpow_natCast t,
    ← Real.rpow_add p, add_sub_cancel]

theorem space_norm (ζ : V 4) : ‖space ζ‖ ≤ ‖ζ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg ζ)).mpr fun i => norm_le_pi_norm ζ i.succ

private theorem scaleNear {L p : ℝ} (hL : 1 ≤ L) (hp : 1 ≤ p) (ζ : V 4)
    (h : ‖p⁻¹ • space ζ‖ ∈ Icc L⁻¹ L) :
    Near (5+4*L) (1+‖ζ 0 / p‖) (brk ζ / p) := by
  have : 0 < p := by positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul] at h
  rw [norm_div, Real.norm_of_nonneg this.le, ← div_self this.ne', ← add_div]
  have n := (near_iff hL this).mpr h
  constructor
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right this]
    apply (brk_le _).trans
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith only [space_add ζ, hp, n.2, norm_nonneg (ζ 0),
      mul_nonneg (by positivity : 0 ≤ L) (norm_nonneg (ζ 0))]
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right this]
    have s := n.1.trans (mul_le_mul_of_nonneg_left ((space_norm ζ).trans (norm_le_brk _))
      (by positivity))
    have t := (norm_le_pi_norm ζ 0).trans (norm_le_brk _)
    linarith only [s,t,brk_pos ζ,mul_nonneg (by positivity : 0 ≤ L) (brk_pos ζ).le]

/-- Expand and multiply by a function of temporal frequency. -/
def stretch (p : ℝ) (φ : ℝ → ℂ) (a : SpatialSym I J) : FSym I J :=
  fun q ζ => φ (ζ 0 / p) • a q (p⁻¹ • space ζ)

/-- Tensor with any temporal Schwartz multiplier (in normalized
variables); obtain symbol estimates at any order, with cost scaled
accordingly. The full frequency size divided by p, on support,
is comparable to 1 plus the size of temporal frequency divided by p.
Hence the natural boxes for the symbol can be bigger (in frequency)
than the characteristic size p, but the resulting loss in high
derivatives is more than offset by the Schwartz decay. -/
theorem Packet.stretchSymbol [HPeriod]
    (ha : Packet b B a) (hp : Ev (1 ≤ p)) (φ : 𝓢(ℝ,ℂ)) (m : ℝ) :
    GlobalSymbol b (B * p^(-m)) m (stretch p φ a) where
  per := ha.per.mono fun h _ _ => by simp only [stretch, h _]
  jet s x ζ hx := by
    obtain ⟨L,hL,supp⟩ := ha.supp
    let u : Hy ℝ := ζ 0 / p
    let ξ : Hy (V 3) := p⁻¹ • space ζ
    let t : Hy ℝ := brk ζ / p
    let f : Hy (PS 4 → Matrix J I ℂ) :=
      fun z => φ (u + z.2 0) • a (s.pt (x + z.1)) (ξ + space z.2)
    suffices j : AllJetAt b (t^m * B) (fun z : PS 4 => f (z.1, t • z.2)) 0 by
      unfold SymbolAt
      refine (j.mono (.of_ev_eq ?_)).congr (.of_forall (Eventually.of_forall fun z => ?_))
      · filter_upwards [hp] with i hp
        rw [Real.rpow_neg (by positivity)]
        unfold t
        rw [Real.div_rpow (brk_pos _).le (by positivity)]
        ring
      · simp only [stretch, f, u, t, ξ]
        congr 1
        · congr 1
          rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        · congr 1
          ext
          simp [space]
          ring

    by_cases hξ : Ev (‖ξ‖ ∈ Icc L⁻¹ L)
    · have near : Ev (Near (5+4*L) (1+‖u‖) t) :=
        (hp.and hξ).mono fun h => scaleNear hL h.1 _ h.2
      have hd : 1 ≤ 5 + 4*L := by linarith only [hL]
      have ht : Ev (0 < t) := hp.mono fun h => div_pos (brk_pos _) (by positivity)
      refine jetDil hd t (near.mono fun h => (by simp : 1 ≤ 1 + ‖u‖).trans h.2) ?_ _
      intro r
      have jt : AllJetAt b (t^r) (fun z : PS 4 => φ (u + z.2 0)) 0 := by
        refine ((jetId (PS 4) b).snd.apply 0).comp_left (AllJetAt.comp_add_left u ?_)
        exact ((falling b φ u r).mono (near_power hd near ht r)).congr_point (.of_forall (by simp))
      have jf : AllJetAt b 1 (fun z : PS 4 => (z.1, space z.2)) 0 :=
        .of_near (by unfold space; fun_prop) tendsto_const_nhds
      exact jt.bilinear (ContinuousLinearMap.lsmul ℝ ℂ)
        (jf.comp_left ((ha.jet s x hx ξ).congr_point (.of_forall (by intro; ext <;> rfl))))
    · apply AllJetAt.zero.congr
      filter_upwards [supp, ev_not.mpr hξ] with i h e
      have c : Continuous (fun z : PS 4 => ‖ξ + space (t • z.2)‖) := by unfold space; fun_prop
      filter_upwards [c.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds
        (by simpa [show space (0 : V 4) = 0 from rfl] using e))]
        with z hz
      unfold f
      rw [not_ne_iff.mp (mt (h _ _) hz), smul_zero]

-- Exact tensor formula -> principal estimates whenever
-- the temporal kernel is short. Also account for a change
-- of symbol by a packet error one power smaller.

theorem Packet.tensorPrincipal [HPeriod] [BaseAPI] [TimeAPI] [KernelAPI]
    [LocalGeoAPI] [PaneAPI] [SymbolAPI]
    (ha : Packet b B a) (hp : Ev (1 ≤ p)) (he : Packet b (B * p⁻¹) (a - a'))
    (s : Short) (m : ℝ) :
    Principal b (B * p^(-m)) m
      (fiberQuant (expand p a) ⊚ MatOp.diag (fun q => s.φ (-tau q.1.1 / p)))
      (stretch p s.φ a') := by
  have h := Tensor.principal (ha.stretchSymbol hp s.φ m)
  have e : Ev (Tensor.quant (stretch p s.φ a) =
      fiberQuant (expand p a) ⊚ MatOp.diag (fun q => s.φ (-tau q.1.1 / p))) := by
    filter_upwards [hp, ha.fiber (hp.mono fun h => by positivity)] with i hp ha
    have l : Tensor.lift (s.scale hp) (expand p a) = stretch p s.φ a := by
      funext q ζ
      rw [Tensor.lift, Short.scale_φ]; rfl
    simpa only [l, Short.scale_φ] using (ha.tensor (s.scale hp)).symm
  apply (h.congr e (.of_forall (fun _ _ _ => rfl))).replace
  have := (he.stretchSymbol hp s.φ (m-1)).symbol

  have eq [UIdx] : stretch p s.φ a - stretch p s.φ a' =
      stretch p s.φ (a - a') := by
    funext q ζ; simp only [Pi.sub_apply, stretch, smul_sub]
  simp only [eq]
  refine ⟨this.per, fun s x ζ hx hζ => ?_⟩
  have := this.jet s x ζ hx hζ
  unfold SymbolAt at *
  refine this.mono (.mul (.of_ev_eq ?_) .rfl)
  filter_upwards [hp] with i hp
  rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
  ring_nf

/-! ## The diagonal spectral separator -/

/-- Temporal-covector cutoff. -/
structure TCut (θ : ℝ → ℂ) : Prop where
  cd : ContDiff ℝ ∞ θ
  supp : ∃ K : ℝ, 8 ≤ K ∧ ∀ t, θ t ≠ 0 → |t| < K

def gate (χ : ℝ → ℝ) (θ : ℝ → ℂ) (p t r : ℝ) : ℂ :=
  θ (t/p) * χ (r/p)

/-- Spacetime spectral gate, localizing spatial and temporal frequencies. -/
def gateOp [Period] (χ : ℝ → ℝ) (θ : ℝ → ℂ) (p : ℝ) : COp I I :=
  MatOp.diag fun q => gate χ θ p (-tau q.1.1) (slam q.1.2)

def gateSym (χ : ℝ → ℝ) (θ : ℝ → ℂ) (p : ℝ) (ζ : V 4) : ℂ :=
  gate χ θ p (ζ 0) (rad (space ζ))

variable {θ : ℝ → ℂ}

private def via (χ : ℝ → ℝ) (θ : ℝ → ℂ) (p t z : ℝ) : ℂ :=
  θ (-(t/p)) * χ √(z/p^2)

-- On the only relevant rectangle, the inhomogeneous size is comparable to p.

private theorem lapBound {K L t z p : ℝ} (hK : 8 ≤ K) (hL : 1 ≤ L)
    (hp : 1 ≤ p) (ht : t/p ∈ Icc (-K) K) (hz : z/p^2 ∈ Icc (L⁻¹^2) (L^2)) :
    Near (1+K+L) p (lapSize t z) := by
  have pp : 0 < p := by positivity
  have hm := (le_div_iff₀ (by positivity)).mp hz.1
  have z0 : 0 ≤ z := le_trans (by positivity) hm
  have t2 : t^2 ≤ K^2 * p^2 := by
    rw [← mul_pow, ← sq_abs t]
    have ht' := abs_le.mpr ht
    rw [abs_div, abs_of_pos pp, div_le_iff₀ pp] at ht'
    gcongr
  rw [lapSize, abs_of_nonneg z0]
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (add_le_add
      (add_le_add (one_le_pow₀ hp (n := 2)) t2)
      ((div_le_iff₀ (by positivity)).mp hz.2)).trans ?_⟩
    rw [mul_pow]
    nth_rw 1 [← one_mul (p^2)]
    rw [← add_mul, ← add_mul]
    gcongr
    linarith only [hK,hL,show 0 ≤ K*L by positivity]
  · suffices L⁻¹ * p ≤ √(1+t^2+z) by
      apply ((inv_mul_le_iff₀ (by positivity)).mp this).trans
      gcongr; linarith only [hK]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact hm.trans (le_add_of_nonneg_left (by positivity))

private theorem via_lap (hχ : RingCut χ) (hθ : TCut θ) (hp : Ev (1 ≤ p)) (m : ℝ) :
    LapSymbol b (p^(-m)) m (via χ θ p) := by
  obtain ⟨L,hL,h⟩ := hχ.supp
  obtain ⟨K,hK,g⟩ := hθ.supp
  let S := Icc (-K) K ×ˢ Icc (L⁻¹^2) (L^2)
  have cs : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let f := fun x : ℝ × ℝ => θ (-x.1) * χ √(x.2)
  have supp {x} (hx : f x ≠ 0) : x ∈ S := by
    have hx1 := g _ (left_ne_zero_of_mul hx)
    rw [abs_neg] at hx1
    refine ⟨abs_le.mp hx1.le, ?_⟩
    have hx2 := h _ (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hx))
    have xp : 0 < x.2 := Real.sqrt_pos.mp ((show 0 < L⁻¹ by positivity).trans_le hx2.1)
    rw [← Real.sq_sqrt xp.le]
    exact ⟨pow_le_pow_left₀ (by positivity) hx2.1 _, pow_le_pow_left₀ (by positivity) hx2.2 _⟩
  have cd (x) (hx : x ∈ S) : ContDiffAt ℝ ∞ f x := by
    refine (hθ.cd.contDiffAt.comp x contDiffAt_fst.neg).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hχ.smooth.contDiffAt.comp x
        (contDiffAt_snd.sqrt ?_)))
    have := hx.2.1
    exact ((show 0 < L⁻¹^2 by positivity).trans_le this).ne'
  intro t z
  let x : Hy (ℝ × ℝ) := (t/p,z/p^2)
  let u : Hy ℝ := lapSize t z / p
  let F : Hy (ℝ × ℝ → ℝ × ℝ) := fun y => (u*y.1,u^2*y.2)

  have eq : Ev (x + F 0 = x) := .of_forall (by simp [F])
  suffices j : AllJetAt b (p^(-m) * lapSize t z ^ m) (fun y => f (x + F y)) 0 by
    refine j.congr (.of_forall (Eventually.of_forall fun y => ?_))
    dsimp only [f,x,F,u,via, Prod.fst_add, Prod.snd_add]
    rw [add_div, add_div, div_pow]
    ring_nf
  by_cases hx : Ev (x ∈ S)
  · have n : Ev (Near (1+K+L) p (lapSize t z)) := by
      filter_upwards [hp,hx] with i hp hx
      exact lapBound hK hL hp hx.1 hx.2
    have d : 1 ≤ 1+K+L := by linarith only [hK,hL]
    have bu : u ≲[b] 1 := near_ratio d (n.mono fun h => h.symm) (hp.mono fun h => by positivity)
    have jf : AllJetAt b 1 F 0 := by
      have j := jetId (ℝ × ℝ) b
      apply AllJetAt.prodMk
      · simpa only [one_mul] using! j.fst.const_smul bu
      · simpa only [one_pow, one_mul] using! j.snd.const_smul (bu.pow 2)
    refine (jf.comp_left (AllJetAt.comp_add_left x
      ((AllJetAt.of_compact cs cd hx).congr_point (eq.mono fun e => e.symm)))).mono ?_
    refine Budget.Bound.trans (.of_ev_eq ?_)
      (.mul .rfl (near_power d n (.of_forall (by intro; unfold lapSize; positivity)) m))
    filter_upwards [hp] with i hp
    rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  · refine AllJetAt.zero.congr ((eq.and (ev_not.mpr hx)).mono fun ⟨e,h⟩ => ?_)
    have c : Continuous (fun y => x + F y) := by unfold F; fun_prop
    exact (c.continuousAt.eventually (cs.isClosed.isOpen_compl.mem_nhds (by simpa [e] using h))).mono
      fun y hy => not_ne_iff.mp (mt supp hy)

theorem principal_gate [DecidableEq I] [HPeriod] [SymbolAPI] [SpectralAPI]
    (hχ : RingCut χ) (hθ : TCut θ) (hp : Ev (1 ≤ p)) (m : ℝ) :
    Principal b (p^(-m)) m (gateOp (I := I) χ θ p) (fun _ ζ => gateSym χ θ p ζ • 1) := by
  refine (principal_lapOp (via_lap hχ hθ hp m)).congr ?_ ?_
  · refine hp.mono fun h => congrArg MatOp.diag (funext fun q => ?_)
    rw [via, gate, neg_div, ← div_pow, Real.sqrt_sq]
    exact div_nonneg (slam_pos _).le (by positivity)
  · refine hp.mono fun h q ζ _ => ?_
    rw [via, gateSym, gate, rad, neg_div, neg_neg, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by positivity)]

theorem TCut.factor (hθ : TCut θ) : ∃ (s : Short) (η : ℝ → ℂ),
    TCut η ∧ ∀ t, η t * s.φ t = θ t := by
  obtain ⟨K,hK,h⟩ := hθ.supp
  obtain ⟨s,hs⟩ := exists_short K hK
  have out {t} (ht : K < |t|) : θ t = 0 :=
    not_ne_iff.mp fun e => ht.not_ge (h t e).le
  refine ⟨s, fun t => θ t / s.φ t, ⟨?_,K,hK,fun t e => h t fun z => e (by simp [z])⟩, fun t => ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro t
    rcases le_or_gt |t| K with ht|ht
    · simp only [div_eq_mul_inv]
      exact hθ.cd.contDiffAt.mul ((s.φ.smooth _).contDiffAt.inv (hs t ht))
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with y hy
    rw [out hy, zero_div]
  · rcases le_or_gt |t| K with ht|ht
    · exact div_mul_cancel₀ _ (hs t ht)
    · simp [out ht]

/-- Preceding fiberwise quantization by the spectral gate. Away from zero
spatial frequency and in full spacetime variables, this product is
pseudodifferential with the expected principal. -/
theorem Packet.gate [HPeriod] [SymbolAPI] [SpectralAPI] [BaseAPI] [TimeAPI] [LocalGeoAPI]
    [KernelAPI] [PaneAPI]
    (ha : Packet b B a) (hp : Ev (1 ≤ p)) (he : Packet b (B * p⁻¹) (a - a'))
    (hχ : RingCut χ) (hθ : TCut θ) (m : ℝ) :
    Principal b (B * p^(-m)) m
      (fiberQuant (expand p a) ⊚ gateOp χ θ p)
      (fun q ζ => gateSym χ θ p ζ • expand p a' q (space ζ)) := by
  classical
  obtain ⟨s, η, hη, e⟩ := hθ.factor
  have h := (ha.tensorPrincipal hp he s m).mul (principal_gate hχ hη hp 0)
  simp only [neg_zero, Real.rpow_zero, mul_one, add_zero] at h
  apply h.congr
  · refine .of_forall (MatOp.ext fun j i => ?_)
    simp only [gateOp, MatOp.mul_diag_get, SpatBuild.gate, ← e]
    ring
  · refine .of_forall (fun q ζ _ => ?_)
    rw [Matrix.mul_smul, Matrix.mul_one, stretch, smul_smul]
    simp only [gateSym, SpatBuild.gate, expand, ← e, mul_right_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SpatBuild
