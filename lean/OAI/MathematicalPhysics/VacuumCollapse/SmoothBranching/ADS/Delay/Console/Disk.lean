module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console.Shear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Green's formula on the spinor disk

The chord calculation involves inverting `traceOp` (encoding an
elliptic operator on hyperbolic space). Here we give a direct elementary
inversion. We use conformal coordinates from the Hopf map, and an
explicit flux (equivalently, hyperbolic Green kernel).

Main formula: `Chart.green`. We start with a chord profile, so have
only its first-order contact and trace equations; we work directly
at this level without writing second-order scalar equations. The
Green identity is `Chart.flux_current`: differentiate `J` (angular
integral of the profile paired with `coeff`) in the radius, and add
the integral of a suitable angular derivative, leaving an expression
(`flux_J`) contracting into the trace equation by conformality.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open WGeo Inc Spin Chord
open Matrix MeasureTheory
open scoped ComplexConjugate Real Topology

open Set Filter
open Complex (I)

/-! ## Hopf preliminaries -/

section Spin

/-- Altitude of a spinor: height of its Hopf vector. -/
def alt (v : CV 2) := e3 ⬝ᵥ N v

lemma N_star (v : CV 2) : N (star v) = N v - (2*alt v) • e3 := by
  apply ext3 <;> simp [alt, e3, N, space, nullVec]
  rarith

/-- Spinor determinant. -/
def br (v w : CV 2) := v ⬝ᵥ eps *ᵥ w

variable (v w : CV 2)

lemma br_eq : br v w = v 0 * w 1 - v 1 * w 0 := by
  rw [br, eps_mulVec]
  simp [dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

lemma br_swap : br v w = -br w v := by rw [br_eq, br_eq]; ring

lemma br_star : br (star v) v = I * alt v := by
  have h : eps = I • psigma e3 := by
    rw [← neg_inj, ← k_mat, ← neg_smul, ← qmat_axis]
    rfl
  rw [br, h, smul_mulVec, dotProduct_smul, dot_sigma]
  rfl

lemma hopf_dist : N v ⬝ᵥ N w = E v * E w - 2 * ‖br v w‖^2 := by
  have h := dot_hopf (sharp v) w
  rw [N_sharp, dotProduct_neg, dotProduct_comm, ← rad_N (sharp v), N_sharp, rad_neg, rad_N,
    ← star_eps, star_star, dotProduct_comm _ w, ← br, br_swap w, norm_neg] at h
  rarith [h]

def crossPart : ℂ →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun ζ i =>
      let M := psigma (Pi.single i 1)
      (ζ * (star v ⬝ᵥ M *ᵥ w) + conj ζ * (star w ⬝ᵥ M *ᵥ v)).re
    map_add' := by
      intro ζ η
      funext i
      dsimp only
      rw [Pi.add_apply, map_add, add_mul, add_mul, add_add_add_comm, Complex.add_re]
    map_smul' := by
      intro r ζ
      funext i
      dsimp only
      rw [Pi.smul_apply, RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
        mul_assoc, mul_assoc (r : ℂ), ← mul_add, Complex.re_ofReal_mul]
      rfl
  }

lemma N_add (ζ : ℂ) : N (v + ζ • w) = N v + crossPart v w ζ + ‖ζ‖^2 • N w := by
  rw [← N_smul]
  funext i
  have h := congrArg Complex.re (dot_sigma (v + ζ • w) (Pi.single i 1)).symm
  rw [mulVec_add, star_add, dotProduct_add, add_dotProduct, add_dotProduct,
    dot_sigma, dot_sigma, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
    Complex.star_def] at h
  simp only [single_dotProduct, one_mul, smul_eq_mul, Complex.ofReal_re, Complex.add_re] at h
  rw [h, Pi.add_apply, Pi.add_apply, add_assoc, ← add_assoc _ _ (N (ζ • w) i),
    add_comm ((conj ζ) * _).re, ← Complex.add_re, ← add_assoc]
  rfl

lemma br_lin (a b c d : ℂ) :
    br (a • v + b • w) (c • v + d • w) = (a*d - b*c) * br v w := by
  simp only [br_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Spin

/-! ## The spinor disk -/

/-- A chart in direction space, from a spinor `v` whose Hopf ray
is interior, normalized by unit altitude. Take combinations of
`v` and `star v`, with disk coordinate `ζ` as ratio. -/
structure Chart (H : S3) where
  v : CV 2
  alt_eq : alt v = 1

namespace Chart
open SmoothBranching.Extensions

variable {H : S3} (g : Chart H)

/-- The affine spinor. -/
def ψ (ζ : ℂ) := g.v + ζ • star g.v

def z (ζ : ℂ) := E (g.ψ ζ)

def vec (ζ : ℂ) := dir H (N (g.ψ ζ))

/-- Unit direction. -/
def w (ζ : ℂ) := (g.z ζ)⁻¹ • g.vec ζ

lemma br_v : br g.v (star g.v) = -I := by
  rw [br_swap, br_star, g.alt_eq, Complex.ofReal_one, mul_one]

lemma ψ_lin (ζ : ℂ) : g.ψ ζ = (1 : ℂ) • g.v + ζ • star g.v := by rw [one_smul]; rfl

lemma alt_ψ (ζ : ℂ) : alt (g.ψ ζ) = 1 - ‖ζ‖^2 := by
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ Complex.I_ne_zero
  have hs : star (g.ψ ζ) = conj ζ • g.v + (1 : ℂ) • star g.v := by
    rw [ψ, star_add, star_smul, star_star, add_comm, one_smul, Complex.star_def]
  rw [← br_star, hs, ψ_lin, br_lin, g.br_v, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, sq_norm_c]
  ring

lemma zpos (ζ : ℂ) : 0 < g.z ζ := by
  apply E_pos
  intro he
  have h : br (g.ψ ζ) ((0 : ℂ) • g.v + (1 : ℂ) • star g.v) = 0 := by
    rw [he, br, zero_dotProduct]
  rw [ψ_lin, br_lin, g.br_v] at h
  simp at h

lemma zw (ζ : ℂ) : g.z ζ • g.w ζ = g.vec ζ :=
  smul_inv_smul₀ (g.zpos ζ).ne' _

lemma vec_sq (ζ : ℂ) : g.vec ζ ⬝ᵥ g.vec ζ = g.z ζ ^ 2 := by
  rw [vec, dir_dot, dot_N]; rfl

lemma unit (ζ : ℂ) : g.w ζ ⬝ᵥ g.w ζ = 1 := by
  rw [w, smul_dotProduct, dotProduct_smul, vec_sq, smul_eq_mul, smul_eq_mul]
  have := g.zpos ζ
  field_simp

lemma mu_w (ζ : ℂ) : mu (pole H) (g.w ζ) = (1 - ‖ζ‖^2) / g.z ζ := by
  rw [w, mu_def, dotProduct_smul, vec, dir_dot, ← alt, alt_ψ, smul_eq_mul, inv_mul_eq_div]

/-- Conformal chordal distance. -/
lemma dist (ζ η : ℂ) :
    (g.w ζ - g.w η) ⬝ᵥ (g.w ζ - g.w η) * g.z ζ * g.z η = 4 * ‖ζ-η‖^2 := by
  have hd : g.vec ζ ⬝ᵥ g.vec η = g.z ζ * g.z η - 2 * ‖ζ-η‖^2 := by
    rw [vec, vec, dir_dot, hopf_dist, z, z, ψ_lin, ψ_lin, br_lin, br_v, one_mul, mul_one,
      norm_mul, norm_neg, Complex.norm_I, mul_one, norm_sub_rev]
  rw [← zw, ← zw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hd
  rw [sub_dotProduct, dotProduct_sub, unit, dotProduct_sub, unit, dotProduct_comm (g.w η)]
  rarith [hd]

lemma ψ_zero : g.ψ 0 = g.v := by rw [ψ, zero_smul, add_zero]

lemma vec_zero : g.vec 0 = dir H (N g.v) := by rw [vec, ψ_zero]

lemma find (H : S3) {x : V 3} (hx : x ⬝ᵥ x = 1) (hm : 0 < mu (pole H) x) :
    ∃ g : Chart H, g.w 0 = x := by
  obtain ⟨n, rfl⟩ := dir_onto H x
  rw [dir_dot] at hx
  rw [mu_dir] at hm
  obtain ⟨v, hv⟩ := onto_N ((e3 ⬝ᵥ n)⁻¹ • n)
  have ha : alt v = 1 := by
    rw [alt, hv, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hm.ne']
  let g : Chart H := ⟨v,ha⟩
  have he : E v = (e3 ⬝ᵥ n)⁻¹ := by
    rw [← rad_N, hv, rad, smul_dotProduct, dotProduct_smul, hx, smul_eq_mul,
      smul_eq_mul, mul_one, ← sq, Real.sqrt_sq (by positivity)]
  refine ⟨g, ?_⟩
  rw [w, vec_zero, z, ψ_zero, show g.v = v from rfl, he, hv, map_smul,
    inv_smul_smul₀ (by positivity)]

/-- The coefficients of the quadratic `vec`. -/
def base := dir H (N (star g.v))
def lin : ℂ →L[ℝ] V 3 := (dir H).comp (crossPart g.v (star g.v))

lemma vec_center : g.vec 0 = g.base + (2 : ℝ) • dir H e3 := by
  rw [vec_zero, base, N_star, g.alt_eq, mul_one, map_sub, map_smul, sub_add_cancel]

lemma poly (ζ : ℂ) : g.vec ζ = g.vec 0 + g.lin ζ + ‖ζ‖^2 • g.base := by
  rw [vec_zero, vec, ψ, N_add, map_add, map_add, map_smul]
  rfl

lemma cd_vec : ContDiff ℝ 1 g.vec := by
  rw [funext g.poly]
  exact (contDiff_const.add g.lin.contDiff).add
    ((contDiff_id.norm_sq ℝ).smul contDiff_const)

lemma cd_z : ContDiff ℝ 1 g.z := by
  have hz : g.z = fun ζ => √(g.vec ζ ⬝ᵥ g.vec ζ) := by
    funext ζ; rw [g.vec_sq, Real.sqrt_sq (g.zpos ζ).le]
  rw [hz]
  exact (g.cd_vec.dotProduct g.cd_vec).sqrt (fun ζ => by
    rw [g.vec_sq]; exact pow_ne_zero _ (g.zpos ζ).ne')

lemma cd : ContDiff ℝ 1 g.w := (g.cd_z.inv (fun ζ => (g.zpos ζ).ne')).smul g.cd_vec

end Chart

/-! ## Conformality -/

lemma der_dot {f g : ℝ → V 3} {x : ℝ} {f' g' : V 3}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (f' ⬝ᵥ g x + f x ⬝ᵥ g') x := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun i _ => (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i))

lemma der_line {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F} {ζ : ℂ}
    (hf : DifferentiableAt ℝ f ζ) (a : ℂ) :
    HasDerivAt (fun t : ℝ => f (ζ + t • a)) (fderiv ℝ f ζ a) 0 := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add ζ
  rw [one_smul] at hd
  exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using hf.hasFDerivAt) hd

namespace Chart

variable {H : S3} (g : Chart H)

lemma perp (ζ a : ℂ) : g.w ζ ⬝ᵥ fderiv ℝ g.w ζ a = 0 := by
  have hd := der_line (g.cd.differentiable one_ne_zero ζ) a
  have h := der_dot hd hd
  simp only [unit, zero_smul, add_zero] at h
  rw [dotProduct_comm] at h
  rarith [h.unique (hasDerivAt_const _ _)]

lemma conforms (ζ a : ℂ) :
    fderiv ℝ g.w ζ a ⬝ᵥ fderiv ℝ g.w ζ a * g.z ζ * g.z ζ = 4 * ‖a‖^2 := by
  have h := (der_line (g.cd.differentiable one_ne_zero ζ) a).tendsto_slope_zero
  simp only [zero_add, zero_smul, add_zero] at h
  have hz := (der_line (g.cd_z.differentiable one_ne_zero ζ) a).continuousAt.tendsto
  rw [zero_smul, add_zero] at hz
  have hc : Continuous (fun x : V 3 => x ⬝ᵥ x) := continuous_id.dotProduct continuous_id
  refine tendsto_nhds_unique ((((hc.tendsto _).comp h).mul
    (hz.mono_left nhdsWithin_le_nhds)).mul_const (g.z ζ)) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [Function.comp_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ _ (g.z ζ),
    dist, add_sub_cancel_left, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  field_simp

/-- The differential, scaled to an isometry. -/
def tan (ζ : ℂ) := (g.z ζ / 2) • fderiv ℝ g.w ζ

lemma sq_tan (ζ a : ℂ) : g.tan ζ a ⬝ᵥ g.tan ζ a = ‖a‖^2 := by
  rw [tan, _root_.smul_apply, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  rarith [g.conforms ζ a]

lemma dot_tan (ζ a b : ℂ) : g.tan ζ a ⬝ᵥ g.tan ζ b = inner ℝ a b := by
  have h := g.sq_tan ζ (a+b)
  rw [map_add, add_dotProduct, dotProduct_add, dotProduct_add, sq_tan, sq_tan,
    norm_add_sq_real, dotProduct_comm (g.tan ζ b)] at h
  rarith [h]

lemma perp_tan (ζ a : ℂ) : g.w ζ ⬝ᵥ g.tan ζ a = 0 := by
  rw [tan, _root_.smul_apply, dotProduct_smul, perp, smul_zero]

/-- Lifted derivative. -/
def jet (ζ a : ℂ) := g.lin a + (2 * inner ℝ ζ a) • g.base

lemma jet_eq (ζ a : ℂ) :
    g.jet ζ a = g.z ζ • fderiv ℝ g.w ζ a + (fderiv ℝ g.z ζ a) • g.w ζ := by
  have h := (der_line (g.cd_z.differentiable one_ne_zero ζ) a).fun_smul
    (der_line (g.cd.differentiable one_ne_zero ζ) a)
  simp only [zw, zero_smul, add_zero] at h
  have he : HasDerivAt (fun t : ℝ => ζ + t • a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add ζ
  apply HasDerivAt.unique _ h
  simp_rw [fun t : ℝ => g.poly (ζ + t • a)]
  have hn := he.norm_sq
  rw [zero_smul, add_zero] at hn
  exact ((g.lin.hasFDerivAt.comp_hasDerivAt _ he).const_add _).add (hn.smul_const _)

def read (u : V 3 → V 3) := u ∘ g.w

lemma cd_read {u} (hu : Profile (pole H) u) : ContDiff ℝ 1 (g.read u) :=
  contDiff_iff_contDiffAt.mpr fun ζ => (hu.cd _ (g.unit ζ)).comp ζ g.cd.contDiffAt

lemma contracts {u} (hu : Profile (pole H) u) {ζ}
    (hm : 0 < mu (pole H) (g.w ζ)) (a : ℂ) :
    g.vec ζ ⬝ᵥ fderiv ℝ (g.read u) ζ a = 0 ∧
    g.jet ζ a ⬝ᵥ fderiv ℝ (g.read u) ζ a =
      4 / g.z ζ * (g.tan ζ a ⬝ᵥ fderiv ℝ u (g.w ζ) (g.tan ζ a)) := by
  have h := hu.contact _ (g.unit ζ) hm _ (g.perp ζ a)
  rw [read, fderiv_comp _ ((hu.cd _ (g.unit ζ)).differentiableAt one_ne_zero)
    (g.cd.differentiable one_ne_zero ζ), ContinuousLinearMap.comp_apply]
  refine ⟨by rw [← zw, smul_dotProduct, h, smul_zero], ?_⟩
  rw [jet_eq, tan, add_dotProduct, smul_dotProduct, smul_dotProduct, h, smul_zero, add_zero,
    _root_.smul_apply, map_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  have := g.zpos ζ
  field_simp
  ring

end Chart

/-! ## Green kernel coefficients -/

section Kernel

def height (r : ℝ) := 1 - r^2

/-- Disk kernel numerator. -/
def kernel (r : ℝ) := -(1+r^2) * Real.log r - height r

def K (r : ℝ) := kernel r / height r ^ 2

/-- Coefficient in the radial integral. -/
def density (r : ℝ) := 4*r * K r / height r

/-- Two flux coefficients; bounded up to the endpoints. -/
def T (r : ℝ) := -(r * Real.log r) / height r

def S (r : ℝ) := (1 - 2*r * T r) / height r

variable {r : ℝ} (hr : r ∈ Ioo 0 1)

lemma der_height (x : ℝ) : HasDerivAt height (-(2*x)) x := by
  simpa using! (hasDerivAt_pow 2 x).const_sub 1

lemma T_zero : T 0 = 0 := by simp [T]

lemma S_zero : S 0 = 1 := by simp [S, height]

lemma T_here : ContinuousAt T 0 :=
  Real.continuous_mul_log.continuousAt.neg.div (der_height _).continuousAt (by simp [height])

lemma S_here : ContinuousAt S 0 :=
  (continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul T_here)).div
    (der_height _).continuousAt (by simp [height])

include hr

lemma high : 0 < height r := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by decide))

lemma relation : S r * height r = 1 - 2*r * T r := div_mul_cancel₀ _ (high hr).ne'

lemma T_eq : T r = r * (K r + S r) := by
  have := high hr
  unfold K kernel S T
  field_simp
  unfold height
  ring

lemma der_T : HasDerivAt T (K r) r := by
  convert! (Real.hasDerivAt_mul_log hr.1.ne').fun_neg.div (der_height r) (high hr).ne' using 1
  unfold K kernel height
  ring

lemma der_S : HasDerivAt S (-density r) r := by
  have h := (((hasDerivAt_id' r).const_mul 2).fun_mul (der_T hr)).const_sub 1
  convert! h.div (der_height r) (high hr).ne' using 1
  rw [← relation hr, T_eq hr, density]
  have := high hr
  field_simp
  ring

lemma flux_bounds : ‖T r‖ ≤ 1 ∧ ‖S r‖ ≤ 1 := by
  have h₀ := hr.1
  have h₁ := hr.2
  have h : r ≤ T r * (1+r) ∧ T r * (1+r) ≤ 1 := by
    rw [T, show height r = (1-r)*(1+r) by unfold height; ring, ← div_div,
      div_mul_cancel₀ _ (by positivity), le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor
    · linear_combination r * Real.log_le_sub_one_of_pos h₀
    · linear_combination r * Real.one_sub_inv_le_log_of_pos h₀ + mul_inv_cancel₀ h₀.ne'
  have hp : 0 ≤ T r := nonneg_of_mul_nonneg_left (h₀.le.trans h.1) (by positivity)
  have hlo : 0 ≤ S r := div_nonneg
    (sub_nonneg.mpr (by linear_combination h.2 + T r * h₁.le)) (high hr).le
  rw [Real.norm_of_nonneg hp, Real.norm_of_nonneg hlo]
  constructor
  · rarith [h.2, mul_nonneg hp h₀.le]
  rw [S, div_le_iff₀ (high hr), height]
  linear_combination r * h.1 + r * T r * h₁.le

end Kernel

/-! ## Angular integration -/

section Circle

def cis' (θ : ℝ) := I * cis θ

lemma der_cis (θ : ℝ) : HasDerivAt cis (cis' θ) θ := by
  have h := ((hasDerivAt_id' θ).ofReal_comp.const_mul I).cexp
  rw [Complex.ofReal_one, mul_one, mul_comm] at h
  exact h

lemma der_cis' (θ : ℝ) : HasDerivAt cis' (-cis θ) θ := by
  have h := (der_cis θ).const_mul I
  rw [cis', ← mul_assoc, Complex.I_mul_I, neg_one_mul] at h
  exact h

lemma cont_cis : Continuous cis :=
  continuous_iff_continuousAt.mpr fun θ => (der_cis θ).continuousAt

lemma cont_cis' : Continuous cis' := continuous_const.mul cont_cis

lemma norm_cis' (θ : ℝ) : ‖cis' θ‖ = 1 := by
  rw [cis', norm_mul, Complex.norm_I, norm_cis, one_mul]

lemma inner_cis (θ : ℝ) : inner ℝ (cis θ) (cis θ) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_cis, one_pow]

lemma ortho (θ : ℝ) : inner ℝ (cis θ) (cis' θ) = 0 := by
  change (cis' θ * conj (cis θ)).re = 0
  rw [cis', mul_assoc, Complex.mul_conj]
  simp

lemma cis_period : cis (-π) = cis π := by
  rw [cis_neg_def, cis_def, Real.sin_pi]
  simp

def polar (r θ : ℝ) := r • cis θ

lemma norm_polar (r θ : ℝ) : ‖polar r θ‖^2 = r^2 := by
  rw [polar, norm_smul, norm_cis, mul_one, Real.norm_eq_abs, sq_abs]

lemma cont_polar (r : ℝ) : Continuous (polar r) := cont_cis.const_smul r

def av (f : ℝ → ℝ) := ∫ θ in Ioo (-π) π, f θ

lemma av_int {f : ℝ → ℝ} (hf : Continuous f) : IntegrableOn f (Ioo (-π) π) :=
  hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma av_const (c : ℝ) : av (fun _ => c) = 2 * π * c := by
  rw [av, setIntegral_const, measureReal_def, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- A function `F` has radial derivative obtained by integrating `f` in angle. -/
def Flux (r : ℝ) (F : ℝ → ℝ) (f : ℝ → ℝ) :=
  IntegrableOn f (Ioo (-π) π) ∧ HasDerivAt F (av f) r

namespace Flux

variable {r : ℝ} {F G f g : ℝ → ℝ}

lemma add (h : Flux r F f) (h' : Flux r G g) :
    Flux r (fun t => F t + G t) (fun θ => f θ + g θ) := by
  refine ⟨h.1.add h'.1, ?_⟩
  rw [av, integral_add h.1 h'.1]
  exact h.2.add h'.2

lemma scale (h : Flux r F f) (he : F r = av g) (hg : Continuous g)
    {c : ℝ → ℝ} {d : ℝ} (hc : HasDerivAt c d r) :
    Flux r (fun t => c t * F t) (fun θ => d * g θ + c r * f θ) := by
  have h₁ := (av_int hg).const_mul d
  have h₂ := h.1.const_mul (c r)
  refine ⟨h₁.add h₂, ?_⟩
  rw [av, integral_add h₁ h₂, integral_const_mul, integral_const_mul, ← av, ← he]
  exact hc.mul h.2

/-- Add an angular derivative to a flux density. -/
lemma add_angle (h : Flux r F f) {p : ℝ → ℝ}
    (hder : ∀ θ, HasDerivAt p (g θ) θ) (hp : p (-π) = p π) (hg : Continuous g) (c : ℝ) :
    Flux r F (fun θ => f θ + c * g θ) := by
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ)
    (hg.intervalIntegrable (-π) π)
  rw [hp, sub_self, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo] at hz
  have hi := (av_int hg).const_mul c
  refine ⟨h.1.add hi, ?_⟩
  rw [av, integral_add h.1 hi, integral_const_mul, hz, mul_zero, add_zero]
  exact h.2

lemma of_der {x y : ℝ → ℝ → ℝ} (hx : ∀ t, Continuous (x t))
    (hy : Continuous (Function.uncurry y))
    (hd : ∀ t θ, HasDerivAt (fun s => x s θ) (y t θ) t) :
    Flux r (fun t => av (x t)) (y r) := by
  obtain ⟨s, hs, hc⟩ := exists_compact_mem_nhds r
  obtain ⟨C,hC⟩ := (hs.prod (isCompact_Icc (a := -π) (b := π))).exists_bound_of_continuousOn
    hy.continuousOn
  have h : Continuous (y r) := hy.comp (continuous_const.prodMk continuous_id)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le hc
    (.of_forall fun t => (hx t).aestronglyMeasurable) (av_int (hx r))
    h.aestronglyMeasurable ?_ (integrable_const C)
    (.of_forall fun θ t _ => hd t θ)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ t ht
  exact hC (t,θ) ⟨ht, Ioo_subset_Icc_self hθ⟩

end Flux

section Moment

variable (f : ℂ → V 3) (v : ℝ → V 3)

def moment (r : ℝ) := av fun θ => v θ ⬝ᵥ f (polar r θ)

variable {f v} (hf : ContDiff ℝ 1 f) (hv : Continuous v)
include hf hv

lemma cont_input (r : ℝ) : Continuous fun θ => v θ ⬝ᵥ f (polar r θ) :=
  hv.dotProduct (hf.continuous.comp (cont_polar r))

lemma flux_moment (r : ℝ) :
    Flux r (moment f v) (fun θ => v θ ⬝ᵥ fderiv ℝ f (polar r θ) (cis θ)) := by
  refine Flux.of_der (cont_input hf hv) (y := fun t θ => v θ ⬝ᵥ fderiv ℝ f (polar t θ) (cis θ))
    ?_ ?_
  · exact (hv.comp continuous_snd).dotProduct
      (((hf.continuous_fderiv one_ne_zero).comp
        (continuous_fst.smul (cont_cis.comp continuous_snd))).clm_apply
        (cont_cis.comp continuous_snd))
  intro t θ
  have hp : HasDerivAt (fun s => polar s θ) (cis θ) t := by
    simpa using! (hasDerivAt_id' t).smul_const (cis θ)
  have h := der_dot (hasDerivAt_const t (v θ))
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp)
  rw [zero_dotProduct, zero_add] at h
  exact h

lemma cont_moment (r : ℝ) : ContinuousAt (moment f v) r :=
  (flux_moment hf hv r).2.continuousAt

end Moment

end Circle

/-! ## Green flux -/

section Wronskian

variable (a b : V 3) (L : ℂ →L[ℝ] V 3) (f : ℂ → V 3)

/-- Multiplier. -/
def coeff (r θ : ℝ) := b + S r • a + T r • L (cis θ)

/-- Wronskian: integrate multiplier paired with profile. -/
def J (r : ℝ) :=
  moment f (fun _ => b) r + S r * moment f (fun _ => a) r +
    T r * moment f (L ∘ cis) r

variable {f} (hf : ContDiff ℝ 1 f)

def angular (f : ℂ → V 3) (r θ : ℝ) :=
  -(L (cis θ) ⬝ᵥ f (polar r θ)) + r * (L (cis' θ) ⬝ᵥ fderiv ℝ f (polar r θ) (cis' θ))

include hf

lemma cont_angular (r : ℝ) : Continuous (angular L f r) :=
  ((L.continuous.comp cont_cis).dotProduct (hf.continuous.comp (cont_polar r))).neg.add
    (continuous_const.mul ((L.continuous.comp cont_cis').dotProduct
      (((hf.continuous_fderiv one_ne_zero).comp (cont_polar r)).clm_apply cont_cis')))

lemma der_angular (r θ : ℝ) :
    HasDerivAt (fun s => L (cis' s) ⬝ᵥ f (polar r s)) (angular L f r θ) θ := by
  have hp : HasDerivAt (polar r) (r • cis' θ) θ := (der_cis θ).const_smul r
  have h := der_dot (L.hasFDerivAt.comp_hasDerivAt _ (der_cis' θ))
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ hp)
  rw [map_neg, neg_dotProduct, map_smul, dotProduct_smul] at h
  exact h

lemma flux_J {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Flux r (J a b L f) (fun θ =>
      -density r * (a ⬝ᵥ f (polar r θ)) +
      coeff a b L r θ ⬝ᵥ fderiv ℝ f (polar r θ) (cis θ) +
      r * K r * (L (cis' θ) ⬝ᵥ fderiv ℝ f (polar r θ) (cis' θ))) := by
  have hb : Continuous (fun _ : ℝ => b) := continuous_const
  have ha : Continuous (fun _ : ℝ => a) := continuous_const
  have hx := L.continuous.comp cont_cis
  have hr := ((flux_moment hf hb r).add
    ((flux_moment hf ha r).scale rfl (cont_input hf ha r) (der_S hr))).add
    ((flux_moment hf hx r).scale rfl (cont_input hf hx r) (der_T hr))
  have h := hr.add_angle (der_angular L hf r)
    (by simp only [cis', polar, cis_period]) (cont_angular L hf r) (K r)
  convert! h using 1
  funext θ
  simp only [coeff, add_dotProduct, smul_dotProduct, angular, smul_eq_mul, Function.comp_apply]
  ring

lemma J_here :
    Tendsto (J a b L f) (𝓝[>] 0) (𝓝 (2*π * ((b+a) ⬝ᵥ f 0))) := by
  have hz (x : V 3) : moment f (fun _ => x) 0 = 2*π * (x ⬝ᵥ f 0) := by
    simp only [moment, polar, zero_smul, av_const]
  have he : 2*π * ((b+a) ⬝ᵥ f 0) = J a b L f 0 := by
    rw [J, S_zero, T_zero, one_mul, zero_mul, add_zero, hz, hz, add_dotProduct, mul_add]
  rw [he]
  have hc : ContinuousAt (J a b L f) 0 :=
    ((cont_moment hf continuous_const _).add (S_here.mul (cont_moment hf continuous_const _))).add
      (T_here.mul (cont_moment hf (L.continuous.comp cont_cis) _))
  exact hc.continuousWithinAt

lemma J_there (hz : ∀ θ, f (polar 1 θ) = 0) :
    Tendsto (J a b L f) (𝓝[<] 1) (𝓝 0) := by
  have h (v) (hv : Continuous v) : Tendsto (moment f v) (𝓝[<] 1) (𝓝 0) := by
    have he : moment f v 1 = 0 := by simp [moment, hz, av_const]
    rw [← he]
    exact (cont_moment hf hv _).continuousWithinAt
  have hm {v} (hv : Continuous v) (c : ℝ → ℝ) (hc : ∀ r ∈ Ioo 0 1, ‖c r‖ ≤ 1) :
      Tendsto (fun r => c r * moment f v r) (𝓝[<] 1) (𝓝 0) :=
    isBoundedUnder_le_mul_tendsto_zero
      ⟨1, eventually_map.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
        (fun _ hr => hc _ hr))⟩ (h v hv)
  rw [show (0 : ℝ) = 0+0+0 by simp]
  exact ((h (fun _ => b) continuous_const).add
    (hm continuous_const S fun _ hr => (flux_bounds hr).2)).add
    (hm (L.continuous.comp cont_cis) T fun _ hr => (flux_bounds hr).1)

end Wronskian

/-! ## The trace operator -/

namespace Chart

variable {H : S3} (g : Chart H) (r θ : ℝ)

/-- Conformal screen pair. -/
def basis := arr2 (g.tan (polar r θ) (cis θ)) (g.tan (polar r θ) (cis' θ))

lemma basis_pair : Pair (g.w (polar r θ)) (g.basis r θ) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i <;> exact g.perp_tan _ _
  · fin_cases i <;> fin_cases j
    · exact (g.dot_tan ..).trans (inner_cis θ)
    · exact (g.dot_tan ..).trans (ortho θ)
    · rw [dotProduct_comm]
      exact (g.dot_tan ..).trans (ortho θ)
    · simpa only [norm_cis', one_pow] using! g.sq_tan (polar r θ) (cis' θ)

/-- Trace at the polar point. -/
def lob (u : V 3 → V 3) (s t : ℝ) :=
  traceOp (pole H) u (g.w (polar s t)) (g.basis s t)

lemma mu_polar : mu (pole H) (g.w (polar r θ)) = height r / g.z (polar r θ) := by
  rw [mu_w, norm_polar, height]

lemma angular_jet : g.jet (polar r θ) (cis' θ) = g.lin (cis' θ) := by
  rw [jet, polar, real_inner_smul_left, ortho, mul_zero, mul_zero, zero_smul, add_zero]

def rise (G : S3) := (2 : ℝ) • dir G e3

def current (u : V 3 → V 3) := J (rise H) g.base g.lin (g.read u)

variable {r} (hr : r ∈ Ioo 0 1)
include hr

lemma inside : 0 < mu (pole H) (g.w (polar r θ)) := by
  rw [mu_polar]
  exact div_pos (high hr) (g.zpos _)

lemma multiplier :
    coeff (rise H) g.base g.lin r θ =
      (r * K r) • g.jet (polar r θ) (cis θ) + S r • g.vec (polar r θ) := by
  have h : g.base = (S r * (1-r^2) + 2*r * T r) • g.base := by
    rw [← height, relation hr, sub_add_cancel, one_smul]
  rw [coeff, poly, norm_polar, jet, polar, map_smul, real_inner_smul_left, inner_cis,
    rise, vec_center]
  nth_rw 1 [h]
  rw [T_eq hr]
  module

lemma flux_current {u} (hu : Profile (pole H) u) :
    Flux r (g.current u) (fun θ => -(density r * g.lob u r θ)) := by
  convert! flux_J (rise H) g.base g.lin (g.cd_read hu) hr using 1
  funext t
  have hm := g.inside t hr
  rw [g.multiplier t hr, ← g.angular_jet r t, add_dotProduct, smul_dotProduct, smul_dotProduct,
    (g.contracts hu hm _).1, smul_zero, add_zero, (g.contracts hu hm _).2, (g.contracts hu hm _).2]
  rw [lob, traceOp, basis, Fin.sum_univ_two, arr2_0, arr2_1, mu_polar,
    mu_def, rise, smul_dotProduct, smul_eq_mul, smul_eq_mul, read, Function.comp_apply, density]
  have := high hr
  have := g.zpos (polar r t)
  field_simp
  ring

omit hr

def sourceAvg (u : V 3 → V 3) (s : ℝ) := av fun t => density s * g.lob u s t

/-- Disk Green formula. The hypothesis bundles radial integrability. -/
lemma green {u} (hu : Profile (pole H) u) {m : ℝ}
    (h : Takes (volume.restrict (Ioo 0 1)) (g.sourceAvg u) m) :
    2*π * (g.z 0 * (g.w 0 ⬝ᵥ u (g.w 0))) = m := by
  have hd (s) (hs : s ∈ Ioo 0 1) : HasDerivAt (g.current u) (-(g.sourceAvg u s)) s := by
    rw [sourceAvg, av, ← integral_neg]
    exact (g.flux_current hs hu).2
  have hz (t) : g.read u (polar 1 t) = 0 :=
    hu.boundary _ (g.unit _) (by rw [mu_polar]; simp [height])
  have hJ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h.1.neg)
    (J_here (rise H) g.base g.lin (g.cd_read hu))
    (J_there _ _ _ (g.cd_read hu) hz)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, integral_neg,
    h.2, zero_sub, neg_inj, rise, ← vec_center, ← zw, smul_dotProduct] at hJ
  exact hJ.symm

end Chart

/-! ## Homogeneous uniqueness -/

section First

lemma sphere_curve {w v : V 3} (hw : w ⬝ᵥ w = 1) (hv : w ⬝ᵥ v = 0) :
    ∃ p : ℝ → V 3, p 0 = w ∧ HasDerivAt p v 0 ∧ ∀ᶠ t in 𝓝 0, p t ⬝ᵥ p t = 1 := by
  let f (t : ℝ) := w + t • v
  have hz : f 0 = w := by simp [f]
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w
  have h := der_dot hf hf
  rw [hz, dotProduct_comm, hv, zero_add] at h
  have hs := h.sqrt (by rw [hz, hw]; simp)
  have hi := hs.fun_inv (by simp [hz, hw])
  refine ⟨fun t => (√(f t ⬝ᵥ f t))⁻¹ • f t, by simp [hz, hw], ?_, ?_⟩
  · simpa [hz, hw] using! hi.fun_smul hf
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds (show 0 < f 0 ⬝ᵥ f 0 by rw [hz, hw]; simp))]
    with t (ht : 0 < f t ⬝ᵥ f t)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']

variable {H : S3} {u : V 3 → V 3} (hu : First (pole H) u)
include hu

lemma first_proj {w : V 3} (hw : w ⬝ᵥ w = 1) (hm : 0 < mu (pole H) w) :
    w ⬝ᵥ u w = 0 := by
  obtain ⟨g,rfl⟩ := Chart.find H hw hm
  have h : Takes (volume.restrict (Ioo 0 1)) (g.sourceAvg u) 0 := by
    have hz : Takes (volume.restrict (Ioo (0 : ℝ) 1)) (fun _ => (0 : ℝ)) 0 :=
      ⟨integrable_zero .., integral_zero ..⟩
    apply hz.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have he (θ) : g.lob u r θ = 0 :=
      hu.homogeneous _ (g.unit _) (g.inside θ hr) _ (g.basis_pair r θ)
    simp [Chart.sourceAvg, he, av_const]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (g.green hu.toProfile h)).resolve_left
    (by positivity))).resolve_left (g.zpos 0).ne'

lemma first_zero (w : V 3) (hw : w ⬝ᵥ w = 1) (hm : 0 ≤ mu (pole H) w) : u w = 0 := by
  rcases hm.eq_or_lt with he|hpos
  · exact hu.boundary _ hw he.symm
  have h := first_proj hu hw hpos
  obtain ⟨p,hz,hd,hp⟩ := sphere_curve hw h
  have hc : Continuous (mu (pole H)) := by
    rw [funext (mu_def H)]
    exact continuous_const.dotProduct continuous_id
  have hi : ∀ᶠ t in 𝓝 0, 0 < mu (pole H) (p t) := by
    replace hpos : 0 < mu (pole H) (p 0) := hz.symm ▸ hpos
    exact ((hc.tendsto _).comp hd.continuousAt.tendsto).eventually (lt_mem_nhds hpos)
  have hzero : HasDerivAt (fun t => p t ⬝ᵥ (u ∘ p) t) 0 0 := by
    apply (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hi, hp] with t ht ht'
    exact first_proj hu ht' ht
  have hf := hu.cd (p 0) (by rwa [hz])
  have he := (der_dot hd ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ hd)).unique
    hzero
  rw [Function.comp_apply, hz, hu.contact _ hw hpos _ h, add_zero] at he
  exact dotProduct_self_eq_zero.mp he

end First

/-! ## The sourced profile in disk coordinates -/

lemma trace_pair {w : V 3} {e} (hw : w ⬝ᵥ w = 1) (he : Pair w e)
    (f : V 3 →L[ℝ] V 3) :
    ∑ i, e i ⬝ᵥ f (e i) = (LinearMap.toMatrix' f.toLinearMap).trace - w ⬝ᵥ f w := by
  let p : Fin 3 → V 3 := Fin.cons w e
  let P := Matrix.of p
  have hu : P * Pᵀ = 1 := by
    apply Matrix.ext
    intro i j
    rw [one_apply]
    change p i ⬝ᵥ p j = _
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [p, hw, he.perp, he.dot]
    · exact (Fin.succ_ne_zero _).symm
    · rw [dotProduct_comm, he.perp]
  let M := LinearMap.toMatrix' f.toLinearMap
  have h : (P * (M * Pᵀ)).trace = M.trace := by
    rw [trace_mul_comm, mul_assoc, mul_eq_one_comm.mp hu, mul_one]
  change ∑ i, p i ⬝ᵥ M *ᵥ p i = _ at h
  simp only [M, LinearMap.toMatrix'_mulVec, Fin.sum_univ_succ (n := 2), p,
    Fin.cons_zero, Fin.cons_succ] at h
  rw [← h]
  exact (add_sub_cancel_left ..).symm

lemma trace_same (q : S3) (u : V 3 → V 3) {w : V 3} {e e'} (hw : w ⬝ᵥ w = 1)
    (he : Pair w e) (he' : Pair w e') :
    traceOp q u w e = traceOp q u w e' := by
  rw [traceOp, traceOp, trace_pair hw he, trace_pair hw he']

lemma line_mul (d : CV 2) (c z : ℂ) : line d (c*z) = line (c • d) z := by
  apply asSpinCLE.injective
  change asSpin _ = asSpin _
  rw [line_spin, line_spin, smul_smul, mul_comm]

lemma fluence_scale (b : GravOsc) (d : CV 2) {z : ℝ} (hz : 0 < z) :
    fluence b d = z^3 * fluence b ((√z : ℂ) • d) := by
  let f (r : ℝ) := r^2 * (‖b (line d (√r))‖^2 + ‖b (line (star d) (√r))‖^2)
  have h := congrArg (z * ·) (integral_comp_mul_left_Ioi f 0 hz)
  beta_reduce at h
  rw [mul_zero, smul_eq_mul, mul_inv_cancel_left₀ hz.ne'] at h
  rw [show fluence b d = ∫ r in Ioi 0, f r from rfl, ← h, ← integral_const_mul, fluence,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  unfold f
  rw [Real.sqrt_mul hz.le, Complex.ofReal_mul, line_mul, line_mul, star_smul, Complex.star_def,
    Complex.conj_ofReal]
  ring

namespace Chart

variable {H : S3} (g : Chart H)

lemma spin_point (ζ : ℂ) :
    ∃ d : CV 2, E d = 1 ∧ k H d = g.w ζ ∧ (√(g.z ζ) : ℂ) • d = g.ψ ζ := by
  have hz := g.zpos ζ
  refine ⟨(√(g.z ζ) : ℂ)⁻¹ • g.ψ ζ, ?_, ?_,
    smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (by positivity)) _⟩
  · rw [E_smul, norm_inv, inv_pow, norm_cast_sq, Real.sq_sqrt hz.le]
    exact inv_mul_cancel₀ hz.ne'
  · rw [k, N_smul, norm_inv, inv_pow, norm_cast_sq, Real.sq_sqrt hz.le, map_smul]
    rfl

variable [OscAPI] [SchAPI] [TT.Theory] {a : GravOsc} (ha : Grav.State a)
  {t : ℝ} {G G' : Rep} {u} (hu : Second a G G' t (pole H) u)
include ha hu

lemma lob_eq {r} (hr : r ∈ Ioo 0 1) (θ : ℝ) :
    g.lob u r θ =
      32*π^5 * height r ^ 3 * fluence (rotate H t a) (g.ψ (polar r θ)) := by
  obtain ⟨d,hd,hk,hψ⟩ := g.spin_point (polar r θ)
  have hp := frame_pair H hd
  have hw := k_unit H hd
  have hm : 0 < mu (pole H) (k H d) := by rw [hk]; exact g.inside θ hr
  have h := source_eval H t ha hd hm (hu.source _ hw hm _ hp)
  rw [hk] at hp hw h
  rw [lob, trace_same _ _ hw (g.basis_pair r θ) hp, h, mu_polar]
  have hz := g.zpos (polar r θ)
  rw [fluence_scale _ d hz, hψ]
  field_simp

/-- Our final radial density, before angular averaging. -/
lemma density_lob {r} (hr : r ∈ Ioo 0 1) (θ : ℝ) :
    density r * g.lob u r θ =
      128*π^5 * r * kernel r * fluence (rotate H t a) (g.ψ (polar r θ)) := by
  rw [g.lob_eq ha hu hr θ, density, K]
  have := high hr
  field_simp
  ring

end Chart

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console
