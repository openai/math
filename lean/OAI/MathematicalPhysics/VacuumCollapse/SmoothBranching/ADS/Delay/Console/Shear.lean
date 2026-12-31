module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console.Apex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.API
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Complex.MeanValue

/-! # The shear source on the horizon

Evaluate the source `Chord.Source` explicitly. The Weyl component on the
chord is related by Fourier transform to the oscillator wavefunction
on a complex line, in the horizon representation. We prove this relation
directly on coherent states (a Gaussian integral); extend on Schwartz
space. Then, to integrate squared shear use Plancherel. The result
is `source_eval`: a constant times `mu` cubed times the radial energy in
two complex lines exchanged by mirroring.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console

set_option autoImplicit false

@[expose] public section
noncomputable section

open WGeo Inc Spin Chord
open Matrix MeasureTheory
open scoped ComplexConjugate Real Topology

open Set Filter
open Complex (I)

/-! ## Polar integration -/

section Polar

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrability companion to the complex polar substitution. -/
lemma radial_int {f : ℂ → F} (hf : Integrable f) :
    IntegrableOn (fun p => p.1 • f (Complex.polarCoord.symm p)) polarCoord.target := by
  have hg := Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hf
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn
    _).mp hg.integrableOn
  refine hi.congr_fun ?_ polarCoord.open_target.measurableSet
  intro p hp
  simp only [Function.comp_apply, det_fderivPolarCoordSymm, abs_of_pos (show 0 < p.1 from hp.1)]
  rfl

/-- Value of an integral including integrability. -/
def Takes {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → F) (z : F) :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = z

namespace Takes

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → F} {z : F}

lemma congr (hf : Takes μ f z) (h : f =ᵐ[μ] g) : Takes μ g z :=
  ⟨hf.1.congr h, (integral_congr_ae h.symm).trans hf.2⟩

lemma smul (hf : Takes μ f z) (c : ℝ) : Takes μ (fun x => c • f x) (c • z) :=
  ⟨hf.1.smul c, by rw [integral_smul, hf.2]⟩

end Takes

lemma radial {f : ℂ → F} (hf : Integrable f) :
    Takes (volume.restrict (Ioi 0))
      (fun r : ℝ => r • ∫ θ in Ioo (-π) π, f (r * cis θ)) (∫ z, f z) := by
  have h := radial_int hf
  have e := Complex.integral_comp_polarCoord_symm f
  unfold IntegrableOn at h
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at h e
  rw [integral_prod _ h] at e
  refine Takes.congr ⟨h.integral_prod_left, e⟩ ?_
  refine Eventually.of_forall fun r => ?_
  simp only [integral_smul, Complex.polarCoord_symm_apply, cis_def]

lemma radial_eval {f : ℂ → F} (hf : Integrable f) (g : ℝ → F)
    (hav : ∀ r : ℝ, 0 < r →
      (∫ θ in Ioo (-π) π, f (r * cis θ)) = (2*π) • g (r^2)) :
    (∫ z, f z) = π • ∫ r in Ioi 0, g r := by
  have him : (fun r : ℝ => r^2) '' Ioi 0 = Ioi 0 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩; exact pow_pos (show 0 < r from hr) _
    · intro y hy
      change 0 < y at hy
      exact ⟨√y, Real.sqrt_pos.2 hy, Real.sq_sqrt hy.le⟩
  have h := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := (0 : ℝ)))
    (fun x _ => (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun r hr s hs h => (sq_eq_sq₀ (le_of_lt hr) (le_of_lt hs)).mp h) g
  rw [him] at h
  rw [← (radial hf).2, h, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r (hr : 0 < r) => ?_)
  norm_num
  rw [hav r hr, abs_of_pos (by positivity), smul_smul, smul_smul]
  congr 1
  ring

lemma radial_point [CompleteSpace F] {f : ℂ → F} (hf : Integrable f) (g : ℝ → F)
    (hav : ∀ r : ℝ, 0 < r → ∀ θ, f (r * cis θ) = g (r^2)) :
    (∫ z, f z) = π • ∫ r in Ioi 0, g r := by
  refine radial_eval hf _ (fun r hr => ?_)
  simp_rw [hav r hr]
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_neg_eq_add,
    ← two_mul, ENNReal.toReal_ofReal (by positivity)]

end Polar

/-! ## Gaussian type holomorphic integral -/

lemma disk_mean {g : ℂ → ℂ} (hg : Differentiable ℂ g) (r : ℝ) :
    (∫ θ in Ioo (-π) π, g (r * cis θ)) = (2*π) • g 0 := by
  rw [← hg.diffContOnCl.circleAverage (R := r), Real.circleAverage_eq_integral_add (-π),
    smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
    intervalIntegral.integral_comp_add_right (fun θ => g (circleMap 0 r θ)),
    zero_add, show 2*π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ _ => ?_)
  rw [circleMap, zero_add, cis, mul_comm I]

lemma gaussian_mean {f : ℂ → ℂ} (hf : Integrable f) {α : ℂ} (hα : 0 < α.re)
    (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (h : ∀ z, f z = g z * Complex.exp (-α * ‖z‖^2)) :
    (∫ z, f z) = (π : ℂ) * g 0 / α := by
  rw [radial_eval hf (fun r => g 0 * Complex.exp (-α * r))]
  · rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simpa), Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, neg_div_neg_eq, Complex.real_smul]
    ring
  intro r hr
  simp_rw [h, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [integral_mul_const, disk_mean hg, Complex.ofReal_pow, smul_mul_assoc]

lemma sq_norm_c (z : ℂ) : (‖z‖ : ℂ)^2 = conj z * z := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Complete square by translating to remove the antiholomorphic term.
After translation, use angular mean. -/
lemma gaussian_shift {f : ℂ → ℂ} (hf : Integrable f) {α : ℂ} (hα : 0 < α.re)
    (b : ℂ) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (h : ∀ z, f z = g z * Complex.exp (conj z * b - α * ‖z‖^2)) :
    (∫ z, f z) = (π : ℂ) * g (b/α) / α := by
  have ha : α ≠ 0 := fun e => by rw [e] at hα; exact lt_irrefl _ hα
  let y := b/α
  rw [← integral_add_right_eq_self f y,
    gaussian_mean (hf.comp_add_right y) hα
      (fun z => g (z+y) * Complex.exp (-α * conj y * z)) (by fun_prop),
    zero_add, mul_zero, Complex.exp_zero, mul_one]
  intro z
  have hb : b = y * α := (div_mul_cancel₀ _ ha).symm
  rw [h, mul_assoc, ← Complex.exp_add, sq_norm_c, sq_norm_c, map_add, hb]
  congr 2
  ring

/-! ## Horizon variable -/

section Shift

/-- Chord time in terms of horizon parameter: -cot(s) = 4πτ. -/
def time (τ : ℝ) := Real.arctan (4*π*τ) + π/2

lemma time_mem (τ : ℝ) : time τ ∈ Ioo 0 π := by
  unfold time
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan (4*π*τ)]
  · linarith [Real.arctan_lt_pi_div_two (4*π*τ)]

lemma sin_pos (τ : ℝ) : 0 < Real.sin (time τ) :=
  Real.sin_pos_of_mem_Ioo (time_mem τ)

lemma der_time (τ : ℝ) :
    HasDerivAt time (4*π * Real.sin (time τ)^2) τ := by
  have h := ((Real.hasDerivAt_arctan _).comp τ ((hasDerivAt_id' τ).const_mul (4*π))).add_const
    (π/2)
  convert! h using 1
  rw [time, Real.sin_add_pi_div_two, Real.cos_arctan, div_pow, Real.sq_sqrt (by positivity)]
  ring

lemma cos_time (τ : ℝ) : Real.cos (time τ) = -(4*π*τ) * Real.sin (time τ) := by
  rw [time, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.cos_arctan, Real.sin_arctan]
  ring

lemma time_bot : Tendsto time atBot (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun τ => (time_mem τ).1⟩
  rw [← neg_add_cancel (π/2)]
  exact ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1.comp
    (tendsto_id.const_mul_atBot (by positivity : 0 < 4*π))).add_const _

lemma time_top : Tendsto time atTop (𝓝[<] π) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun τ => (time_mem τ).2⟩
  rw [← add_halves π]
  exact ((tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < 4*π))).add_const _

def freq (τ r : ℝ) := cis (-2*π*τ*r)

def alpha (τ : ℝ) : ℂ := 1/2 + I * (2*π*τ)

lemma alpha_pos (τ : ℝ) : 0 < (alpha τ).re := by
  rw [alpha, Complex.add_re, Complex.mul_re]
  norm_num

lemma inv_alpha (τ : ℝ) :
    (alpha τ)⁻¹ = 2*I * Real.sin (time τ) * cis (-time τ) := by
  have h : (2*I * Real.sin (time τ)) * alpha τ = cis (time τ) := by
    rw [alpha, cis_def, cos_time]
    push_cast
    linear_combination 4 * (π : ℂ) * τ * Complex.sin (time τ) * Complex.I_sq
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_assoc, mul_comm (alpha τ), h, ← cis_add, add_neg_cancel, cis_zero]

end Shift

/-! ## Coherent identity -/

section Coherent

variable (d : CV 2)

def line : ℂ →L[ℝ] V 4 := asSpinCLE.symm.toContinuousLinearMap.comp
  ((ContinuousLinearMap.id ℝ ℂ).smulRight d)

lemma line_spin (z : ℂ) : asSpin (line d z) = z • d := asSpin_asReal _

variable {d} (hd : E d = 1)
include hd

lemma dot_line (z : ℂ) : line d z ⬝ᵥ line d z = ‖z‖^2 := by
  rw [← E_asSpin, line_spin, E_smul, hd, mul_one]

lemma rapOp_line [SchAPI] : RapOp (fun a : GravOsc => fun z => a (line d z)) := by
  refine rapOp_comp (line d).hasTemperateGrowth ⟨1, √4, fun z => ?_⟩
  have h := rad_le (line d z)
  rw [rad, dot_line hd, Real.sqrt_sq (norm_nonneg _)] at h
  norm_num at h
  rw [pow_one, mul_add]
  exact h.trans (le_add_of_nonneg_left (by positivity))

variable (τ : ℝ)

/-- Integrand on a complex line in oscillator coordinates. -/
def pencil (d : CV 2) (τ : ℝ) (a : GravOsc) (z : ℂ) :=
  z^4 * freq τ (‖z‖^2) * a (line d z)

lemma rapOp_pencil [SchAPI] : RapOp (pencil d τ) := by
  have h : Function.HasTemperateGrowth (fun z : ℂ => z^4 * freq τ (‖z‖^2)) :=
    (show Function.HasTemperateGrowth (fun z : ℂ => z^4) by fun_prop).mul
      (temp_exp_i (p := fun z => -2*π*τ * ‖z‖^2) (by fun_prop))
  exact (rapOp_mul_left h).comp (rapOp_line hd)

def pulse (d : CV 2) (τ : ℝ) (a : GravOsc) := ∫ z, pencil d τ a z

lemma obs_pulse [SchAPI] : RapObs (pulse d τ) :=
  rapObs_integral.comp (rapOp_pencil hd τ)

omit hd in
lemma pulse_smul (a : GravOsc) (c : ℂ) : pulse d τ (c • a) = c * pulse d τ a := by
  simp only [pulse, pencil, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

lemma pulse_beam [SchAPI] [OscAPI] (v w : CV 2) :
    pulse d τ (Grav.beam v w) =
      (π : ℂ) * (alpha τ)⁻¹^5 * (star d ⬝ᵥ v)^4 * Complex.exp (X d v w (time τ)) := by
  have hi := ((rapOp_pencil hd τ).rapid (Grav.rapid_beam v w)).integrable (μ := volume)
  let g (z : ℂ) := z^4 * Complex.exp (-(star w ⬝ᵥ v) + (star w ⬝ᵥ d)*z)
  have he (z : ℂ) : pencil d τ (Grav.beam v w) z =
      g z * Complex.exp (conj z * (star d ⬝ᵥ v) - alpha τ * ‖z‖^2) := by
    dsimp only [g]
    rw [pencil, freq, cis, Grav.beam, dot_line hd, line_spin, star_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, mul_assoc (z^4), mul_assoc (z^4),
      ← Complex.exp_add, ← Complex.exp_add, alpha]
    push_cast
    congr 2
    ring
  rw [pulse, gaussian_shift hi (alpha_pos τ) _ g (by unfold g; fun_prop) he]
  dsimp only [g]
  rw [X, ← inv_alpha, div_eq_mul_inv (star d ⬝ᵥ v), mul_comm (star d ⬝ᵥ v)]
  ring

end Coherent

section Identity

variable (H : S3) (t : ℝ)

lemma plus_smul [TT.Theory] {a : GravOsc} (ha : Rapid a) (c : ℂ) (d : CV 2) (s : ℝ) :
    plus H (c • a) t d s = c * plus H a t d s := by
  rw [plus, TT.Theory.graviton_smul c ha, sample, Pi.smul_apply, readAxis,
    smul_mulVec, dotProduct_smul]
  rfl

lemma obs_mul (c : ℂ) {f : GravOsc → ℂ} (hf : RapObs f) :
    RapObs (fun a => c * f a) :=
  hf.post (c • ContinuousLinearMap.id ℝ ℂ)

lemma obs_plus [TT.Theory] (d : CV 2) (s : ℝ) : RapObs (fun a => plus H a t d s) := by
  let v := axis H d s
  let x : ESU := (t+s, loc H d s)
  show RapObs (fun a => ∑ i, v i * ∑ j, graviton a x i j * v j)
  simp_rw [mul_comm _ (v _)]
  refine rapObs_sum fun i _ => obs_mul _ (rapObs_sum fun j _ => obs_mul _ ?_)
  exact TT.Theory.rapObs_graviton x i j

variable [OscAPI] [SchAPI] [TT.Theory] {d : CV 2} (hd : E d = 1) (τ : ℝ)
include hd

/-- Chiral component as a line integral in the apex frame. -/
lemma plus_pulse {a : GravOsc} (ha : Rapid a) :
    (Real.sin (time τ) : ℂ)^5 * plus H a t d (time τ) =
      (-I * π) * pulse d τ (rotate H t a) := by
  refine (obs_mul _ (obs_plus H t d (time τ))).ext_beam
    (obs_mul _ ((obs_pulse hd τ).comp (rapOp_rotate H t))) ?_ ?_ ?_ ha
  · intro c f hf
    rw [plus_smul _ _ hf, mul_left_comm, smul_eq_mul]
  · intro c f _
    rw [rotate_smul, pulse_smul, mul_left_comm, smul_eq_mul]
  intro v w
  rw [plus, TT.Theory.graviton_beam, sample_beam H t v w hd, rotate, pulse_smul,
    Grav.rotate_beam (unitA H t) (unitB H t), pulse_beam hd, inv_alpha]
  have h : I ^ 6 = -1 := by rw [show 6=2*3 from rfl, pow_mul, Complex.I_sq]; norm_num
  ring_nf
  rw [h]
  ring

end Identity

/-! ## Radial Fourier transform -/

open FourierTransform

section Radial
open scoped RealArith

/-- Data on a complex line, radial variable (squared radius). -/
def slice (b : GravOsc) (d : CV 2) (r : ℝ) : ℂ :=
  (max r 0 : ℝ) * b (line d (√r))

lemma slice_neg (b : GravOsc) (d : CV 2) {r : ℝ} (hr : r ≤ 0) : slice b d r = 0 := by
  rw [slice, max_eq_right hr, Complex.ofReal_zero, zero_mul]

lemma decay_integrable {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (h : ∀ r : ℝ, (1 + ‖r‖)^2 * ‖f r‖ ≤ C) : Integrable f := by
  have hb := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  refine (hb.const_mul C).mono' hf.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
    le_div_iff₀' (by positivity)]
  exact h r

lemma slice_cont {b : GravOsc} (hb : Rapid b) (d : CV 2) : Continuous (slice b d) :=
  (Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul
    (hb.continuous.comp ((line d).continuous.comp
      (Complex.continuous_ofReal.comp Real.continuous_sqrt)))

variable [SchAPI] {b : GravOsc} {d : CV 2} (hb : Rapid b) (hd : E d = 1)
include hb hd

lemma slice_bound (k : ℕ) : ∃ C : ℝ, ∀ r : ℝ, (1+‖r‖)^k * ‖slice b d r‖ ≤ C := by
  have h := (rapOp_line hd).rapid hb
  refine ⟨_, fun r => le_trans ?_ (h.norm_bound (2*(k+1)) (√r))⟩
  rcases le_total r 0 with hr|hr
  · rw [slice_neg _ _ hr, norm_zero, mul_zero]
    positivity
  rw [slice, max_eq_left hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    ← mul_assoc, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc (1+r)^k * r
      ≤ (1+r)^(k+1) := by rw [pow_succ]; gcongr; linarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (by rarith [Real.sqrt_nonneg r, Real.sq_sqrt hr]) _

lemma slice_bounded : ∃ C, ∀ r, ‖slice b d r‖ ≤ C := by simpa using slice_bound hb hd 0

lemma slice_int : Integrable (slice b d) :=
  let ⟨_,h⟩ := slice_bound hb hd 2
  decay_integrable (slice_cont hb d) h

lemma slice_moment : Integrable (fun r => r • slice b d r) := by
  obtain ⟨C,h⟩ := slice_bound hb hd 3
  refine decay_integrable (continuous_id.smul (slice_cont hb d)) (C := C) (fun r => ?_)
  rw [norm_smul, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h r)
  rw [pow_succ _ 2]; gcongr; linarith

end Radial

lemma ft (f : ℝ → ℂ) (τ : ℝ) : 𝓕 f τ = ∫ r, freq τ r * f r := by
  rw [Real.fourier_real_eq]
  refine integral_congr_ae (.of_forall fun r => ?_)
  beta_reduce
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, freq, cis]
  congr 2
  push_cast
  ring

lemma chiral_line {b : GravOsc} (hb : Grav.State b) (d : CV 2) (θ : ℝ) (z : ℂ) :
    b (line d (z * cis θ)) = cis (-θ)^4 * b (line d z) := by
  have h : line d (z * cis θ) = Spin.phase θ (line d z) := by
    apply asSpinCLE.injective
    change asSpin _ = asSpin _
    rw [line_spin, asSpin_phase, line_spin, smul_smul, cis, mul_comm z]
  rw [h, hb.chiral, cis, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma pulse_radial [SchAPI] {b : GravOsc} (hb : Grav.State b)
    {d : CV 2} (hd : E d = 1) (τ : ℝ) :
    pulse d τ b = (π : ℂ) * ∫ r, freq τ r * r * slice b d r := by
  have hi := ((rapOp_pencil hd τ).rapid hb.rapid).integrable (μ := volume)
  rw [pulse, radial_point hi (fun r => freq τ r * r * slice b d r), Complex.real_smul,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro x hx
    rw [slice_neg _ _ (not_lt.mp hx), mul_zero]
  intro r hr θ
  rw [pencil, chiral_line hb, norm_mul, norm_cis, mul_one, norm_cast_sq, mul_pow, slice,
    max_eq_left (by positivity), Real.sqrt_sq hr.le, Complex.ofReal_pow,
    mul_right_comm _ (cis θ^4), mul_assoc, ← mul_assoc (cis θ^4),
    ← mul_pow, ← cis_add, add_neg_cancel, cis_zero]
  ring

lemma der_slice [SchAPI] {b : GravOsc} (hb : Grav.State b)
    {d : CV 2} (hd : E d = 1) (τ : ℝ) :
    HasDerivAt (𝓕 (slice b d)) (-2*I * pulse d τ b) τ := by
  convert! Real.hasDerivAt_fourier (slice_int hb.rapid hd) (slice_moment hb.rapid hd) τ using 1
  rw [pulse_radial hb hd, ft, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun r => by dsimp; ring

/-! ## Squared integral of the Fourier transform

Here the squared transform is integrable from the ODE. We prove Parseval
in this situation by inversion on an autocorrelation.
-/

section Parseval

open scoped Convolution

def twin (f : ℝ → ℂ) (r : ℝ) := conj (f (-r))

variable {f : ℝ → ℂ}

lemma twin_int (hf : Integrable f) : Integrable (twin f) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.comp_neg

lemma ft_twin (f : ℝ → ℂ) (τ : ℝ) : 𝓕 (twin f) τ = conj (𝓕 f τ) := by
  rw [ft, ft, ← integral_conj, ← integral_neg_eq_self]
  simp only [twin, freq, mul_neg, neg_neg, map_mul, conj_cis]

lemma parseval (hf : Integrable f) (hc : Continuous f) (hb : BddAbove (range (fun r => ‖f r‖)))
    (hi : Integrable (fun τ => ‖𝓕 f τ‖^2)) :
    (∫ τ, ‖𝓕 f τ‖^2) = ∫ r, ‖f r‖^2 := by
  let g := f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] twin f
  have hg : Integrable g := hf.integrable_convolution _ (twin_int hf)
  have hcg : Continuous g :=
    hb.continuous_convolution_left_of_integrable _ hc (twin_int hf)
  have hF : 𝓕 g = (fun τ => ((‖𝓕 f τ‖^2 : ℝ) : ℂ)) := by
    funext τ
    rw [Real.fourier_mul_convolution_eq hf (twin_int hf), ft_twin, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h0 : g 0 = ∫ r, ((‖f r‖^2 : ℝ) : ℂ) := by
    change (∫ r, f r * conj (f (-(0-r)))) = _
    simp only [zero_sub, neg_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hif : Integrable (𝓕 g) := by rw [hF]; exact hi.ofReal
  have h := hg.fourierInv_fourier_eq hif (v := 0) hcg.continuousAt
  rw [Real.fourierInv_eq, h0, hF] at h
  apply Complex.ofReal_injective
  simpa only [inner_zero_right, AddChar.map_zero_eq_one, one_smul,
    integral_complex_ofReal] using h

lemma ft_add {g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (τ : ℝ) :
    𝓕 (f+g) τ = 𝓕 f τ + 𝓕 g τ := by
  simp only [Real.fourier_eq, Pi.add_apply, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff τ).mpr hf)
    ((Real.fourierIntegral_convergent_iff τ).mpr hg)

end Parseval

/-- Fold the two positive half-axis slices into one whole-axis signal. -/
def signal (b : GravOsc) (d : CV 2) := slice b d + twin (slice b (star d))

section Signal

variable [SchAPI] {b : GravOsc} {d : CV 2} (hb : Rapid b) (hd : E d = 1)
include hb hd

lemma signal_int : Integrable (signal b d) :=
  (slice_int hb hd).add (twin_int (slice_int hb ((E_star _).trans hd)))

omit [SchAPI] hd in
lemma signal_cont : Continuous (signal b d) :=
  (slice_cont hb d).add (Complex.continuous_conj.comp ((slice_cont hb (star d)).comp
    continuous_id.neg))

lemma signal_bounded : BddAbove (range fun r => ‖signal b d r‖) := by
  obtain ⟨C, hC⟩ := slice_bounded hb hd
  obtain ⟨D, hD⟩ := slice_bounded hb ((E_star _).trans hd)
  refine ⟨C+D, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact (norm_add_le ..).trans (add_le_add (hC _) (by rw [twin, Complex.norm_conj]; exact hD _))

lemma signal_square : Integrable (fun r => ‖signal b d r‖^2) := by
  obtain ⟨C, hC⟩ := signal_bounded hb hd
  simp only [sq]
  exact (signal_int hb hd).norm.bdd_mul ((signal_int hb hd).norm.aestronglyMeasurable)
    (.of_forall fun r => by rw [norm_norm]; exact hC ⟨r,rfl⟩)

lemma ft_signal (τ : ℝ) :
    𝓕 (signal b d) τ = 𝓕 (slice b d) τ + conj (𝓕 (slice b (star d)) τ) := by
  rw [signal, ft_add (slice_int hb hd) (twin_int (slice_int hb ((E_star d).trans hd))), ft_twin]

/-- Radial energy on a pair of mirrored complex lines. -/
def fluence (b : GravOsc) (d : CV 2) :=
  ∫ r in Ioi (0 : ℝ), r^2 * (‖b (line d (√r))‖^2 + ‖b (line (star d) (√r))‖^2)

lemma signal_fluence : (∫ r, ‖signal b d r‖^2) = fluence b d := by
  let f (r : ℝ) := ‖signal b d r‖^2
  have hf : Integrable f := signal_square hb hd
  have hn := integral_comp_neg_Ioi 0 f
  rw [neg_zero] at hn
  change (∫ r, f r) = _
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hf, compl_Ioi, ← hn,
    ← integral_add hf.integrableOn hf.comp_neg.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r (hr : 0 < r) => ?_)
  have hnr := neg_nonpos.mpr hr.le
  simp only [f, signal, Pi.add_apply, twin, slice_neg _ _ hnr, map_zero, add_zero,
    neg_neg, zero_add, Complex.norm_conj]
  simp only [slice, max_eq_left hr.le, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_pow, mul_add]

end Signal

/-! ## Integrate the shear -/

lemma same_primitive {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ → F}
    {f g : ℝ → F} (hf : ∀ τ, HasDerivAt f (p τ) τ) (hg : ∀ τ, HasDerivAt g (p τ) τ)
    (hfl : Tendsto f atBot (𝓝 0)) (hgl : Tendsto g atBot (𝓝 0)) :
    f = g := by
  have h (τ : ℝ) : HasDerivAt (f-g) 0 τ := by simpa using (hf τ).sub (hg τ)
  have hl : Tendsto (f-g) atBot (𝓝 0) := by simpa using! hfl.sub hgl
  funext τ
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ?_ hl
  refine tendsto_const_nhds.congr' (.of_forall fun r => ?_)
  exact is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) τ r

lemma takes_der {f g : ℝ → ℝ} (h : ∀ τ, HasDerivAt f (g τ) τ)
    (hc : Continuous g) (hpos : ∀ τ, 0 ≤ g τ) {a b : ℝ}
    (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f atTop (𝓝 b)) :
    Takes volume g (b-a) := by
  have hi : Integrable g := by
    refine integrable_of_intervalIntegral_norm_tendsto (b-a)
      (fun i => (hc.intervalIntegrable _ _).1) tendsto_neg_atTop_atBot tendsto_id ?_
    refine (hb.sub (ha.comp tendsto_neg_atTop_atBot)).congr' (.of_forall fun i => ?_)
    simp_rw [fun x => Real.norm_of_nonneg (hpos x)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => h τ) (hc.intervalIntegrable _ _)).symm
  exact ⟨hi, integral_of_hasDerivAt_of_tendsto h hi ha hb⟩

section Shear

open scoped Matrix.Norms.Elementwise

variable [OscAPI] [SchAPI] [TT.Theory] (H : S3) (t : ℝ)
  {a : GravOsc} (ha : Grav.State a) {d : CV 2} (hd : E d = 1)

include ha hd

lemma der_half (τ : ℝ) :
    HasDerivAt (𝓕 (slice (rotate H t a) d))
      ((2 / π * Real.sin (time τ)^5) • plus H a t d (time τ)) τ := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_pow, mul_assoc, plus_pulse H t hd τ ha.rapid, ← mul_assoc,
    mul_comm (-I) (π : ℂ), ← mul_assoc, div_mul_cancel₀ _ hpi, mul_neg, ← neg_mul]
  exact der_slice (state_rotate H t ha) hd τ

lemma der_signal (τ : ℝ) :
    HasDerivAt (𝓕 (signal (rotate H t a) d))
      ((2 / π * Real.sin (time τ)^5) •
        (plus H a t d (time τ) + conj (plus H a t (star d) (time τ)))) τ := by
  rw [funext (ft_signal (state_rotate H t ha).rapid hd), smul_add]
  let L := Complex.conjCLE.toContinuousLinearMap
  have h := L.hasFDerivAt.comp_hasDerivAt τ (der_half H t ha ((E_star d).trans hd) τ)
  rw [map_smul] at h
  exact (der_half H t ha hd τ).add h

/-- Shear primitive via Fourier transform. -/
lemma der_rows (τ : ℝ) :
    let m := mu (pole H) (k H d)
    let B := rows ∘ 𝓕 (signal (rotate H t a) d)
    let s := time τ
    let T := tidal a t (pole H) (k H d) (frame H d) s
    HasDerivAt ((-2*π^2 * m^2) • B)
      ((4*π * Real.sin s^2) • ((-m * Real.sin s^2) • T)) τ := by
  intro m B s
  dsimp only
  have h := (rows.hasFDerivAt.comp_hasDerivAt τ (der_signal H t ha hd τ)).const_smul
    (-2*π^2 * m^2)
  erw [map_smul, smul_smul] at h
  rw [tide H a t hd, smul_smul, smul_smul]
  have he : -2*π^2 * m^2 * (2 / π * Real.sin (time τ)^5) =
      4*π * Real.sin s^2 * (-m * Real.sin s^2) * (m * Real.sin s) := by
    dsimp only [s]
    field_simp
    ring
  rw [he] at h
  exact h

/-- Integrated shear is radial energy. -/
lemma source_eval {v : ℝ} (hm : 0 < mu (pole H) (k H d))
    (h : Source a t (pole H) (k H d) (frame H d) v) :
    v = 32*π^5 * mu (pole H) (k H d)^3 * fluence (rotate H t a) d := by
  obtain ⟨B,D,hB,hD,hD',hdB,hdD⟩ := h
  let m := mu (pole H) (k H d)
  let f := signal (rotate H t a) d
  have hprim : B ∘ time = (-2*π^2 * m^2) • (rows ∘ 𝓕 f) := by
    refine same_primitive (fun τ => (hdB _ (time_mem τ)).scomp τ (der_time τ))
      (der_rows H t ha hd) (hB.comp time_bot) ?_
    have h0 := (Real.zero_at_infty_fourier f).mono_left atBot_le_cocompact
    have hr := (rows.continuous.tendsto 0).comp h0
    rw [map_zero] at hr
    have hb := hr.const_smul (-2*π^2 * m^2)
    rw [smul_zero] at hb
    exact hb
  let C := 32*π^5 * m^3
  change 0 < m at hm
  have hC : 0 < C := by unfold C; positivity
  have hdF (τ : ℝ) :
      HasDerivAt (fun r => -(D ∘ time) r / C) (‖𝓕 f τ‖^2) τ := by
    have hp : B (time τ) = (-2*π^2 * m^2) • rows (𝓕 f τ) := congrFun hprim τ
    have hτ := sin_pos τ
    convert! ((hdD _ (time_mem τ)).comp τ (der_time τ)).neg.div_const C using 1
    rw [hp, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, trace_rows,
      smul_eq_mul, smul_eq_mul, ← show m = mu (pole H) (k H d) from rfl]
    unfold C
    field_simp
    ring
  have hc : Continuous (𝓕 f) :=
    continuous_iff_continuousAt.mpr fun τ => (der_signal H t ha hd τ).continuousAt
  have hv := takes_der hdF (hc.norm.pow 2) (fun _ => sq_nonneg _)
    ((hD.comp time_bot).neg.div_const C) ((hD'.comp time_top).neg.div_const C)
  have hr := (state_rotate H t ha).rapid
  have hp := parseval (signal_int hr hd) (signal_cont hr) (signal_bounded hr hd) hv.1
  rw [neg_neg, neg_zero, zero_div, sub_zero] at hv
  rw [signal_fluence hr hd] at hp
  change v = C * _
  rw [← hp, hv.2, mul_div_cancel₀ _ hC.ne']

end Shear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.Console
