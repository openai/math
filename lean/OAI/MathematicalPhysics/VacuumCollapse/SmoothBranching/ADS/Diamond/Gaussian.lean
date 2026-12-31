module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond.API
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian theorem and spin compactification

Proofs for `Diamond.API`. We complete the square and apply the holomorphic
mean-value property to the common complex phase. The remaining scalar Gaussian
is evaluated by diagonalizing a Hermitian matrix.

This gives our plane formula, via extension of continuous linear observables
from Gaussians. For its corner trace we first identify the Cayley transform
in the diamond and, by differentiating, a spinor factor taking bivectors
between the flat and compact frames. Applied with one index wall-normal,
one tangent this rewrites the integral as the flat wall Fourier transform.

We also construct two smooth extensions: scalar plane integrals divided by the
conformal factor through the diamond horizon (via unitary phase-space
rotations), and the tangential wall field into a neighborhood off the wall
(within the diamond, via pullback).

See `Diamond.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Proof
open SmoothBranching.Extensions
open scoped Extensions.Matrix RealArith

open MeasureTheory Matrix
open Spin ADS.Tree
open Complex (I)
open scoped Real ComplexConjugate Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Gaussian integration -/

theorem arg_spin (X z : V 4) :
    star (asSpin z) ⬝ᵥ dual X *ᵥ asSpin z = (2 : ℂ) * arg X z := by
  rw [dot_dual_mulVec, nullVec_asSpin]
  norm_cast
  simp only [arg, dotProduct, Fin.sum_univ_three]
  change 2 * (-X 0 * -tang z 0 +
    (X 1 * tang z 1 + X 2 * tang z 2 + X 3 * Tree.rad z)) =
    2 * (tang z 0 * X 0 + tang z 1 * X 1 + tang z 2 * X 2 + Tree.rad z * X 3)
  rarith

theorem dual_hermitian (X : V 4) : (dual X).IsHermitian := by
  rw [IsHermitian, dual, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    psigma_conjTranspose, star_neg, Complex.star_def, Complex.conj_ofReal]

private theorem diagonalize (X : V 4) :
    ∃ (U : CM 2) (d : CV 2), Uᴴ * U = 1 ∧ (∀ i, 0 < (d i).re) ∧
      Uᴴ * den X * U = diagonal d := by
  have h := dual_hermitian X
  let U : CM 2 := h.eigenvectorUnitary
  let d : CV 2 := Complex.ofReal ∘ h.eigenvalues
  have hU : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hd : Uᴴ * dual X * U = diagonal d := by
    simpa using! h.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨U, fun i => 1 - I * d i, hU, ?_, ?_⟩
  · intro i
    simp [d]
  rw [den, mul_sub, mul_one, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    hU, hd]
  rw [← diagonal_smul, ← diagonal_one, diagonal_sub]
  rfl

private theorem det_change {U M : CM 2} (hU : Uᴴ * U = 1) :
    (Uᴴ * M * U).det = M.det := by
  rw [det_mul, det_mul, mul_comm Uᴴ.det, mul_assoc, ← det_mul, hU, det_one, mul_one]

theorem det_den_ne (X : V 4) : (den X).det ≠ 0 := by
  obtain ⟨U, d, hu, hp, hd⟩ := diagonalize X
  rw [← det_change hu, hd, det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => ?_)
  intro he
  have := hp i
  rw [he, Complex.zero_re] at this
  exact lt_irrefl _ this

private def q (M : CM 2) (z : CV 2) : ℂ :=
  -(star z ⬝ᵥ M *ᵥ z)/2

private theorem q_change (U M : CM 2) (z : CV 2) :
    q M (U *ᵥ z) = q (Uᴴ * M * U) z := by
  rw [q, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mul_assoc, q]

private theorem cact_pair {U : CM 2} (hU : Uᴴ * U = 1) :
    PairIsom (cact U) where
  pair x y := by
    rw [pairing_pi, pairing_pi, ← re_dot_asSpin, ← re_dot_asSpin]
    rw [cact, cact, asSpin_asReal, asSpin_asReal, star_mulVec, ← dotProduct_mulVec,
      mulVec_mulVec, hU, one_mulVec]

private theorem integral_change {U : CM 2} (hU : Uᴴ * U = 1) (M : CM 2) :
    (∫ z : V 4, Complex.exp (q M (asSpin z))) =
      ∫ z : V 4, Complex.exp (q (Uᴴ * M * U) (asSpin z)) := by
  rw [← (cact_pair hU).integral]
  simp only [cact, asSpin_asReal, q_change]

private theorem q_diag_term (d z : ℂ) :
    -(conj z * (d * z))/2 = -(d/2) * z.re^2 + -(d/2) * z.im^2 := by
  rw [mul_left_comm, mul_comm _ z, Complex.mul_conj, Complex.normSq_apply]
  push_cast
  ring

private theorem q_diag (d : CV 2) (z : V 4) :
    q (diagonal d) (asSpin z) =
      ∑ i, -(arr4 (d 0) (d 1) (d 0) (d 1) i / 2) * (z i : ℂ)^2 := by
  simp only [q, dotProduct, Fin.sum_univ_two, mulVec_diagonal, Pi.star_apply,
    Complex.star_def, Fin.sum_univ_four, arr4_0, arr4_1, arr4_2, arr4_3]
  rw [neg_add, add_div, q_diag_term, q_diag_term]
  simp only [asSpin, arr2_0, arr2_1]
  abel

private theorem integral_diag (d : CV 2) (hd : ∀ i, 0 < (d i).re) :
    (∫ z : V 4, Complex.exp (q (diagonal d) (asSpin z))) =
      4 * π^2 / (diagonal d).det := by
  have hp (i) : 0 < (d i / 2).re := by
    simpa using (half_pos (hd i))
  simp_rw [q_diag, Complex.exp_sum]
  rw [integral_fin_nat_prod_volume_eq_prod
    (fun i (x : ℝ) => Complex.exp (-(arr4 (d 0) (d 1) (d 0) (d 1) i / 2) * (x : ℂ)^2))]
  simp only [Fin.prod_univ_four, arr4_0, arr4_1, arr4_2, arr4_3]
  rw [mul_assoc _ _ (∫ x, _), mul_mul_mul_comm, ← sq, ← sq,
    integral_gaussian_sq_complex (hp 0), integral_gaussian_sq_complex (hp 1),
    det_diagonal, Fin.prod_univ_two, div_div_eq_mul_div, div_div_eq_mul_div, div_mul_div_comm]
  congr 1
  ring

private theorem integral_q (X : V 4) :
    (∫ z : V 4, Complex.exp (q (den X) (asSpin z))) =
      4 * π^2 / (den X).det := by
  obtain ⟨U, d, hu, hp, hd⟩ := diagonalize X
  rw [integral_change hu, ← det_change hu, hd, integral_diag d hp]

/-! ### Phase averaging -/

private theorem phase_mean {f : CV 2 → ℂ} (hf : Differentiable ℂ f) (z : CV 2) :
    ∫ t, f (cis t • z) ∂angle = f 0 := by
  rw [integral_angle_zero (fun t => by rw [periodic_cis])]
  have h : Differentiable ℂ (fun c : ℂ => f (c • z)) :=
    hf.comp (by fun_prop)
  simpa [Real.circleAverage, circleMap, cis_def] using
    (h.diffContOnCl.circleAverage (c := 0) (R := 1))

private theorem phase_iso (t : ℝ) : PairIsom (phase t) where
  pair x y := by rw [pairing_pi, pairing_pi, dot_phase]

private theorem average {f : V 4 → ℂ} (hf : Continuous f) (hi : Integrable f) :
    (∫ z, f z) = ∫ z, ∫ t, f (phase t z) ∂angle := by
  have h : Integrable (fun p : ℝ × V 4 => f (phase p.1 p.2)) (angle.prod volume) := by
    rw [integrable_prod_iff]
    swap; · exact (hf.comp continuous_phase).aestronglyMeasurable
    refine ⟨.of_forall fun t =>
      ((phase_iso t).volume_preserving.integrable_comp hi.1).mpr hi, ?_⟩
    simp_rw [fun t => (phase_iso t).integral (fun z => ‖f z‖)]
    exact integrable_const _
  rw [← integral_integral_swap h]
  simp_rw [fun t => (phase_iso t).integral f]
  simp

private theorem q_phase (M : CM 2) (t : ℝ) (z : CV 2) :
    q M (cis t • z) = q M z := by
  rw [q, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Complex.star_def, conj_cis, ← cis_add, neg_add_cancel,
    cis_zero, one_mul, q]

private theorem mean_gaussian (X : V 4) {f : CV 2 → ℂ} (hf : Differentiable ℂ f)
    (hi : Integrable fun z => Complex.exp (q (den X) (asSpin z)) * f (asSpin z)) :
    ∫ z, Complex.exp (q (den X) (asSpin z)) * f (asSpin z) =
      4 * π^2 / (den X).det * f 0 := by
  have hs : Continuous asSpin := asSpinCLE.continuous
  have hc : Continuous (q (den X)) := by
    unfold q; fun_prop
  rw [average _ hi]
  swap; · exact (hc.comp hs).cexp.mul (hf.continuous.comp hs)
  simp_rw [asSpin_phase_cis, q_phase, integral_const_mul, phase_mean hf]
  rw [integral_mul_const, integral_q]

private theorem beam_chirp (X : V 4) (v w : CV 2) (z : V 4) :
    Grav.beam v w z * cis (arg X z) =
    let u := asSpin z
    Complex.exp (q (den X) u + star u ⬝ᵥ v + star w ⬝ᵥ (u - v)) := by
  simp only [Grav.beam, cis, ← Complex.exp_add]
  congr 1
  rw [q, den, sub_mulVec, one_mulVec, dotProduct_sub,
    smul_mulVec, dotProduct_smul, arg_spin, smul_eq_mul, dot_asSpin_self,
    dotProduct_sub]
  ring

private def remainder (M : CM 2) (v w C u : CV 2) : ℂ :=
  -(star C ⬝ᵥ M *ᵥ u)/2 + star w ⬝ᵥ ((u + C) - v)

private theorem beam_translate (X : V 4) (v w C : CV 2)
    (he : den X *ᵥ C = (2 : ℂ) • v) (z : V 4) :
    Grav.beam v w (z + asReal C) * cis (arg X (z + asReal C)) =
      Complex.exp (q (den X) (asSpin z)) *
        Complex.exp (remainder (den X) v w C (asSpin z)) := by
  rw [beam_chirp, asSpin_add, asSpin_asReal, ← Complex.exp_add]
  dsimp only
  congr 1
  rw [q, mulVec_add, dotProduct_add, he, dotProduct_smul, smul_eq_mul]
  rw [star_add, add_dotProduct, q, remainder]
  ring

theorem temp_arg (X : V 4) : (arg X).HasTemperateGrowth :=
  (PhaseMul.temp_pairing qua_tang.temp (imQ X)).add (qua_rad.temp.mul (by fun_prop))

theorem gauss_beam (X : V 4) (v w : CV 2) {f : CV 2 → ℂ}
    (hf : Differentiable ℂ f)
    (hi : Integrable fun z => Grav.beam v w z * f (asSpin z)) :
    ∫ z, Grav.beam v w z * cis (arg X z) * f (asSpin z) =
      4 * π^2 / (den X).det * Complex.exp (star w ⬝ᵥ cayley X *ᵥ v) *
        f ((2 : ℂ) • ((den X)⁻¹ *ᵥ v)) := by
  let C := (2 : ℂ) • ((den X)⁻¹ *ᵥ v)
  have he : den X *ᵥ C = (2 : ℂ) • v := by
    unfold C
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_den_ne _)),
      one_mulVec]
  let F := fun z => Grav.beam v w z * cis (arg X z) * f (asSpin z)
  let G := fun u => Complex.exp (remainder (den X) v w C u) * f (u + C)
  have hei (z) : F (z + asReal C) = Complex.exp (q (den X) (asSpin z)) * G (asSpin z) := by
    unfold F G
    rw [beam_translate X _ _ C he, asSpin_add, asSpin_asReal, mul_assoc]
  have hd : Differentiable ℂ G := by
    unfold G remainder mulVec dotProduct
    fun_prop

  have hi' : Integrable F := by
    have hc : Continuous fun z => cis (arg X z) :=
      continuous_cis.comp (temp_arg X).1.continuous
    refine (hi.bdd_mul hc.aestronglyMeasurable
      (.of_forall fun z => (norm_cis _).le)).congr (.of_forall fun z => ?_)
    dsimp only [F]
    rw [← mul_assoc, mul_comm _ (Grav.beam ..)]
  have hi'' := hi'.comp_add_right (asReal C)
  simp_rw [hei] at hi''
  change (∫ z, F z) = _
  rw [← integral_add_right_eq_self F (asReal C), funext hei,
    mean_gaussian X hd hi'']
  unfold G remainder
  rw [mulVec_zero, dotProduct_zero, neg_zero, zero_div, zero_add, zero_add,
    cayley, sub_mulVec, one_mulVec, smul_mulVec, ← mul_assoc]

/-! ### Polarization integrals -/

private theorem qua_spin : Qua spinOne := by
  refine ⟨fun v w i => v ⬝ᵥ (eps * pauli i) *ᵥ w, ?_, fun _ => rfl⟩
  constructor
  · intro w
    exact ⟨fun _ _ => funext fun _ => add_dotProduct ..,
      fun _ _ => funext fun _ => smul_dotProduct ..⟩
  · intro v
    constructor
    · intro x y
      funext i
      rw [mulVec_add, dotProduct_add]
      rfl
    · intro c x
      funext i
      rw [mulVec_smul, dotProduct_smul]
      rfl

private theorem temp_pol (A : CM 2) :
    (fun z => pol (A *ᵥ asSpin z)).HasTemperateGrowth := by
  have h := (qua_spin.pre ((bil_mulVec.right A).comp lin_asSpin)).temp
  exact bil_outer.temp_comp h h

private theorem diff_pol (A : CM 2) (i j : Fin 3) :
    Differentiable ℂ fun v => pol (A *ᵥ v) i j := by
  simp only [pol, spinOne, of_apply, mulVec, dotProduct]
  fun_prop

def integrand (X : V 4) (A : CM 2) (a : GravOsc) (z : V 4) : CM 3 :=
  (a z * cis (arg X z)) • pol (A *ᵥ asSpin z)

def moment (X : V 4) (A : CM 2) (a : GravOsc) : CM 3 :=
  ∫ z, integrand X A a z

section
variable [SchAPI]

theorem cRapOp_chirp (X : V 4) :
    CRapOp (fun (a : GravOsc) z => a z * cis (arg X z)) :=
  (cRapOp_temp (temp_exp_i (temp_arg X))).congr fun _ _ => funext fun _ => mul_comm ..

private theorem cRapOp_pol (A : CM 2) :
    CRapOp (fun (a : GravOsc) z => a z • pol (A *ᵥ asSpin z)) :=
  cRapOp_bilin (ContinuousLinearMap.lsmul ℝ ℂ).flip (fun c x y => mul_smul c y x) (temp_pol A)

private theorem cRapOp_integrand (X : V 4) (A : CM 2) :
    CRapOp (integrand X A) :=
  (cRapOp_pol A).comp (cRapOp_chirp X)

theorem cRapObs_moment (X : V 4) (A : CM 2) :
    CRapObs (moment X A) :=
  cRapObs_integral.comp (cRapOp_integrand X A)

theorem map_moment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L : CM 3 → E} (hL : Lin L) {a : GravOsc} (ha : Rapid a) (X : V 4) (A : CM 2) :
    L (moment X A a) = ∫ z, L ((a z * cis (arg X z)) • pol (A *ᵥ asSpin z)) :=
  (hL.clm.integral_comp_comm ((cRapOp_integrand X A).rapid ha).integrable).symm

variable [OscAPI]

theorem moment_beam (X : V 4) (A : CM 2) (v w : CV 2) :
    moment X A (Grav.beam v w) =
      (4 * π^2 / (den X).det * Complex.exp (star w ⬝ᵥ cayley X *ᵥ v)) •
        pol (A *ᵥ ((2 : ℂ) • ((den X)⁻¹ *ᵥ v))) := by
  have ha := Grav.rapid_beam v w
  ext i j : 2
  have h : Lin (fun m : CM 3 => m i j) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine (map_moment h ha X A).trans ?_
  exact gauss_beam X v w (diff_pol A i j)
    (h.clm.integrable_comp ((cRapOp_pol A).rapid ha).integrable)

theorem gauss_pol (X x ξ : V 4) (A : CM 2) :
    (∫ z, (Grav.coherent x ξ z * cis (arg X z)) • pol (A *ᵥ asSpin z)) =
      let v := Grav.labelV (x, ξ)
      let w := Grav.labelW (x, ξ)
      (4 * π / (den X).det *
        Complex.exp (star w ⬝ᵥ cayley X *ᵥ v - (star v ⬝ᵥ v + star w ⬝ᵥ w)/2)) •
          pol (A *ᵥ ((2 : ℂ) • ((den X)⁻¹ *ᵥ v))) := by
  dsimp only
  change moment X A (Grav.coherent x ξ) = _
  rw [Grav.coherent_label, (cRapObs_moment X A).csmul _ (Grav.rapid_beam ..),
    moment_beam, smul_smul, Grav.ip_label, dispPair_self, Complex.ofReal_zero, mul_zero,
    add_zero, div_div, show (2:ℂ)*2=4 by norm_num, mul_mul_mul_comm, ← Complex.exp_add,
    neg_div, neg_add_eq_sub]

  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← mul_div_assoc, mul_left_comm, sq, inv_mul_cancel_left₀ hp]

end

/-! ## Cayley transformation -/

local macro "pair" : tactic =>
  `(tactic| (apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat]))

theorem det_den (X : V 4) :
    (den X).det = 2 * ((Dia.quad X : ℂ) + I * X 0) := by
  rw [den, dual, psigma_eq, ← mat2_one, mat2_smul, mat2_add, mat2_smul, mat2_sub, mat2_det]
  simp only [Dia.quad, dotProduct, Fin.sum_univ_four, ESU.eta, mulVec_diagonal,
    vecT, space, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl, arr4_0, arr4_1, arr4_2, arr4_3]
  pair <;> rarith

theorem det_den_coord [Dia.API] {b : Bool} {x : ESU} (hx : Dia.scale b x ≠ 0) :
    (den (Dia.coord b x)).det = 2 * cis x.1 / Dia.scale b x := by
  rw [det_den, cis_def, Complex.exp_ofReal_mul_I,
    ← Dia.quad_coord hx, Dia.coord, Pi.smul_apply, smul_eq_mul,
    show Dia.numer b x 0 = Real.sin x.1 from rfl]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hx]

private theorem normQuarter : Grav.wallQuarterQ ⬝ᵥ Grav.wallQuarterQ = 1 := by
  rw [Grav.wallQuarterQ, smul_dotProduct, dotProduct_smul, smul_smul, ← sq, inv_pow,
    Real.sq_sqrt (by norm_num)]
  simp only [dotProduct, Fin.sum_univ_four, arr4_0, arr4_1, arr4_2, arr4_3, smul_eq_mul]
  norm_num

local notation "Un" => Matrix.unitaryGroup (Fin 2) ℂ

theorem det_turn (b : Bool) : (turn b).det = 1 := by
  cases b
  · exact det_one
  · change (qmat _).det = _
    rw [det_qmat, normQuarter, Complex.ofReal_one]

theorem qmat_un (x : S3) : qmat x.1 ∈ Un :=
  mem_unitaryGroup_iff'.mpr (by simpa only [S3.spin_one_degree] using! S3.spin_unitary 1 x)

theorem turn_un (b : Bool) : turn b ∈ Un := by
  cases b
  · exact (Un).one_mem
  · exact qmat_un ⟨_, normQuarter⟩

private theorem recenter (b : Bool) (q : V 4) :
    (turn b)ᴴ * qmat q * (turn b)ᴴ =
      qmat (packQ (Dia.side b q) (Dia.axis b q)) := by
  cases b
  · rw [show turn false = 1 from rfl, conjTranspose_one, one_mul, mul_one]
    congr 1
    funext i; fin_cases i <;> rfl
  rw [show turn true = qmat Grav.wallQuarterQ from rfl, ← qmat_conjQ, ← qmat_mulQ,
    ← qmat_mulQ, Grav.wallQuarterQ, conjQ_smul, smul_mulQ, smul_mulQ, mulQ_smul, smul_smul,
    ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  congr 1
  change (2:ℝ)⁻¹ • mulQ (mulQ (packQ (arr3 (-0) (-0) (- -1)) 1) q)
    (packQ (arr3 (-0) (-0) (- -1)) 1) =
    packQ (arr3 (imQ q 0) (imQ q 1) (reQ q)) (-imQ q 2)
  apply Qext <;>
    simp only [imQ_smul, reQ_smul, mulQ_im, mulQ_re, imQ_packQ, reQ_packQ]
  case' hi => apply ext3
  all_goals
    simp only [dotProduct, Fin.sum_univ_three, cross3, arr3_0, arr3_1, arr3_2,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rarith

private theorem lin_dual : Lin dual := by
  constructor
  · intro x y
    rw [dual, dual, dual, Pi.add_apply, Complex.ofReal_add,
      show space (x+y) = space x + space y from rfl, psigma_add, neg_add, add_smul]
    abel
  · intro r x
    rw [dual, dual, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      show space (r • x) = r • space x from rfl, psigma_smul,
      ← Complex.coe_smul, smul_add, smul_smul, mul_neg]

def base (b : Bool) (q : V 4) :=
  turn b * (qmat q)ᴴ * turn b

theorem base_un (b : Bool) (q : S3) : base b q.1 ∈ Un :=
  (Un).mul_mem ((Un).mul_mem (turn_un b) (Unitary.star_mem (qmat_un q))) (turn_un b)

-- Cayley formula: write scale times the denominator as the identity times
-- `cis t` plus a unitary (`base` dagger). Then the adjoint is also the
-- product with a unitary on the right (`base` times `cis (-t)`).

private theorem scale_den {b : Bool} {x : ESU} (hx : Dia.scale b x ≠ 0) :
    (Dia.scale b x : ℂ) • den (Dia.coord b x) =
      cis x.1 • 1 + (base b x.2.1)ᴴ := by
  rw [base, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← mul_assoc,
    recenter, qmat, imQ_packQ, reQ_packQ]
  rw [den, smul_sub, smul_comm _ I, Complex.coe_smul _ (dual _), ← lin_dual.map_smul,
    Dia.coord, smul_smul, mul_inv_cancel₀ hx, one_smul]
  rw [dual, Dia.numer, space_vecT, vecT_zero, cis_def, Complex.exp_ofReal_mul_I,
    Dia.scale, Complex.ofReal_add]
  module

def compU (b : Bool) (x : ESU) :=
  cis (-x.1) • base b x.2.1

theorem compU_un (b : Bool) (x : ESU) : (compU b x)ᴴ * compU b x = 1 := by
  rw [compU, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, conj_cis, ← cis_add, neg_add_cancel, cis_zero, one_smul]
  exact (base_un b x.2).1

private theorem den_compU {b : Bool} {x : ESU} (hx : Dia.scale b x ≠ 0) :
    den (Dia.coord b x) * compU b x = (den (Dia.coord b x))ᴴ := by
  apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hx)
  have h := congrArg conjTranspose (scale_den hx)
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at h
  have he : (base b x.2.1)ᴴ * base b x.2.1 = 1 := (base_un b x.2).1
  dsimp only
  rw [h, ← Matrix.smul_mul, scale_den hx, add_mul, Matrix.smul_mul, one_mul, compU,
    smul_smul, ← cis_add, add_neg_cancel, cis_zero, one_smul, Matrix.mul_smul, he,
    conjTranspose_add, conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose,
    Complex.star_def, conj_cis, add_comm]

private theorem unit_det (X : V 4) : IsUnit (den X).det :=
  isUnit_iff_ne_zero.mpr (det_den_ne X)

private theorem adj_den (X : V 4) :
    (den X)ᴴ = (2 : ℂ) • 1 - den X := by
  rw [den, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
    (dual_hermitian X).eq, Complex.star_def, Complex.conj_I, neg_smul, two_smul]
  abel

theorem cayley_coord {b : Bool} {x : ESU} (hx : Dia.scale b x ≠ 0) :
    cayley (Dia.coord b x) = compU b x := by
  apply (((den _).isUnit_iff_isUnit_det).mpr (unit_det (Dia.coord b x))).mul_right_inj.mp
  rw [den_compU hx, adj_den, cayley, mul_sub, Matrix.mul_smul,
    mul_nonsing_inv _ (unit_det _), mul_one]

theorem cayley_unitary [Dia.API] (X : V 4) : (cayley X)ᴴ * cayley X = 1 := by
  have hx : Dia.scale true (Dia.embed true X) ≠ 0 := by
    rw [Dia.scale_embed]
    exact (Dia.factor_pos X).ne'
  rw [← Dia.coord_embed true X, cayley_coord hx, compU_un]

/-! ### Differentiate to identify the spin lift -/

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem deriv_lin [FiniteDimensional ℝ E] {L : E → F} (h : Lin L)
    {f : ℝ → E} {a} (hf : HasDerivAt f a 0) :
    HasDerivAt (fun t => L (f t)) (L a) 0 :=
  h.clm.hasFDerivAt.comp_hasDerivAt _ hf

private theorem deriv_bil [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E → F → G} (h : Bil L) {f : ℝ → E} {a} (hf : HasDerivAt f a 0)
    {g : ℝ → F} {b} (hg : HasDerivAt g b 0) :
    HasDerivAt (fun t => L (f t) (g t)) (L (f 0) b + L a (g 0)) 0 :=
  (h.bounded.hasFDerivAt _).comp_hasDerivAt _ (hf.prodMk hg)

private theorem deriv_line (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

private def curve (x : ESU) (v : V 4) (t : ℝ) : ESU :=
  (ESU.chart x).symm (ESU.chart x x + t • (ESU.frame x *ᵥ v))

private theorem through (x : ESU) (v : V 4) : curve x v 0 = x := by
  rw [curve, zero_smul, add_zero, (ESU.chart x).left_inv (ESU.mem x)]

private theorem deriv_curve {x : ESU} (v : V 4) {f : ESU → E} (hf : CmAt ESU ∞ f x) :
    HasDerivAt (fun t => f (curve x v t)) (mderiv ESU f x (ESU.frame x *ᵥ v)) 0 := by
  refine HasFDerivAt.comp_hasDerivAt (l := f ∘ (ESU.chart x).symm) 0 ?_ (deriv_line ..)
  simp only [zero_smul, add_zero]
  exact (hf.hasMDerivAt (by simp)).hasFDerivAt

end

private theorem adj_lin : Lin (fun M : CM 2 => Mᴴ) :=
  ⟨conjTranspose_add, fun c M => by rw [conjTranspose_smul, star_trivial]⟩

private theorem base_lin (b : Bool) : Lin (base b) := by
  have hQ : Lin qmat := ⟨qmat_add, fun _ _ => (qmat_smul ..).trans (Complex.coe_smul ..)⟩
  exact (bil_matmul.left _).comp ((bil_matmul.right _).comp (adj_lin.comp hQ))

private theorem base_space (b : Bool) (q : S3) (w : V 3) :
    base b (S3.basisAt q w) =
    I • (base b q.1 * (turn b)ᴴ * psigma w * turn b) := by
  have h : turn b * (turn b)ᴴ = 1 := (turn_un b).2
  rw [base, S3.basisAt, qmat_mulQ, qmat_axis, conjTranspose_mul, conjTranspose_smul,
    Complex.star_def, map_neg, Complex.conj_I, neg_neg, psigma_conjTranspose,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, base,
    mul_assoc _ (turn b) (turn b)ᴴ, h, mul_one]

private theorem deriv_compU (b : Bool) (x : ESU) (v : V 4) :
    HasDerivAt (fun t => compU b (curve x v t))
      (I • (compU b x * (turn b)ᴴ * dual v * turn b)) 0 := by
  have h := deriv_curve v (ESU.cm_incl x)
  rw [ESU.mderiv_incl_fr] at h
  have hq : HasDerivAt (fun t => (curve x v t).2.1) (S3.basisAt x.2 (space v)) 0 := h.snd
  have ht : HasDerivAt (fun t => -(curve x v t).1) (- v 0) 0 := HasDerivAt.neg h.fst
  have hc := ((hasDerivAt_cis _).scomp _ ht).smul (deriv_lin (base_lin b) hq)
  convert! hc using 1
  simp only [Function.comp_apply, through, base_space]
  have hi : (turn b)ᴴ * turn b = 1 := (turn_un b).1
  rw [dual, mul_add, add_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul, mul_assoc _ _ (turn b),
    hi, mul_one, compU, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul]
  rw [Complex.real_smul, Complex.ofReal_neg]
  module

section
variable [Dia.API] {b : Bool} {x : ESU}

private theorem deriv_den (hx : Dia.scale b x ≠ 0) (v : V 4) :
    HasDerivAt (fun t => den (Dia.coord b (curve x v t)))
      ((-I / Dia.scale b x) • dual (Dia.lor b x *ᵥ v)) 0 := by
  have h := deriv_curve v (Dia.cmAt_coord hx)
  rw [← jac_mulVec_flat, Dia.jac_coord hx, smul_mulVec, mulVec_mulVec,
    mul_assoc, ESU.coframe_mul_frame, mul_one] at h
  convert! ((deriv_lin lin_dual h).const_smul I).const_sub (1 : CM 2) using 1
  rw [lin_dual.map_smul, ← Complex.coe_smul, Complex.ofReal_inv, smul_smul, div_eq_mul_inv,
    neg_mul, neg_smul]

theorem dual_lor (hx : Dia.scale b x ≠ 0) (v : V 4) :
    dual (Dia.lor b x *ᵥ v) =
      ((Dia.scale b x : ℂ) / 2) • ((lift b x)ᴴ * dual v * lift b x) := by
  -- In shorthand `M = den`, `U = compU`. Differentiate `M (U+1) = 2`.
  -- This gives `-dM (U+1) = M dU`. Then multiply by `M` on the right.
  have he : (fun t => den (Dia.coord b (curve x v t)) * (compU b (curve x v t) + 1))
      =ᶠ[𝓝 (0 : ℝ)] (fun _ => (2 : ℂ) • (1 : CM 2)) := by
    filter_upwards [(deriv_curve v (Dia.cm_scale b x)).continuousAt.eventually_ne
      (by simpa [through] using hx)] with t ht
    rw [mul_add, den_compU ht, adj_den, mul_one, sub_add_cancel]
  have hd := (deriv_bil bil_matmul (deriv_den hx v)
    ((deriv_compU b x v).add_const 1)).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq he)
  replace hd := congrArg (· * den (Dia.coord b x)) hd

  have hU : (compU b x + 1) * den (Dia.coord b x) = (2 : ℂ) • 1 := by
    rw [← cayley_coord hx, cayley, sub_add_cancel, Matrix.smul_mul,
      nonsing_inv_mul _ (unit_det _)]
  rw [through, add_mul, mul_assoc _ (compU b x + 1), hU, Matrix.mul_smul, Matrix.mul_smul,
    mul_one, smul_smul, neg_div, mul_neg, neg_smul, zero_mul, ← sub_eq_add_neg,
    sub_eq_zero, Matrix.smul_mul] at hd
  simp only [lift, conjTranspose_mul, ← mul_assoc, den_compU hx] at hd ⊢
  have hs := Complex.ofReal_ne_zero.mpr hx
  apply smul_right_injective _ (mul_ne_zero two_ne_zero (div_ne_zero Complex.I_ne_zero hs))
  dsimp only
  rw [← hd, smul_smul]
  congr 1
  field_simp

end

/-! ## Plane formulas -/

theorem beamField_eq (x : ESU) (v w : CV 2) :
    Grav.beamField v w x =
      (8 * (π : ℂ)^2 * cis (-3*x.1) * Complex.exp (star w ⬝ᵥ compU true x *ᵥ v)) •
        pol (turn true *ᵥ v) := by
  have h : cis (-x.1) = Complex.exp (-I * x.1) := by
    rw [cis_def, Complex.ofReal_neg, neg_mul, neg_mul, mul_comm]
  rw [Grav.beamField, compU, h, base, smul_mulVec, dotProduct_smul]
  dsimp only
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, Complex.exp_add, ← mul_assoc, cis_def,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, mul_right_comm _ I]
  rfl

section
variable [SchAPI] [OscAPI] [Dia.API]

theorem pref_moment (v w : CV 2) {x : ESU} (hx : Dia.scale true x ≠ 0) :
    (cis (-2 * x.1) / (4 * Dia.scale true x)) •
      moment (Dia.coord true x) (lift true x) (Grav.beam v w) = Grav.beamField v w x := by
  rw [moment_beam, det_den_coord hx, cayley_coord hx, beamField_eq, lift,
    mulVec_smul, mulVec_mulVec, mul_assoc, mul_nonsing_inv _ (unit_det _), mul_one,
    pol_smul, smul_smul, smul_smul]
  congr 1
  rw [show -2*x.1 = -3*x.1 + x.1 by ring, cis_add]
  field_simp [Complex.ofReal_ne_zero.mpr hx, cis_ne_zero]
  ring

theorem plane {a : GravOsc} (ha : Rapid a)
    {x : ESU} (hx : Dia.scale true x ≠ 0) :
    graviton a x =
      (cis (-2 * x.1) / (4 * Dia.scale true x)) •
        moment (Dia.coord true x) (lift true x) a := by
  ext i j : 2
  have h : Lin (fun m : CM 3 => m i j) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have ht := (cRapObs_moment (Dia.coord true x) (lift true x)).op_smul
    (cis (-2 * x.1) / (4 * Dia.scale true x))
  exact Grav.observe_eq _ (ht.post h.clm)
    (fun c _ he => congrArg _ (ht.csmul c he))
    (fun v w => congrArg (fun m : CM 3 => m i j) (pref_moment v w hx)) ha

end

/-! ### Scalar plane wave and global smoothness -/

section
open Grav

variable [OscAPI]

private theorem invFun_rotPhase {A B : CM 2} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (Z : V 4 × V 4) :
    Function.invFun (rotPhase A B) Z = rotPhase Aᴴ Bᴴ Z := by
  have h : rotPhase A B (rotPhase Aᴴ Bᴴ Z) = Z := by
    rw [rotPhase, rotPhase, labelV_center, labelW_center, mulVec_mulVec, mulVec_mulVec,
      mul_eq_one_comm.mp hA, mul_eq_one_comm.mp hB, one_mulVec, one_mulVec, center_label]
  exact (rotation_rotPhase hA hB).injective ((Function.invFun_eq ⟨_, h⟩).trans h.symm)

variable [SchAPI]

-- Smooth parameter dependence from the change of variables in STFT.

theorem rapAt_rotate {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {p : P} {a : P → GravOsc} (ha : RapAt a p)
    {A B : P → CM 2} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hu : ∀ x, (A x)ᴴ * A x = 1) (hv : ∀ x, (B x)ᴴ * B x = 1) :
    RapAt (fun x => rotate (A x) (B x) (a x)) p := by
  let L := fun x => Function.invFun (rotPhase (A x) (B x))
  have h (x) : PairIsom (L x) := (rotation_rotPhase (hu x) (hv x)).inv
  refine (rapOp_stftSynth rapid_oscVac).rapAt
    (rapAt_pre ((rapOp_stft rapid_oscVac).rapAt ha)
      (L := L) (fun x => ⟨(h x).add, (h x).smul⟩) ?_ (h p).injective)
  intro Z
  simp_rw [L, fun x => invFun_rotPhase (hu x) (hv x)]
  have ha' := (bil_mulVec.left (labelV Z)).contDiff.comp (adj_lin.contDiff.comp hA)
  have hb' := (bil_mulVec.left (labelW Z)).contDiff.comp (adj_lin.contDiff.comp hB)
  exact (contDiff_asReal.comp (ha'.add hb')).prodMk
    (contDiff_asReal.comp ((contDiff_const (c := -I)).smul (ha'.sub hb')))

variable [Dia.API]

-- Match Gaussian values with evaluation after unitary rotation.

private theorem scalar_osc {a : GravOsc} (ha : Rapid a) (X : V 4) :
    (∫ z, a z * cis (arg X z)) =
      4 * π^2 / (den X).det * rotate (-cayley X) 1 a 0 := by
  have hU : (-cayley X)ᴴ * (-cayley X) = 1 := by
    rw [conjTranspose_neg, neg_mul_neg, cayley_unitary]
  have hI : (1 : CM 2)ᴴ * 1 = 1 := by rw [conjTranspose_one, mul_one]
  have hR : CRapOp (rotate (-cayley X) 1) :=
    ⟨rapOp_rotate hU hI, fun _ _ _ => rotate_smul ..⟩
  have hs := cRapObs_integral.comp (cRapOp_chirp X)
  have ht := ((cRapObs_eval 0).comp hR).op_smul (4 * π^2 / (den X).det)
  refine hs.ext_beam ht.toRapObs hs.csmul ht.csmul ?_ ha
  intro v w
  have hg := gauss_beam X v w (differentiable_const 1)
    ((rapid_beam v w).integrable.mul_const 1)
  simp only [mul_one] at hg
  rw [hg, rotate_beam hU hI]
  have hs0 : asSpin 0 = 0 := map_zero asSpinCLE
  simp only [beam, hs0, star_zero, zero_dotProduct, dotProduct_zero, Complex.ofReal_zero,
    neg_zero, zero_div, zero_add, neg_mulVec, one_mulVec, dotProduct_neg, sub_neg_eq_add,
    smul_eq_mul]

theorem scalar_disk {a : GravOsc} (ha : Rapid a) :
    ∃ F : V 4 → ℂ, ContDiff ℝ ∞ F ∧
      Function.Periodic F (tx (2*π) 0) ∧
      ∀ x, Dia.dscale x ≠ 0 →
        (∫ z, a z * cis (arg (Dia.dcoord x) z)) = (Dia.dscale x : ℂ) * F x := by
  let s := ESU.stereo.symm
  let A := fun x => -compU true (s x)
  have hs : ContDiff ℝ ∞ (fun x => ESU.incl (s x)) :=
    cm_flat_iff.mp (ESU.cm_incl.comp ESU.cd_stereo_symm)
  have hA : ContDiff ℝ ∞ A :=
    ((contDiff_cis.comp hs.fst.neg).smul ((base_lin true).contDiff.comp hs.snd)).neg
  have hu (x) : (A x)ᴴ * A x = 1 := by
    rw [show A x = _ from rfl, conjTranspose_neg, neg_mul_neg, compU_un]
  have hr : ContDiff ℝ ∞ (fun x => rotate (A x) 1 a 0) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have h := rapAt_rotate (RapAt.const ha x) hA (contDiff_const (c := 1))
      hu (fun _ => by rw [conjTranspose_one, mul_one])
    exact (h.smooth 0).comp (f := fun y => (y, 0)) x (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨fun x => (2 * π^2 / cis (s x).1) * rotate (A x) 1 a 0, ?_, ?_, ?_⟩
  · have hi := (contDiff_cis.comp hs.fst).inv (fun _ => cis_ne_zero _)
    simp only [div_eq_mul_inv]
    exact ((contDiff_const (c := (2 * π^2 : ℂ))).mul hi).mul hr

  · intro x
    have h : space (x + tx (2 * π) 0) = space x := by
      change sp _ = sp _
      rw [sp_add, sp_tx, add_zero]
    dsimp only [A, s, compU]
    rw [ESU.stereo_symm, ESU.stereo_symm, Pi.add_apply, tx_zero, h]
    dsimp only
    rw [periodic_cis, neg_add, periodic_cis.neg]
  · intro x hx
    have h : Dia.scale true (ESU.stereo.symm x) ≠ 0 := by rw [Dia.scale_stereo]; exact hx
    dsimp only [A, s]
    rw [← Dia.coord_stereo, scalar_osc ha, det_den_coord h, cayley_coord h,
      Dia.scale_stereo, div_div_eq_mul_div]
    field_simp
    ring

end

/-! ## Spin bivector -/

/-- The chiral bivector of a spinor. -/
def biv (z : CV 2) (v w : V 4) :=
  -Tree.wedge (dual v *ᵥ z) (dual w *ᵥ z)

private theorem wedge_smul (c : ℂ) (v w : CV 2) :
    Tree.wedge (c • v) (c • w) = c^2 * Tree.wedge v w := by
  simp only [Tree.wedge, Pi.smul_apply, smul_eq_mul]
  ring

theorem biv_lift [Dia.API] {b : Bool} {x : ESU} (hx : Dia.scale b x ≠ 0)
    (z : CV 2) (v w : V 4) :
    biv (lift b x *ᵥ z) v w =
      2 * cis x.1 / Dia.scale b x * biv z (Dia.lor b x *ᵥ v) (Dia.lor b x *ᵥ w) := by
  have hd : (lift b x)ᴴ.det = 2 * cis (-x.1) / Dia.scale b x := by
    rw [det_conjTranspose, lift, det_mul, det_turn, one_mul, det_den_coord hx, Complex.star_def,
      map_div₀, map_mul, map_ofNat, conj_cis, Complex.conj_ofReal]
  rw [biv, biv, dual_lor hx, dual_lor hx, smul_mulVec, smul_mulVec, wedge_smul]
  simp only [← mulVec_mulVec]
  rw [wedge_mulVec, hd]
  field_simp [Complex.ofReal_ne_zero.mpr hx]

  rw [mul_assoc, ← cis_add, add_neg_cancel, cis_zero, mul_one]

abbrev cv {m : Type} (v : m → ℝ) := Complex.ofReal ∘ v

private theorem dot_eps (z w : CV 2) : z ⬝ᵥ eps *ᵥ w = Tree.wedge z w := by
  rw [eps_mulVec, dotProduct, Fin.sum_univ_two, arr2_0, arr2_1, Tree.wedge, mul_neg,
    sub_eq_add_neg]

private theorem transpose_psigma (u : V 3) :
    (psigma u)ᵀ * eps = -(eps * psigma u) := by
  rw [psigma_eq, eps, mat2_transpose, mat2_mul, mat2_mul, mat2_neg]
  simp

open Collar (put)

theorem biv_space (z : CV 2) (u : V 3) (t : ℝ) (w : V 3) :
    biv z (put 0 u) (put t w) =
      ((-(t : ℂ)) • cv u + I • cv (cross3 u w)) ⬝ᵥ spinOne z := by
  have h (s : ℝ) (a : V 3) : space (put s a) = a := Collar.tail_put s a
  rw [biv, dual, h, Collar.put_zero, Complex.ofReal_zero, neg_zero, zero_smul, zero_add,
    ← dot_eps, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    transpose_psigma, neg_mulVec, dotProduct_neg, neg_neg, mulVec_mulVec,
    mul_assoc, dual, h, Collar.put_zero, mul_add, Matrix.mul_smul, mul_one, psigma_mul]
  simp only [← mulVec_mulVec, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul,
    one_mulVec, dotProduct_add, dotProduct_smul, dot_eps_mulVec, smul_zero, zero_add,
    add_dotProduct, smul_dotProduct, ← dot_spinOne]
  rfl

theorem biv_flat (z : V 4) (y : V 3) :
    biv (asSpin z) (packQ 0 1) (packQ y 0) = 2 * I * (cv y ⬝ᵥ zz z) := by
  have e : packQ (0 : V 3) 1 = put 0 (arr3 0 0 1) := by ext i; fin_cases i <;> rfl
  have f : packQ y 0 = put (y 0) (arr3 (y 1) (y 2) 0) := by ext i; fin_cases i <;> rfl
  rw [e, f, biv_space, spinOne_eq, zz]
  simp only [Tree.polar, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, cv, Function.comp_apply, cross3, arr3_0, arr3_1, arr3_2]
  push_cast
  ring

def phaseMat (n : V 3) : CM 3 :=
  let P := vecMulVec (cv n) (cv n)
  P + I • (1-P)

theorem biv_wall (z : CV 2) {n : V 3} (hn : n ⬝ᵥ n = 1) (u : V 3) :
    biv z (put 0 (-n)) (put (n ⬝ᵥ u) (cross3 n u)) =
      (phaseMat n *ᵥ cv u) ⬝ᵥ spinOne z := by
  have hc : ((n ⬝ᵥ u : ℝ) : ℂ) = cv n ⬝ᵥ cv u := Complex.ofRealHom.map_dotProduct n u
  rw [biv_space, neg_cross3, cross3_cross3, hn, one_smul, neg_sub, phaseMat]
  congr 1
  rw [add_mulVec, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, ← hc]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, cv, Function.comp_apply,
    Pi.neg_apply, Complex.ofReal_neg, Complex.ofReal_sub, op_smul_eq_smul, Complex.ofReal_mul,
    neg_mul_neg]

/-! ### Compact-to-flat comparison at the wall -/

def wall (p : cyl) : ESU := (p.1, S3.equator p.2)

private theorem rad_zero : Collar.rad (0 : ℝ) = 1 := by norm_num [Collar.rad]

theorem pt_wall (p : cyl) : Collar.pt 0 p.1 p.2.1 = cylMap p := by
  rw [Collar.pt, rad_zero, one_smul]
  rfl

theorem stereo_wall (p : cyl) :
    ESU.stereo.symm (cylMap p) = wall p := by
  rw [ESU.stereo_symm, cylMap, wall, tx_zero]
  refine Prod.ext rfl (Subtype.ext ?_)
  have hf : sph.factor p.2.1 = 1 := by rw [sph.factor, p.2.2]; norm_num
  change ((sph.stereo true).symm (sp (tx _ _))).1 = packQ p.2.1 0
  rw [sp_tx, sph.val_stereo_symm, sph.param, hf, one_smul, sub_self, mul_zero]
  funext i; fin_cases i <;> rfl

private theorem cross_mulVec (u v : V 3) : Hyp.crossMat u *ᵥ v = cross3 u v := by
  let L : V 3 →ₗ[ℝ] V 3 := ⟨⟨cross3 u, cross3_add u⟩, fun c x => cross3_smul u x c⟩
  suffices Hyp.crossMat u = LinearMap.toMatrix' L by
    rw [this, LinearMap.toMatrix'_mulVec]; rfl
  ext i j
  rw [LinearMap.toMatrix'_apply]
  fin_cases i <;> rfl

open Collar in
theorem co_wall {n : V 3} (hn : n ⬝ᵥ n = 1) (t s : ℝ) (u : V 3) :
    Hyp.coframe (put t n) *ᵥ (frame 0 n *ᵥ put s u) =
      put (n ⬝ᵥ u) (s • (-n) + cross3 n u) := by
  have hf : factor n = 1 := by rw [factor, hn]; norm_num
  have hd : slope (0 : ℝ) = -1 := by norm_num [Collar.slope]
  rw [Hyp.coframe, Hyp.axes, z, tail_put, hf, sub_self, zero_smul, zero_add, one_smul,
    one_smul, frame, rad_zero, hd, neg_one_smul, one_smul,
    block_mulVec, border, block_mulVec, zero_mul, zero_add, one_mul, zero_dotProduct,
    add_zero, smul_zero, zero_add]
  rw [Collar.proj, sub_mulVec, one_mulVec, add_mulVec, nn]
  simp only [vecMulVec_mulVec, op_smul_eq_smul, cross_mulVec, sub_eq_add_neg,
    cross3_add, cross3_smul, cross3_neg, cross3_self, dotProduct_add, dotProduct_smul,
    dotProduct_neg, hn, smul_eq_mul, mul_one, neg_zero, smul_zero, add_zero,
    zero_add, add_neg_cancel, neg_smul, smul_neg]

section
variable [Dia.API]

theorem lor_wall {p : cyl} (hp : Dia.wallScale p ≠ 0) (s : ℝ) (u : V 3) :
    Dia.lor true (wall p) *ᵥ put (p.2.1 ⬝ᵥ u) (s • (-p.2.1) + cross3 p.2.1 u) =
      packQ (Dia.wallLor p *ᵥ u) s := by
  rw [← co_wall p.2.2 p.1, ← Dia.collarLor_wall hp, Dia.collarLor,
    pt_wall p, Dia.dlor, stereo_wall, ← mulVec_mulVec, ← mulVec_mulVec]
  rfl

theorem scale_wall (p : cyl) : Dia.scale true (wall p) = Dia.wallScale p := by
  rw [← stereo_wall, Dia.scale_stereo]
  rfl

theorem arg_wall (p : cyl) (z : V 4) :
    arg (Dia.coord true (wall p)) z = tang z ⬝ᵥ Dia.wallMap p := by
  rw [← stereo_wall, Dia.coord_stereo, Dia.dcoord_cylMap, arg, imQ_packQ,
    show packQ _ (0 : ℝ) 3 = 0 from rfl, mul_zero, add_zero]

section
variable {m n : Type}

abbrev cx (A : Matrix m n ℝ) := A.map Complex.ofReal

omit [Dia.API] in
theorem cx_mulVec [Fintype n] (A : Matrix m n ℝ) (u : n → ℝ) :
    cx A *ᵥ cv u = cv (A *ᵥ u) :=
  funext fun i => (Complex.ofRealHom.map_mulVec A u i).symm

omit [Dia.API] in
theorem cv_single [DecidableEq n] (i : n) : cv (Pi.single i 1) = Pi.single i 1 := by
  ext j : 1
  simp only [cv, Function.comp_apply, Pi.single_apply]
  split
  · exact Complex.ofReal_one
  exact Complex.ofReal_zero

end

-- Apply `biv_lift` to the normal and a tangent vector.

theorem phase_wall {p : cyl} (hp : Dia.wallScale p ≠ 0) (z : V 4) :
    (phaseMat p.2.1)ᵀ *ᵥ spinOne (lift true (wall p) *ᵥ asSpin z) =
      (2 * cis p.1 / Dia.wallScale p * (2 * I)) • ((cx (Dia.wallLor p))ᵀ *ᵥ zz z) := by
  have hs : Dia.scale true (wall p) ≠ 0 := by rwa [scale_wall]
  have hn := lor_wall hp 1 0
  rw [dotProduct_zero, one_smul, ← cross_mulVec, mulVec_zero, add_zero, mulVec_zero] at hn
  funext i

  have e (v : CV 3) : v i = cv (Pi.single i 1) ⬝ᵥ v := by
    rw [cv_single, single_dotProduct, one_mul]
  have ht := lor_wall hp 0 (Pi.single i 1)
  rw [zero_smul, zero_add] at ht
  refine (e _).trans (Eq.trans ?_ (e _).symm)
  rw [dotProduct_mulVec, vecMul_transpose, ← biv_wall _ p.2.2, biv_lift hs,
    hn, ht, biv_flat, scale_wall, dotProduct_smul, dotProduct_mulVec, vecMul_transpose,
    cx_mulVec, smul_eq_mul, ← mul_assoc]
  rfl

/-! ## Corner and shape -/

omit [Dia.API] in
private theorem lin_sandwich (S : CM 3) : Lin (fun C => Sᵀ * C * S) :=
  (bil_matmul.left S).comp (bil_matmul.right Sᵀ)

variable [SchAPI] [OscAPI]

-- Insert the plane formula in the corner. `phase_wall` then transforms
-- the integrand (a matrix of rank at most one) to the desired polarization.

theorem corner_plane {a : GravOsc} (ha : Rapid a)
    {p : cyl} (hp : Dia.wallScale p ≠ 0) :
    corner a p =
      let J := cx (Dia.wallLor p)
      ((8 : ℂ)/3 / (Dia.wallScale p : ℂ)^3) • (Jᵀ * wallPol a (Dia.wallMap p) * J) := by
  have hs : Dia.scale true (wall p) ≠ 0 := by rwa [scale_wall]
  dsimp only
  change (-2/3 : ℂ) • ((phaseMat p.2.1)ᵀ * graviton a (wall p) * phaseMat p.2.1) = _
  rw [plane ha hs, Matrix.mul_smul, Matrix.smul_mul, scale_wall,
    show (wall p).1 = p.1 from rfl]
  rw [map_moment (lin_sandwich _) ha, map_wallPol (lin_sandwich _) ha]

  rw [← integral_smul, ← integral_smul, ← integral_smul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have hv (v) : pol v = vecMulVec (spinOne v) (spinOne v) := rfl
  simp only [arg_wall, hv, zsq, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
    vecMulVec_mul, ← mulVec_transpose]
  rw [phase_wall hp, smul_vecMulVec, vecMulVec_smul]
  simp only [smul_smul]
  congr 1
  have h : cis (-2 * p.1) * cis p.1 ^ 2 = 1 := by
    rw [sq, ← cis_add, ← cis_add, show -2*p.1+(p.1+p.1)=0 by ring, cis_zero]
  field_simp

  rw [Complex.I_sq, mul_neg_one, neg_div, neg_neg, ← neg_mul]
  congr 1
  linear_combination 32 * a z * cis (tang z ⬝ᵥ Dia.wallMap p) * h

end

/-! ### Shape -/

private theorem lin_im : Lin (imQ (α := ℝ)) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem cx_lin {m n : Type} [Fintype m] [Fintype n] :
    Lin (cx (m := m) (n := n)) :=
  ⟨fun _ _ => Matrix.ext fun _ _ => Complex.ofReal_add ..,
   fun _ _ => Matrix.ext fun _ _ => Complex.ofReal_mul ..⟩

private theorem cx_mul {m n p : Type} [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    cx (A * B) = cx A * cx B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private def drop : Matrix (Fin 3) (Fin 4) ℂ :=
  of fun i => Pi.single i.succ 1

private theorem drop_mul (u : CV 4) : drop *ᵥ u = Collar.tail u := by
  funext i
  change Pi.single i.succ 1 ⬝ᵥ u = _
  rw [single_dotProduct, one_mul]
  rfl

private theorem drop_form (M : CM 3) :
    Collar.block 0 0 0 M = dropᵀ * M * drop := by
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : CV 4) = v
  rw [← mulVec_mulVec, ← mulVec_mulVec, drop_mul]
  conv => lhs; rw [← Collar.put_tail v, Collar.block_mulVec]
  rw [zero_mul, zero_dotProduct, add_zero, smul_zero, zero_add]
  generalize M *ᵥ Collar.tail v = u
  funext j
  cases j using Fin.cases <;> simp [drop, mulVec, dotProduct, Pi.single_apply, Collar.put_succ]

private theorem jac_wall [Dia.API] {p : cyl} (hp : Dia.wallScale p ≠ 0) :
    cx (jacmat y (cylMap p)) * cx (Collar.frame 0 p.2.1) =
    (Dia.wallScale p : ℂ)⁻¹ • (cx (Dia.wallLor p) * drop) := by
  have hf := lin_im.clm.hasFDerivAt.comp (cylMap p)
    ((Dia.contDiffAt_dcoord hp).differentiableAt (by simp)).hasFDerivAt
  have h (u) : fderiv ℝ y (cylMap p) u = imQ (fderiv ℝ Dia.dcoord (cylMap p) u) :=
    congrArg (· u) hf.fderiv
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← cv_single]
  generalize (Pi.single i 1 : V 4) = u
  rw [← mulVec_mulVec, cx_mulVec, cx_mulVec, jacmat_mulVec, h, ← jacmat_mulVec,
    Dia.jac_dcoord hp, smul_mulVec, lin_im.map_smul, smul_mulVec,
    ← mulVec_mulVec, drop_mul, show Collar.tail (cv u) = cv (Collar.tail u) from rfl, cx_mulVec]
  have he := Dia.collarLor_wall hp (u 0) (Collar.tail u)
  rw [Dia.collarLor, pt_wall p, show tx _ _ = u from Collar.put_tail u] at he
  rw [mulVec_mulVec, he, imQ_packQ, ← Complex.ofReal_inv]
  exact funext fun _ => Complex.ofReal_mul ..

private theorem shape_eq (a : GravOsc) (x : V 4) :
    shape a x =
      ((8 : ℂ) / 3 / Dia.dscale x) •
        ((cx (jacmat y x))ᵀ * wallPol a (y x) * cx (jacmat y x)) :=
  rfl

theorem shape_wall [SchAPI] [OscAPI] [Dia.API] {a : GravOsc} (ha : Rapid a)
    {p : cyl} (hp : Dia.wallScale p ≠ 0) :
    let J := cx (Collar.frame 0 p.2.1)
    Jᵀ * shape a (cylMap p) * J = Collar.block 0 0 0 (corner a p) := by
  dsimp only
  rw [shape_eq, drop_form, corner_plane ha hp, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc _ _ (cx _),
    jac_wall hp]
  simp only [transpose_smul, transpose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]
  congr 1
  rw [Dia.wallScale, div_eq_mul_inv (8 / 3 : ℂ), div_eq_mul_inv (8 / 3 : ℂ), ← inv_pow]
  ring

/-! ### Lie differentiation -/

theorem rapid_generate [SchAPI] {a : GravOsc} (ha : Rapid a) (v : V 3) :
    Rapid (generate v a) := by
  have h : (fun z => ((tang z ⬝ᵥ v : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp (PhaseMul.temp_pairing qua_tang.temp v)
  have hi : (fun _ : V 4 => I).HasTemperateGrowth := by fun_prop
  exact (cRapOp_temp (hi.mul h)).rapid ha

private theorem y_cd [Dia.API] {x} (hx : Dia.dscale x ≠ 0) : ContDiffAt ℝ ∞ y x :=
  lin_im.contDiff.comp_contDiffAt x (Dia.contDiffAt_dcoord hx)

theorem contDiffAt_shape [SchAPI] [Dia.API] {a : GravOsc} (ha : Rapid a)
    {x : V 4} (hx : Dia.dscale x ≠ 0) : ContDiffAt ℝ ∞ (shape a) x := by
  have hJ := cx_lin.contDiff.comp_contDiffAt x ((y_cd hx).jacmat (r := ∞) (by simp))
  have hS := ((Complex.ofRealCLM.contDiff.comp Dia.contDiff_dscale).contDiffAt (x := x)).inv
    (Complex.ofReal_ne_zero.mpr hx)
  have hY := (smooth_wallPol ha).comp_contDiffAt x (y_cd hx)
  have hJT := lin_transpose.contDiff.comp_contDiffAt x hJ
  have h₁ := bil_matmul.contDiff.comp_contDiffAt x (hJT.prodMk hY)
  simp only [funext (shape_eq a), div_eq_mul_inv (8/3 : ℂ)]
  exact ((contDiffAt_const (c := (8/3 : ℂ))).mul hS).smul
    (bil_matmul.contDiff.comp_contDiffAt x (h₁.prodMk hJ))

private theorem post_lin {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    {L : E → F} (h : Lin L) {x : V 4} {f : V 4 → E} (hf : DifferentiableAt ℝ f x) (u) :
    fderiv ℝ (fun y => L (f y)) x u = L (fderiv ℝ f x u) :=
  congrArg (· u) (h.clm.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

open Ext.EE in
private theorem lie_eq {x} {X : V 4 → V 4} (hX : DifferentiableAt ℝ X x)
    {S : V 4 → CM 4} (hS : DifferentiableAt ℝ S x) :
    Spot.lieCov (fun z => cv (X z)) S x =
      let K := cx (jacmat X x)
      fderiv ℝ S x (X x) + Kᵀ * S x + S x * K := by
  ext i j : 2
  have he : Lin (fun m : CM 4 => m i j) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hd (i j) : Spot.dv (fun z => cv (X z)) x i j = cx (jacmat X x) j i := by
    have hc : Lin (fun v : V 4 => cv v j) :=
      ⟨fun _ _ => Complex.ofReal_add .., fun _ _ => Complex.ofReal_mul ..⟩
    rw [Spot.dv, Cal.D_real]
    exact post_lin hc hX _
  simp only [Spot.lieCov, lieCov, of_apply, hd, Matrix.add_apply, Matrix.mul_apply]

  have heq := post_lin he hS (X x)
  rw [← heq, Cal.fderiv_eq_sum_D, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [mul_comm (S x i a)]
  rfl

-- Lie preservation of the differential of `y`.

private theorem advect [Dia.API] {x} (hx : Dia.dscale x ≠ 0)
    {X : V 4 → V 4} (hX : DifferentiableAt ℝ X x)
    {v : V 3} (hv : ∀ᶠ z in 𝓝 x, jacmat y z *ᵥ X z = v) :
    fderiv ℝ (jacmat y) x (X x) = -(jacmat y x * jacmat X x) := by
  have h := y_cd hx
  have hJ := (h.jacmat (r := ∞) (by simp)).differentiableAt (by simp)
  have hD := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he : (fun z => fderiv ℝ y z (X z)) =ᶠ[𝓝 x] fun _ => v := by
    simpa only [jacmat_mulVec] using! hv
  have hf := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply hD hX, fderiv_fun_const] at hf
  apply Matrix.ext_of_mulVec_single
  intro i
  generalize (Pi.single i 1 : V 4) = w
  rw [neg_mulVec, ← mulVec_mulVec, jacmat_mulVec, jacmat_mulVec]
  have hm := post_lin (bil_mulVec.left w) hJ (X x)
  simp only [jacmat_mulVec] at hm
  rw [← hm, fderiv_clm_apply hD (differentiableAt_const w), fderiv_fun_const]

  change (fderiv ℝ y x) 0 + fderiv ℝ (fderiv ℝ y) x (X x) w = _
  rw [map_zero, zero_add, h.isSymmSndFDerivAt (by simp) (X x) w]
  exact eq_neg_of_add_eq_zero_right (congrArg (· w) hf)

private theorem deriv_x {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : V 4} {f : V 4 → E} (hf : ContDiffAt ℝ ∞ f x) (u : V 4) :
    HasDerivAt (fun t : ℝ => f (x + t • u)) (fderiv ℝ f x u) 0 :=
  HasFDerivAt.comp_hasDerivAt (l := f) _ (by
    simpa only [zero_smul, add_zero] using (hf.differentiableAt (by simp)).hasFDerivAt)
    (deriv_line ..)

variable [SchAPI] [Dia.API]

private theorem deriv_wallPol {a : GravOsc} (ha : Rapid a)
    {x : V 4} (hx : Dia.dscale x ≠ 0)
    {u : V 4} {v : V 3} (hv : jacmat y x *ᵥ u = v) :
    HasDerivAt (fun t : ℝ => wallPol a (y (x + t • u)))
      (wallPol (generate v a) (y x)) 0 := by
  have hd := ((smooth_wallPol ha).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    (deriv_x (y_cd hx) u)
  rw [← jacmat_mulVec y, hv, zero_smul, add_zero, fderiv_wallPol ha] at hd
  exact hd

omit [SchAPI] in
private theorem deriv_pref {x} (hx : Dia.dscale x ≠ 0) {u : V 4} {r : ℝ}
    (hr : fderiv ℝ Dia.dscale x u = r * Dia.dscale x) :
    HasDerivAt (fun t : ℝ => (8 : ℂ) / 3 / Dia.dscale (x + t • u))
      (-(r : ℂ) * (8 / 3 / Dia.dscale x)) 0 := by
  have hn := Complex.ofReal_ne_zero.mpr hx
  convert! (hasDerivAt_const _ ((8 : ℂ) / 3)).div
    ((deriv_x Dia.contDiff_dscale.contDiffAt u).ofReal_comp)
    (by simpa only [zero_smul, add_zero]) using 1
  simp only [zero_smul, add_zero, hr, Complex.ofReal_mul]
  field_simp
  ring

theorem lie_shape {a : GravOsc} (ha : Rapid a)
    {x : V 4} (hx : Dia.dscale x ≠ 0)
    {X : V 4 → V 4} (hX : DifferentiableAt ℝ X x)
    {r : ℝ} (hr : fderiv ℝ Dia.dscale x (X x) = r * Dia.dscale x)
    {v : V 3} (hv : ∀ᶠ z in 𝓝 x, jacmat y z *ᵥ X z = v) :
    Ext.EE.Spot.lieCov (fun z => cv (X z)) (shape a) x +
      (r : ℂ) • shape a x = shape (generate v a) x := by
  -- Differentiate each factor of `shape`: Jacobian, wall transform,
  -- and scalar. The Jacobian terms cancel the index terms of the
  -- Lie derivative. Differentiating the wall transform inserts the
  -- multiplier. The scalar derivative cancels `r`.
  have hS := contDiffAt_shape ha hx
  have hJ := deriv_lin cx_lin (deriv_x ((y_cd hx).jacmat (r := ∞) (by simp)) (X x))
  rw [advect hx hX hv, cx_lin.map_neg, cx_mul] at hJ

  have hU := deriv_bil bil_matmul
    (deriv_lin lin_transpose hJ) (deriv_wallPol ha hx hv.self_of_nhds)
  have hd := (deriv_x hS (X x)).unique
    ((deriv_pref hx hr).smul (deriv_bil bil_matmul hU hJ))
  rw [lie_eq hX (hS.differentiableAt (by simp)), hd, shape_eq, shape_eq]
  simp only [zero_smul, add_zero, transpose_neg, transpose_mul, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, neg_mul, neg_smul,
    smul_smul, smul_add, smul_neg]
  abel

end Proof
end

open ADS.Tree

theorem makeAPI [SchAPI] [OscAPI] [Dia.API] : API where
  arg_spin := Proof.arg_spin
  det_den := Proof.det_den
  det_den_ne := Proof.det_den_ne
  cayley_unitary := Proof.cayley_unitary
  det_den_coord := Proof.det_den_coord
  cayley_coord := Proof.cayley_coord
  dual_lor := Proof.dual_lor
  gauss_beam := Proof.gauss_beam
  gauss_pol := Proof.gauss_pol
  scalar_disk := Proof.scalar_disk
  plane := Proof.plane
  corner_plane := Proof.corner_plane
  shape_wall := Proof.shape_wall
  rapid_generate := Proof.rapid_generate
  contDiffAt_shape := Proof.contDiffAt_shape
  lie_shape := Proof.lie_shape

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Diamond.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Diamond
