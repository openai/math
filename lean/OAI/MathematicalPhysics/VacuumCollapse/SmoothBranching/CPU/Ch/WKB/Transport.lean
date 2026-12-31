module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.LC.WaveTransportAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Local transport calculation for the wave equation

This is the WKB calculation for Ch4.2, before cutoffs. We construct
positive-branch propagators in displacement coordinates on a short-step
ray sheet. See also the sign conventions in `WaveTransport`.

* `Sail` is the local condition for the sheet. For any matrix amplitude
  the wave operator demodulated equals the same operator plus a ray
  transport term (`res_sheet`). We express the latter in leading-transport
  coordinates using `stamp`.
* `part` and `series` are respectively the successive amplitudes and their
  partial sum (arguments include launch time s, launch momentum k —
  not normalized — and spacetime output point z). Besides ordinary
  signed propagation we use the `imp` flag to prepare a velocity impulse.
* `res_series` leaves wave error from only the last term.
* `series_seam` likewise for the impulse seam (combining with the negative
  branch). This direct construction using oscillatory columns implements
  the same root-gap division as microlocal diagonalization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.WKB

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar WJ WJ.LC _root_.Filter
open Micro (cis)
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

local notation "MC" => Matrix I I ℂ
local notation "MR" => Matrix I I ℝ
local notation "C" => V 4 → LC I ℝ
local notation "ⅈ" => Complex.I

/-! ## Matrix residual -/

/-- Wave operator applied columnwise. -/
@[expose] public def res (l : C) (A : V 4 → MC) (z : V 4) : MC :=
  -(boxJet (l z).a (hess A z) +
    ((∑ i, (l z).toComplex.b i * pd i A z) + (l z).toComplex.c * A z))

variable {z : V 4}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {A : V 4 → E}

lemma d2 (h : ContDiffAt ℝ 2 A z) : DifferentiableAt ℝ A z :=
  h.differentiableAt (by decide)

lemma dp (h : ContDiffAt ℝ 2 A z) (i : Fin 4) : DifferentiableAt ℝ (pd i A) z :=
  (h.pd (m := 1) i le_rfl).differentiableAt (by decide)

lemma hess_clm (B : E →L[ℝ] F) (h : ContDiffAt ℝ 2 A z) (i j : Fin 4) :
    hess (fun y => B (A y)) z i j = B (hess A z i j) := by
  have hj : pd j (fun y => B (A y)) =ᶠ[𝓝 z] fun y => B (pd j A y) :=
    (h.eventually (by decide)).mono fun _ h => pd_clm_comp B (d2 h)
  exact ((hj.pd i).eq_of_nhds).trans (pd_clm_comp B (dp h j))

lemma hess_add {A' : V 4 → E} (h : ContDiffAt ℝ 2 A z) (h' : ContDiffAt ℝ 2 A' z)
    (i j : Fin 4) :
    hess (fun y => A y + A' y) z i j = hess A z i j + hess A' z i j := by
  have hj : pd j (fun y => A y + A' y) =ᶠ[𝓝 z] fun y => pd j A y + pd j A' y :=
    ((h.eventually (by decide)).and (h'.eventually (by decide))).mono
      fun _ h => pd_fun_add (d2 h.1) (d2 h.2)
  exact (hj.pd i).eq_of_nhds.trans (pd_fun_add (dp h j) (dp h' j))

end

variable {A B : V 4 → Matrix I I ℂ}

public lemma res_mulVec (l : C) (h : ContDiffAt ℝ 2 A z) (v : I → ℂ) :
    (l z).toComplex.resid (j2 (fun y => A y *ᵥ v) z) = res l A z *ᵥ v := by
  let M : MC →L[ℝ] (I → ℂ) := LinearMap.toContinuousLinearMap
    ⟨⟨fun a => a *ᵥ v, fun _ _ => Matrix.add_mulVec ..⟩, fun _ _ => Matrix.smul_mulVec ..⟩
  have h1 (i) : grad (fun y => A y *ᵥ v) z i = pd i A z *ᵥ v :=
    pd_clm_comp M (d2 h)
  have h2 (i j) : hess (fun y => A y *ᵥ v) z i j = hess A z i j *ᵥ v :=
    hess_clm M h i j
  simp only [resid, j2, j1, lower, boxJet, h2, h1, Matrix.mulVec_mulVec, res, Matrix.neg_mulVec,
    Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]
  rfl

public lemma res_add (l : C) (h : ContDiffAt ℝ 2 A z) (h' : ContDiffAt ℝ 2 B z) :
    res l (fun y => A y + B y) z = res l A z + res l B z := by
  simp only [res, boxJet, hess_add h h', pd_fun_add (d2 h) (d2 h'), mul_add, smul_add,
    Finset.sum_add_distrib]
  abel

public lemma res_congr {l m : C} (e : l z = m z) (f : A =ᶠ[𝓝 z] B) :
    res l A z = res m B z := by
  simp only [res, hess_congr f, (f.pd _).eq_of_nhds, f.eq_of_nhds, e]

/-! ## Differentiating the oscillation -/

variable {S : V 4 → ℝ}

public lemma d_cis (x : ℝ) : HasDerivAt cis (cis x * ⅈ) x := by
  have h : HasDerivAt Complex.ofReal 1 x :=
    (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt
  simpa only [cis, mul_one] using! (h.const_mul ⅈ).cexp

public lemma cd_cis {n : ℕ∞ω} : ContDiff ℝ n cis :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

public lemma pd_cis (hs : DifferentiableAt ℝ S z) (ha : DifferentiableAt ℝ A z)
    (i : Fin 4) :
    pd i (fun y => cis (S y) • A y) z =
      cis (S z) • (pd i A z + ⅈ • pd i S z • A z) := by
  have h := d_cis (S z)
  have h1 := pd_comp (i := i) h.differentiableAt hs
  rw [h.hasFDerivAt.fderiv] at h1
  change pd i (cis ∘ S) z = (pd i S z) • (cis _ * ⅈ) at h1
  refine (pd_bilinear (ContinuousLinearMap.lsmul ℝ ℂ) (h.differentiableAt.comp z hs) ha).trans ?_
  rw [h1]
  simp only [Function.comp_apply, ContinuousLinearMap.lsmul_apply, smul_assoc,
    mul_smul, smul_add, smul_comm (pd i S z)]
  exact add_comm ..

lemma pd_i (ha : DifferentiableAt ℝ A z) (i : Fin 4) :
    pd i (fun y => ⅈ • A y) z = ⅈ • pd i A z :=
  pd_clm_comp (ContinuousLinearMap.lsmul ℝ ℂ ⅈ) ha

lemma hess_cis (hs : ContDiffAt ℝ 2 S z) (ha : ContDiffAt ℝ 2 A z) (i j : Fin 4) :
    hess (fun y => cis (S y) • A y) z i j =
      cis (S z) •
      (hess A z i j + ⅈ • (hess S z i j • A z +
        pd j S z • pd i A z + pd i S z • pd j A z) -
        pd i S z • pd j S z • A z) := by
  have e := ((hs.eventually (by decide)).and (ha.eventually (by decide))).mono
    fun y h => pd_cis (d2 h.1) (d2 h.2) j
  have h := (dp hs j).fun_smul (d2 ha)
  have h' := h.fun_const_smul ⅈ
  unfold hess
  rw [(Filter.EventuallyEq.pd e i).eq_of_nhds, pd_cis (d2 hs) ((dp ha j).fun_add h'),
    pd_fun_add (dp ha j) h', pd_i h, pd_fun_smul (dp hs j) (d2 ha), smul_add (pd i S z),
    smul_comm (pd i S z) ⅈ, smul_add ⅈ ((pd i S z) • pd j A z), smul_smul ⅈ ⅈ,
    Complex.I_mul_I, neg_one_smul, ← add_assoc, add_assoc (pd i _ z), ← smul_add, sub_eq_add_neg]

lemma box_cis {g : Mat 4 4} (symm : g.IsSymm) (hs : ContDiffAt ℝ 2 S z)
    (ha : ContDiffAt ℝ 2 A z) (null : grad S z ⬝ᵥ (g *ᵥ grad S z) = 0) :
    boxJet g (hess (fun y => cis (S y) • A y) z) =
      cis (S z) • (boxJet g (hess A z) +
        ⅈ • (boxJet g (hess S z) • A z +
          (2 : ℝ) • fderiv ℝ A z (g *ᵥ grad S z))) := by
  have dx : ∑ i, ∑ j, g i j • pd j S z • pd i A z = fderiv ℝ A z (g *ᵥ grad S z) := by
    simp only [fderiv_apply_eq_sum_pd, Matrix.mulVec, dotProduct, grad, Finset.sum_smul, mul_smul]
  have dy : ∑ i, ∑ j, g i j • pd i S z • pd j A z = fderiv ℝ A z (g *ᵥ grad S z) := by
    rw [Finset.sum_comm, ← dx]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [symm.apply i j]
  have n : ∑ i, ∑ j, g i j • pd i S z • pd j S z • A z = 0 := by
    conv_rhs => rw [← zero_smul ℝ (A z), ← null]
    simp only [Matrix.mulVec, dotProduct, grad, Finset.mul_sum, Finset.sum_smul, mul_smul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm ..
  simp only [boxJet, hess_cis hs ha, smul_comm _ (cis (S z)), ← Finset.smul_sum]
  apply congrArg (cis (S z) • ·)
  simp only [smul_sub, Finset.sum_sub_distrib, n, sub_zero, smul_add, smul_comm _ ⅈ,
    Finset.sum_add_distrib, ← Finset.smul_sum, dx, dy]
  simp only [Finset.sum_smul, smul_assoc, two_smul ℝ, smul_add, add_assoc]

variable [DecidableEq I] {l : V 4 → LC I ℝ}

def mix (l : C) (S : V 4 → ℝ) (z : V 4) : MC :=
  boxJet (l z).a (hess S z) • (1 : MC) + ∑ i, pd i S z • (l z).toComplex.b i

lemma res_cis (symm : (l z).a.IsSymm) (hs : ContDiffAt ℝ 2 S z)
    (ha : ContDiffAt ℝ 2 A z) (null : grad S z ⬝ᵥ ((l z).a *ᵥ grad S z) = 0) :
    res l (fun y => cis (S y) • A y) z =
      cis (S z) • (res l A z -
        ⅈ • (mix l S z * A z + (2 : ℝ) • fderiv ℝ A z ((l z).a *ᵥ grad S z))) := by
  simp only [res, box_cis symm hs ha null, pd_cis (d2 hs) (d2 ha), mul_smul_comm,
    ← Finset.smul_sum, ← smul_add, ← smul_neg]
  apply congrArg (cis (S z) • ·)
  simp only [mix, mul_add, Finset.sum_add_distrib, mul_smul_comm,
    add_mul, Finset.sum_mul, smul_mul_assoc, one_mul, ← Finset.smul_sum, smul_add]
  abel

/-! ## The half-density factor

We derive the divergence formula by differentiating the Eulerian
advection equation for the label map.
-/

section

lemma advect {P v : V 4 → V 4} {b : V 4} (hp : ContDiffAt ℝ 2 P z)
    (hv : DifferentiableAt ℝ v z) (h : ∀ᶠ y in 𝓝 z, jacmat P y *ᵥ v y = b) :
    fderiv ℝ (jacmat P) z (v z) = -(jacmat P z * jacmat v z) := by
  have dj := (hp.jacmat (r := 1) le_rfl).differentiableAt (by decide)
  ext i j
  have hpj := (Filter.EventuallyEq.pd h j).eq_of_nhds
  rw [pd_matrix_mulVec dj hv, pd_const, add_eq_zero_iff_eq_neg] at hpj
  change _ = (-(jacmat P z *ᵥ pd j v z)) i
  rw [← hpj, fderiv_apply_eq_sum_pd, Matrix.sum_apply]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm,
    ← pd_matrix_elem dj, ← pd_matrix_elem dj]
  simp only [jacmat_apply, pd_apply (dp hp _)]
  rw [pd_comm hp]

@[expose] public def jac (Y : V 4 → V 3) (z : V 4) : ℝ :=
  (jacmat (fun x => Y (tx (z 0) x)) (sp z)).det

lemma jac_full {Y : V 4 → V 3} (h : DifferentiableAt ℝ Y z) :
    (jacmat (fun y => tx (y 0) (Y y)) z).det = jac Y z := by
  rw [Matrix.det_succ_row_zero]
  have d : DifferentiableAt ℝ (fun y => y 0) z := differentiableAt_apply _ _
  simp only [jacmat_apply, pd_tx d h, tx_zero, pd_proj,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, jac]
  congr 1
  ext i j
  have h' : DifferentiableAt ℝ Y (tx (z 0) (sp z)) := by simpa using h
  rw [Matrix.submatrix_apply, jacmat_apply, jacmat_apply, pd_tx d h,
    pd_tx_right h']
  simp

variable {t : ℝ}

/-- Logarithmic derivative of the square root of a positive factor. -/
lemma sqrt_rate {u : ℝ → ℝ} {d : ℝ} (h : HasDerivAt u (d * u t) t) (p : 0 < u t) :
    HasDerivAt (fun x => √(u x)) (d / 2 * √(u t)) t := by
  refine (h.sqrt p.ne').congr_deriv ?_
  field_simp
  rw [Real.sq_sqrt p.le]

lemma abs_rate {u : ℝ → ℝ} {d : ℝ} (h : HasDerivAt u (d * u t) t) (p : u t ≠ 0) :
    HasDerivAt (fun x => |u x|) (d * |u t|) t := by
  rcases lt_or_gt_of_ne p with n|n
  · rw [abs_of_neg n, mul_neg]
    exact h.neg.congr_of_eventuallyEq ((h.continuousAt.eventually_lt continuousAt_const n).mono
      fun _ n => abs_of_neg n)
  · rw [abs_of_pos n]
    exact h.congr_of_eventuallyEq ((continuousAt_const.eventually_lt h.continuousAt n).mono
      fun _ n => abs_of_pos n)

lemma density {x : ℝ → V 4} {Y : V 4 → V 3} {v : V 4 → V 4}
    (hy : ContDiffAt ℝ 2 Y (x t)) (hv : DifferentiableAt ℝ v (x t))
    (hx : HasDerivAt x (v (x t)) t) (n : jac Y (x t) ≠ 0)
    (h : ∀ᶠ z in 𝓝 (x t), fderiv ℝ (fun y => tx (y 0) (Y y)) z (v z) = tx 1 0) :
    HasDerivAt (fun u => √|jac Y (x u)|)
      (-(jacmat v (x t)).trace / 2 * √|jac Y (x t)|) t := by
  let P : V 4 → V 4 := fun y => tx (y 0) (Y y)
  have hp : ContDiffAt ℝ 2 P (x t) := ((contDiff_apply _ _ _).contDiffAt).tx hy
  refine sqrt_rate (abs_rate ?_ n) (abs_pos.mpr n)
  have jp := hp.jacmat (r := 1) le_rfl
  have hpj := (jp.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hx
  simp only [← jacmat_mulVec] at h
  rw [advect hp hv h] at hpj
  have r := (differentiable_det _).hasFDerivAt.comp_hasDerivAt t hpj
  have eq := jac_full (d2 hy)
  rw [← eq] at n
  rw [Function.comp_apply, fderiv_det_apply_of_ne_zero n, mul_neg, ← mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr n), one_mul, Matrix.trace_neg,
    mul_comm, eq] at r
  exact r.congr_of_eventuallyEq
    ((hx.continuousAt.eventually (hy.eventually (by decide))).mono fun _ hy =>
      (jac_full (d2 hy)).symm)

end

/-! ## Divergence of the null vector -/

omit [Fintype I] [DecidableEq I] in
lemma diverge {v : V 4 → V 4} {q : V 4 → ℝ} (hs : ContDiffAt ℝ 2 S z)
    (ha : DifferentiableAt ℝ (fun y => (l y).a) z)
    (hv : DifferentiableAt ℝ v z) (hq : DifferentiableAt ℝ q z)
    (h : ∀ᶠ y in 𝓝 z, (l y).a *ᵥ grad S y = q y • v y) :
    divA l z ⬝ᵥ grad S z + boxJet (l z).a (hess S z) =
      fderiv ℝ q z (v z) + q z * (jacmat v z).trace := by
  have dg : DifferentiableAt ℝ (grad S) z :=
    differentiableAt_pi.mpr (dp hs)
  have hg : hess S z = fun i => pd i (grad S) z := hess_grad hs
  simp only [divA, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [boxJet, hg, fderiv_apply_eq_sum_pd, Matrix.trace, Matrix.diag_apply, jacmat_apply,
    Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := (Filter.EventuallyEq.pd h i).eq_of_nhds
  rw [pd_matrix_mulVec ha dg, pd_fun_smul hq hv] at e
  rw [smul_eq_mul (v z i), mul_comm (v z i)]
  exact congrFun e i

/-! ## Local ray sheets -/

@[expose] public def route (l : C) (s : ℝ) (e : Phase) (t : ℝ) : V 4 :=
  tx t (ray (met l) s e t).1

/-- Conditions at one point of a sheet generated from fixed slice
and fixed initial spatial covector. -/
public structure Sail (l : C) (s : ℝ) (k : V 3) (S : V 4 → ℝ)
    (Y : V 4 → V 3) (z : V 4) : Prop where
  cd : ContDiffAt ℝ 2 S z
  label : ContDiffAt ℝ 2 Y z
  jac_ne : jac Y z ≠ 0
  along : Along l s (Y z, k) (z 0)
  arrives : route l s (Y z, k) (z 0) = z
  grad_eq : grad S z = cov (met l) (z 0) (ray (met l) s (Y z, k) (z 0))
  reverse : ∀ᶠ u in 𝓝 (z 0), Y (route l s (Y z, k) u) = Y z

def nullVec (l : C) (S : V 4 → ℝ) (z : V 4) : V 4 :=
  (l z).a *ᵥ grad S z

def q (l : C) (S : V 4 → ℝ) (z : V 4) : ℝ :=
  nullVec l S z 0

def vel (l : C) (S : V 4 → ℝ) (z : V 4) : V 4 :=
  (q l S z)⁻¹ • nullVec l S z

variable {s : ℝ} {k : V 3} {Y : V 4 → V 3}

namespace Sail
variable (h : Sail l s k S Y z)
include h
omit [Fintype I] [DecidableEq I]

lemma regular : Regular (met l) z :=
  h.arrives ▸ h.along.lives.finish.1

lemma wav : grad S z =
    Bichar.wav (met l z) (ray (met l) s (Y z, k) (z 0)).2 := by
  rw [h.grad_eq, cov, show tx _ _ = _ from h.arrives]

lemma null : grad S z ⬝ᵥ nullVec l S z = 0 := by
  rw [nullVec, h.wav, ← inv_met h.regular.sliced]
  exact (wav_spec h.regular.sliced h.along.lives.finish.2).null

lemma q_speed : q l S z = -speed l (z 0) (ray (met l) s (Y z, k) (z 0)) := by
  rw [q, nullVec, h.grad_eq, speed, neg_neg, show tx _ _ = _ from h.arrives]

lemma q_ne : q l S z ≠ 0 := by
  rw [h.q_speed]
  exact (neg_lt_zero.mpr (speed_pos h.along.lives.finish)).ne

lemma nullVec_eq : (l z).a *ᵥ grad S z = q l S z • vel l S z :=
  (smul_inv_smul₀ h.q_ne _).symm

lemma dnull : DifferentiableAt ℝ (nullVec l S) z :=
  (d2 (a_cd2 h.regular)).matrix_mulVec (differentiableAt_pi.mpr (dp h.cd))

lemma dq : DifferentiableAt ℝ (q l S) z :=
  differentiableAt_pi.mp h.dnull 0

lemma dv : DifferentiableAt ℝ (vel l S) z :=
  (h.dq.inv h.q_ne).smul h.dnull

lemma deriv : HasDerivAt (route l s (Y z, k)) (vel l S z) (z 0) := by
  have d := h.along.lives.base_deriv
  rw [show tx _ _ = _ from h.arrives] at d
  rw [vel, nullVec, h.wav, ← inv_met h.regular.sliced,
    raise_wav h.regular.sliced h.along.lives.finish.2]
  have qa : q l S z = aff (met l z) (ray (met l) s (Y z, k) (z 0)).2 := by
    rw [q, nullVec, h.wav, ← inv_met h.regular.sliced, aff]
  rw [← qa, inv_smul_smul₀ h.q_ne]
  exact d

lemma adv :
    fderiv ℝ (fun y => tx (y 0) (Y y)) z (vel l S z) = tx 1 0 := by
  have d : DifferentiableAt ℝ (fun y => tx (y 0) (Y y)) z :=
    (differentiableAt_apply _ _).tx (d2 h.label)
  refine (d.hasFDerivAt.comp_hasDerivAt_of_eq _ h.deriv h.arrives.symm).unique ?_
  exact ((hasDerivAt_id' (z 0)).tx (hasDerivAt_const _ (Y z))).congr_of_eventuallyEq
    (h.reverse.mono fun u hu => congrArg (tx u) hu)

end Sail

@[expose] public def extend : MR →ₐ[ℝ] MC :=
  (Algebra.ofId ℝ ℂ).mapMatrix

/-- Leading displacement factor on a sheet. -/
@[expose] public def stamp (l : C) (s : ℝ) (k : V 3) (Y : V 4 → V 3) (z : V 4) : MC :=
  √|jac Y z| • extend (transport0 l s (Y z, k) (z 0))

public lemma Sail.isUnit (h : Sail l s k S Y z) : IsUnit (stamp l s k Y z) := by
  have a := h.along
  have e := a.cocycle0 (a.sub Set.left_mem_uIcc)
  rw [transport0_self a.lives.start] at e
  have p := (Real.sqrt_pos.mpr (abs_pos.mpr h.jac_ne)).ne'
  exact IsUnit.smul (Units.mk0 _ p)
    ((IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp e)).map extend)

section
variable (H : ∀ᶠ y in 𝓝 z, Sail l s k S Y y)
include H

local notation "t" => z 0
local notation "e" => (Y z, k)
local notation "x" => route l s e
local notation "v" => vel l S
local notation "d" => (divA l z ⬝ᵥ grad S z + boxJet (LC.a (l z)) (hess S z))

omit [DecidableEq I] [Fintype I] in
lemma scalar :
    let f := fun u => √|jac Y (x u)| * √(speed l s e / -q l S (x u))
    HasDerivAt f (-((2 * q l S z)⁻¹ * d) * f t) t := by
  have h := H.self_of_nhds
  let b := fderiv ℝ (q l S) z (v z)
  have dq : HasDerivAt (fun u => q l S (x u)) b t :=
    h.dq.hasFDerivAt.comp_hasDerivAt_of_eq _ h.deriv h.arrives.symm
  have dp : HasDerivAt (fun u => speed l s e / -q l S (x u))
      (-(b / q l S z) * (speed l s e / -q l S (x t))) t := by
    refine ((hasDerivAt_const t (speed l s e)).div dq.neg
      (by simpa only [Pi.neg_apply, h.arrives, neg_ne_zero] using h.q_ne)).congr_deriv ?_
    rw [Pi.neg_apply, h.arrives]
    ring
  have pp : 0 < speed l s e / -q l S (x t) := by
    rw [h.arrives, h.q_speed, neg_neg]
    exact div_pos (speed_pos h.along.lives.start) (speed_pos h.along.lives.finish)
  have dj := density («x» := x) («t» := t) (Y := Y) («v» := v)
    (by rw [h.arrives]; exact h.label) (by rw [h.arrives]; exact h.dv)
    (by rw [h.arrives]; exact h.deriv) (by rw [h.arrives]; exact h.jac_ne)
    (by rw [h.arrives]; exact H.mono fun _ h => h.adv)
  dsimp
  refine (dj.mul (sqrt_rate dp pp)).congr_deriv ?_
  rw [diverge h.cd (d2 (a_cd2 h.regular)) h.dv h.dq (H.mono fun _ h => h.nullVec_eq), h.arrives]
  unfold b
  have := h.q_ne
  field_simp
  ring

lemma generator :
    extend (fiberRate l t (ray (met l) s e t)) +
      (-((2 * q l S z)⁻¹ * d)) • (1 : MC) =
      -((2 * q l S z)⁻¹) • mix l S z := by
  have h := H.self_of_nhds
  simp only [fiberRate, ← h.grad_eq, show tx _ _ = _ from h.arrives, rate,
    map_smul, map_sub, map_sum, map_one, mix, q, nullVec]
  -- Matrix extension commutes with taking b.
  have ebb (i) : extend ((l z).b i) = (l z).toComplex.b i := rfl
  simp only [ebb, grad, neg_smul, mul_smul, add_smul, smul_add, smul_sub]
  abel

lemma stamp_deriv :
    HasDerivAt (fun u => stamp l s k Y (x u))
      ((-((2 * q l S z)⁻¹) • mix l S z) * stamp l s k Y z) t := by
  let f := fun u => √|jac Y (x u)| * √(speed l s e / -q l S (x u))
  have h := H.self_of_nhds
  have he : ∀ᶠ u in 𝓝 t, Sail l s k S Y (x u) :=
    (h.deriv.continuousAt.eventually (by rw [h.arrives]; exact H))
  have ha : ∀ᶠ u in 𝓝 t, Along l s e u :=
    (he.and h.reverse).mono fun u ⟨hu, eq⟩ => by simpa only [eq] using! hu.along
  let M : MR →L[ℝ] MC := LinearMap.toContinuousLinearMap extend.toLinearMap
  have de : HasDerivAt (fun u => extend (transportHalf l s e u))
      (extend (fiberRate l t (ray (met l) s e t) * transportHalf l s e t)) t :=
    M.hasFDerivAt.comp_hasDerivAt t (Along.deriv ha)
  have eq : ∀ᶠ u in 𝓝 t,
      stamp l s k Y (x u) = f u • extend (transportHalf l s e u) := by
    refine (he.and h.reverse).mono fun u ⟨hu, eq⟩ => ?_
    dsimp only [f]
    rw [stamp, hu.q_speed, eq, neg_neg, transport0, map_smul, mul_smul]
    rfl
  have eq' := eq.self_of_nhds
  rw [h.arrives] at eq'
  rw [eq', ← generator H, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, smul_smul,
    ← map_mul]
  exact ((scalar H).smul de).congr_of_eventuallyEq eq

omit H in
lemma mul_deriv {D R : ℝ → MC} {D' R' : MC}
    (hd : HasDerivAt D D' t) (hr : HasDerivAt R R' t) :
    HasDerivAt (fun u => D u * R u) (D' * R t + D t * R') t := by
  let m : MC →L[ℝ] MC →L[ℝ] MC :=
    bundle₂ (· * ·) add_mul (fun _ _ _ => smul_mul_assoc ..) mul_add (fun _ _ _ => mul_smul_comm ..)
  rw [add_comm]
  exact ContinuousLinearMap.hasDerivAt_of_bilinear (B := m) (fun _ => hd) (fun _ => hr)

/-- Oscillatory transport identity on a local ray sheet. Once the
leading displacement transport is factored out, the order-one term
is differentiation in ray time with multiplier 2i times the speed. -/
public lemma res_sheet (ha : ContDiffAt ℝ 2 A z) {R : ℝ → MC} {R' : MC}
    (ha_eq : ∀ᶠ u in 𝓝 t, A (x u) = stamp l s k Y (x u) * R u)
    (hr : HasDerivAt R R' t) :
    res l (fun y => cis (S y) • A y) z =
      cis (S z) • (res l A z + ⅈ • (2 * speed l t (ray (met l) s e t)) •
        (stamp l s k Y z * R')) := by
  have h := H.self_of_nhds
  have df := ((d2 ha).hasFDerivAt.comp_hasDerivAt_of_eq t h.deriv h.arrives.symm).unique
    ((mul_deriv (stamp_deriv H) hr).congr_of_eventuallyEq ha_eq)
  have a := ha_eq.self_of_nhds
  rw [h.arrives] at a df
  rw [mul_assoc, ← a, smul_mul_assoc, neg_smul] at df
  have symm : (l z).a.IsSymm := by
    rw [← inv_met h.regular.sliced]
    exact h.regular.sliced.isSymm.inv
  rw [res_cis symm h.cd ha h.null, h.nullVec_eq, map_smul, df, smul_smul, smul_add (2 * q l S z),
    smul_neg, smul_inv_smul₀ (mul_ne_zero (by norm_num) h.q_ne), ← add_assoc,
    add_neg_cancel, zero_add, h.q_speed, mul_neg, neg_smul, smul_neg, sub_neg_eq_add]

end

/-! ## WKB recursion

We define all the formulas without hypotheses on the ray map.
The label is totalized by choice; it will be used where it is
uniquely defined on a neighborhood. Even unconditionally we
retain exact homogeneity.
-/

@[expose] public section

open scoped ComplexConjugate

def seed (l : C) (s : ℝ) (k : V 3) (z : V 4) : V 3 :=
  Classical.epsilon (fun y => route l s (y, k) (z 0) = z)

/-- Sheet phase. -/
def phi (l : C) (s : ℝ) (k : V 3) (z : V 4) : ℝ :=
  seed l s k z ⬝ᵥ k

def tag (l : C) (s : ℝ) (k : V 3) : V 4 → MC :=
  stamp l s k (seed l s k)

/-- Inverse of the transport multiplier. -/
def fee (l : C) (s : ℝ) (e : Phase) : ℂ :=
  (ⅈ * ↑(2 * speed l s e))⁻¹

/-- Entrywise conjugation (not transpose-conjugation). -/
def bar : MC →ₐ[ℝ] MC :=
  Complex.conjAe.toAlgHom.mapMatrix

def jump (s : ℝ) (a : V 3 → V 4 → MC) (e : Phase) : MC :=
  pd 0 (a e.2) (tx s e.1) + bar (pd 0 (a (-e.2)) (tx s e.1))

section
variable (l : V 4 → LC I ℝ) (s : ℝ) (imp : Bool)

/-- Initial value for the leading term. -/
def initial (e : Phase) : MC :=
  if imp then fee l s e • 1 else 1

/-- Initial value from previous amplitude family `a`. -/
def correct (a : V 3 → V 4 → MC) (e : Phase) : MC :=
  if imp then -(fee l s e • jump s a e) else 0

def load (a : V 3 → V 4 → MC) (e : Phase) (t : ℝ) : MC :=
  let z := route l s e t
  fee l t (ray (met l) s e t) • ((tag l s e.2 z)⁻¹ * res l (a e.2) z)

/-- Amplitude increments, recursively cancelling the wave and seam errors. -/
def part : ℕ → V 3 → V 4 → MC
  | 0 => fun k z => tag l s k z * initial l s imp (seed l s k z, k)
  | j+1 => fun k z =>
      let e := (seed l s k z, k)
      tag l s k z * (correct l s imp (part j) e - ∫ t in s..z 0, load l s (part j) e t)

/-- Partial amplitude. -/
def series (n : ℕ) (k : V 3) (z : V 4) : MC :=
  ∑ j ∈ Finset.range (n+1), part l s imp j k z

end

end

attribute [irreducible] seed phi tag part series load

section
variable {r : ℝ} {e : Phase} {t : ℝ}

section
omit [Fintype I] [DecidableEq I]

lemma route_rescale (hp : 0 < r) :
    route l s (rescale r e) t = route l s e t := by
  rw [route, ray_rescale hp]; rfl

public lemma seed_smul (hp : 0 < r) : seed l s (r • k) = seed l s k := by
  funext z
  have hr (y : V 3) : route l s (y, r • k) (z 0) = route l s (y, k) (z 0) :=
    route_rescale (e := (y, k)) hp
  simp only [seed, hr]

public lemma phi_smul (hp : 0 < r) : phi l s (r • k) z = r * phi l s k z := by
  rw [phi, seed_smul hp, dotProduct_smul, smul_eq_mul, phi]

public lemma fee_rescale (hp : 0 < r) :
    fee l s (rescale r e) = r⁻¹ • fee l s e := by
  rw [fee, speed_rescale hp, mul_left_comm 2, Complex.ofReal_mul, mul_left_comm ⅈ,
    mul_inv, Complex.real_smul, Complex.ofReal_inv, fee]

end

public lemma tag_smul (hp : 0 < r) : tag l s (r • k) = tag l s k := by
  funext z
  rw [tag, tag, seed_smul hp, stamp, stamp,
    ← transport0_rescale (e := (seed l s k z, k)) hp]
  rfl

omit [DecidableEq I] in
public lemma res_real_smul (c : ℝ) : res l (c • A) z = c • res l A z := by
  have hp (j : Fin 4) : pd j (c • A) = c • pd j A :=
    funext fun _ => pd_const_smul c
  simp only [res, boxJet, hess, hp, pd_const_smul, Pi.smul_apply,
    mul_smul_comm, smul_comm _ c, smul_neg, smul_add, Finset.smul_sum]

variable {a : V 3 → V 4 → Matrix I I ℂ} {w : ℝ} {imp : Bool}

lemma jump_rescale (ha : ∀ k, a (r • k) = w • a k) :
    jump s a (rescale r e) = w • jump s a e := by
  simp only [jump, rescale_snd, ha, rescale_fst, pd_const_smul, ← smul_neg, map_smul, smul_add]

lemma correct_rescale (ha : ∀ k, a (r • k) = w • a k) (hp : 0 < r) :
    correct l s imp a (rescale r e) = (r⁻¹ * w) • correct l s imp a e := by
  rw [correct, correct, fee_rescale hp, jump_rescale ha]
  split
  · rw [smul_assoc, smul_comm _ w, mul_smul, smul_neg, smul_neg]
  · rw [smul_zero]

public lemma load_rescale (ha : ∀ k, a (r • k) = w • a k) (hp : 0 < r) :
    load l s a (rescale r e) t = (r⁻¹ * w) • load l s a e t := by
  simp only [load, route_rescale hp, ray_rescale hp, fee_rescale hp, rescale_snd,
    tag_smul hp, ha, res_real_smul, mul_smul_comm]
  rw [smul_assoc, smul_comm _ w, mul_smul]

/-- Exact homogeneity. -/
public lemma part_smul (hp : 0 < r) (j : ℕ) (k : V 3) :
    part l s imp j (r • k) =
      (r⁻¹ ^ j * (if imp then r⁻¹ else 1)) • part l s imp j k := by
  induction j generalizing k with
  | zero =>
    funext z
    simp only [Pi.smul_apply, part, seed_smul hp, tag_smul hp, pow_zero, one_mul]
    rw [← mul_smul_comm]
    apply congrArg
    rw [initial, initial]
    split
    · rw [show (_, r • k) = rescale r (seed l s k z, k) from rfl, fee_rescale hp, smul_assoc]
    · rw [one_smul]
  | succ j ih =>
    funext z
    simp only [Pi.smul_apply, part, seed_smul hp, tag_smul hp]
    rw [show (_, r • k) = rescale r (seed l s k z, k) from rfl]
    simp only [correct_rescale ih hp, load_rescale ih hp, intervalIntegral.integral_smul]
    rw [← smul_sub, mul_smul_comm, pow_succ', mul_assoc]

end

/-! ## PDE residual -/

open _root_.Set
open scoped ComplexConjugate

public abbrev Sheet (l : C) (s : ℝ) (k : V 3) : V 4 → Prop :=
  Sail l s k (phi l s k) (seed l s k)

variable {n : ℕ} {imp : Bool}

public lemma series_zero : series l s imp 0 k = part l s imp 0 k := by
  funext z; simp [series]

public lemma series_succ (n : ℕ) :
    series l s imp (n+1) k z = series l s imp n k z + part l s imp (n+1) k z :=
  by rw [series, series, Finset.sum_range_succ]

lemma ftc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {t : ℝ} (hf : ∀ u ∈ uIcc s t, ∀ᶠ v in 𝓝 u, ContinuousAt f v) :
    HasDerivAt (fun u => ∫ v in s..u, f v) (f t) t := by
  have c : ContinuousOn f (uIcc s t) := fun u hu => (hf u hu).self_of_nhds.continuousWithinAt
  have d := hf t right_mem_uIcc
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable ..)
    (ContinuousAt.stronglyMeasurableAtFilter (f := f) isOpen_interior
      (fun _ hv => interior_subset (s := {v | ContinuousAt f v}) hv)
      _ (mem_interior_iff_mem_nhds.mpr d))
    d.self_of_nhds

section
variable (H : ∀ᶠ y in 𝓝 z, Sheet l s k y)
include H

local notation "e" => (seed l s k z, k)
local notation "ψ" => phi l s k
local notation "P" => part l s imp

lemma res_initial (h : ContDiffAt ℝ 2 (P 0 k) z) :
    res l (fun y => cis (ψ y) • P 0 k y) z = cis (ψ z) • res l (P 0 k) z := by
  rw [res_sheet H h _ (hasDerivAt_const (z 0) (initial l s imp e)), mul_zero,
    smul_zero, smul_zero, add_zero]
  filter_upwards [H.self_of_nhds.reverse] with u hu
  simp only [part, hu, tag]

lemma res_next (h : ContDiffAt ℝ 2 (P (n+1) k) z)
    (hc : ∀ u ∈ uIcc s (z 0), ∀ᶠ v in 𝓝 u, ContinuousAt (load l s (P n) e) v) :
    res l (fun y => cis (ψ y) • P (n+1) k y) z =
      cis (ψ z) • (res l (P (n+1) k) z - res l (P n k) z) := by
  have q := H.self_of_nhds
  rw [res_sheet H h _ ((ftc hc).const_sub (correct l s imp (P n) e))]
  · simp only [load, q.arrives, tag, mul_neg, mul_smul_comm, smul_neg]
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp q.isUnit),
      one_mul, ← Complex.coe_smul (2 * _), smul_smul ⅈ, fee, smul_inv_smul₀, ← sub_eq_add_neg]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) (speed_pos q.along.lives.finish).ne'))
  · filter_upwards [q.reverse] with u hu
    simp only [part, hu, tag]
    rfl

/-- The wave error of a truncated expansion -/
public lemma res_series (h : ∀ j ≤ n, ContDiffAt ℝ 2 (P j k) z)
    (hc : ∀ j < n, ∀ u ∈ uIcc s (z 0), ∀ᶠ v in 𝓝 u, ContinuousAt (load l s (P j) e) v) :
    res l (fun y => cis (ψ y) • series l s imp n k y) z =
      cis (ψ z) • res l (P n k) z := by
  induction n with
  | zero => rw [series_zero, res_initial H (h _ le_rfl)]
  | succ n ih =>
    have ha : ContDiffAt ℝ 2 (series l s imp n k) z := by
      unfold series
      exact ContDiffAt.sum fun j hj => h j (Finset.mem_range.mp hj).le
    have hb := h _ le_rfl
    have cd : ContDiffAt ℝ 2 (fun y => cis (ψ y)) z :=
      cd_cis.contDiffAt.comp z H.self_of_nhds.cd
    simp only [series_succ, smul_add]
    rw [res_add l (cd.fun_smul ha) (cd.fun_smul hb), res_next H hb (hc n n.lt_succ_self),
      ih (fun j hj => h j (Nat.le_succ_of_le hj)) (fun j hj => hc j (Nat.lt_succ_of_lt hj)),
      ← smul_add, add_sub_cancel]

end

/-! ## Initial seam for normalized coefficients -/

variable {x : V 3}

section
omit [Fintype I] [DecidableEq I]

variable (h : (s, x, k) ∈ domain (met l))
local notation "e₀" => (Pi.single (0 : Fin 4) (1 : ℝ) : V 4)
local notation "g" => (LC.a (l (tx s x)))
local notation "ζ" => cov (met l) s (x, k)
local notation "η" => cov (met l) s (x, -k)

lemma axis {p : V 4} (hp : sp p = 0) :
    p = p 0 • e₀ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa [sp_apply] using congrFun hp j

include h

lemma domain_neg : (s, x, -k) ∈ domain (met l) :=
  ⟨h.1, neg_ne_zero.mpr h.2⟩

lemma symm : (g).IsSymm := by
  rw [← inv_met h.1.sliced]
  exact h.1.sliced.isSymm.inv

lemma null : bil g ζ ζ = 0 := by
  rw [← inv_met h.1.sliced]
  exact (wav_spec h.1.sliced h.2).null

omit h in
lemma fee_bil : bil g e₀ ζ = -speed l s (x, k) := by
  rw [bil_single_left, speed, neg_neg]

variable (hn : (l (tx s x)).a 0 0 = -1)

omit h in
include hn in
lemma bb : bil g e₀ e₀ = -1 := by
  rw [bil_single_left]
  simpa using hn

include hn
public lemma roots :
    ζ 0 + η 0 = 2 * speed l s (x, k) ∧ speed l s (x, -k) = speed l s (x, k) := by
  have ax : ζ + η = (ζ 0 + η 0) • e₀ := axis (by simp [sp_add, cov])
  have pos : 0 < ζ 0 + η 0 := by
    have n : bil g e₀ (ζ + η) < 0 := by
      rw [bil_add_right, fee_bil, fee_bil]
      exact add_neg (neg_lt_zero.mpr (speed_pos h)) (neg_lt_zero.mpr (speed_pos (domain_neg h)))
    rwa [ax, bil_smul_right, bb hn, mul_neg_one, neg_lt_zero] at n
  have e := congrArg (bil g e₀) ax
  rw [bil_add_right, fee_bil, fee_bil, bil_smul_right, bb hn] at e
  have b : bil g (ζ + η) ζ = bil g (ζ + η) η := by
    rw [bil_add_left, bil_add_left, null h, null (domain_neg h), zero_add, add_zero,
      bil_comm (symm h)]
  rw [ax, bil_smul_left, bil_smul_left, fee_bil, fee_bil,
    mul_right_inj' pos.ne', neg_inj] at b
  exact ⟨by linarith only [e, b], b.symm⟩

public lemma characteristic {p : V 4} (hp : sp p = k) :
    bil g p p = -(p 0 - ζ 0) * (p 0 + η 0) := by
  have ax : p = (p 0 - ζ 0) • e₀ + ζ :=
    sub_eq_iff_eq_add.mp (axis (by simp [sp_sub, hp, cov]))
  conv_lhs => rw [ax]
  rw [bil_add_left, bil_add_right, bil_add_right,
    bil_smul_left, bil_smul_right, bb hn, bil_comm (symm h) ζ,
    bil_smul_left, fee_bil, null h, show η 0 = 2 * speed l s (x, k) - ζ 0 from
      eq_sub_of_add_eq' (roots h hn).1]
  ring

lemma bar_fee : conj (fee l s (x, -k)) = -fee l s (x, k) := by
  simp only [fee, (roots h hn).2, map_inv₀, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, inv_neg]

end

section

omit [Fintype I] [DecidableEq I] in
public lemma seed_start : seed l s k (tx s x) = x := by
  simp only [seed, route, tx_zero, ray_self]
  have e := Classical.epsilon_spec (show ∃ y, tx s y = tx s x from ⟨x, rfl⟩)
  simpa only [sp_tx] using congrArg sp e

omit [Fintype I] [DecidableEq I] in
public lemma phi_start : phi l s k (tx s x) = x ⬝ᵥ k := by rw [phi, seed_start]

lemma twice (v : MC) : bar (bar v) = v := by
  ext i j; exact starRingEnd_self_apply ..

public lemma bar_smul (c : ℂ) (v : MC) : bar (c • v) = conj c • bar v := by
  ext i j
  exact map_mul (starRingEnd _) c (v i j)

lemma bar_jump (a : V 3 → V 4 → MC) :
    bar (jump s a (x, -k)) = jump s a (x, k) := by
  simp only [jump, neg_neg, map_add, twice]
  exact add_comm ..

variable (h : (s, x, k) ∈ domain (met l))
include h

local notation "z₀" => tx s x

public lemma tag_start : tag l s k z₀ = 1 := by
  simp only [tag, stamp, jac, tx_zero, seed_start,
    show jacmat (fun y => y) (sp z₀) = 1 from jacmat_id, Matrix.det_one, abs_one,
    Real.sqrt_one, transport0_self h, map_one, one_smul]

lemma part_start :
    part l s imp 0 k z₀ = initial l s imp (x, k) := by
  simp only [part, seed_start, tag_start h, one_mul]

lemma part_start_succ :
    part l s imp (n+1) k z₀ = correct l s imp (part l s imp n) (x, k) := by
  simp only [part, tx_zero, intervalIntegral.integral_same, sub_zero, seed_start,
    tag_start h, one_mul]

public lemma series_start :
    series l s false n k z₀ = 1 := by
  induction n with
  | zero => rw [series_zero, part_start h]; rfl
  | succ n ih => rw [series_succ, ih, part_start_succ h]; simp [correct]

variable (hn : (l (tx s x)).a 0 0 = -1)
include hn

public lemma series_bar :
    bar (series l s true n (-k) z₀) = -series l s true n k z₀ := by
  induction n with
  | zero =>
    simp only [series_zero, part_start h, part_start (domain_neg h), initial, ite_true,
      bar_smul, bar_fee h hn, neg_smul, map_one]
  | succ n ih =>
    simp only [series_succ, part_start_succ h, part_start_succ (domain_neg h), correct, ite_true,
      map_add, ih, map_neg, bar_smul, bar_fee h hn, bar_jump, neg_smul, neg_add_rev, neg_neg]
    exact add_comm ..

omit [Fintype I] [DecidableEq I] hn in
lemma unfee (v : MC) :
    ⅈ • (2 * speed l s (x, k)) • fee l s (x, k) • v = v := by
  rw [← Complex.coe_smul (2 * _), smul_smul, fee, smul_inv_smul₀]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (by norm_num) (speed_pos h).ne'))

local notation "D" => part l s true
local notation "R" => series l s true

omit hn in
public lemma jump_series (hp : ∀ j ≤ n, DifferentiableAt ℝ (D j k) z₀)
    (hm : ∀ j ≤ n, DifferentiableAt ℝ (D j (-k)) z₀) :
    jump s (R n) (x, k) + ⅈ • (2 * speed l s (x, k)) • R n k z₀ =
    1 + jump s (D n) (x, k) := by
  induction n with
  | zero =>
    rw [show R 0 = D 0 from funext fun _ => series_zero, part_start h, initial, ite_eq_left rfl,
      unfee h, add_comm]
  | succ n ih =>
    have eq := ih (fun j hj => hp j (Nat.le_succ_of_le hj)) (fun j hj => hm j (Nat.le_succ_of_le hj))
    have dt {v : V 3} (d : ∀ j ≤ n+1, DifferentiableAt ℝ (D j v) z₀) :
        pd 0 (R (n+1) v) z₀ = pd 0 (R n v) z₀ + pd 0 (D (n+1) v) z₀ := by
      rw [show R (n+1) v = _ from funext fun _ => series_succ n]
      exact pd_fun_add (by
        unfold series
        exact DifferentiableAt.fun_sum fun j hj => d j (Finset.mem_range.mp hj).le) (d _ le_rfl)
    have j : jump s (R (n+1)) (x, k) = jump s (R n) (x, k) + jump s (D (n+1)) (x, k) := by
      simp only [jump, dt hp, dt hm, map_add]
      exact add_add_add_comm ..
    rw [j, series_succ, part_start_succ h, correct, ite_eq_left rfl, smul_add, smul_add,
      smul_neg, smul_neg, unfee h, add_add_add_comm, eq]
    abel

/-- Impulse seam error, with velocity computed before removing the
oscillation (`pd 0` plus `i` times the initial temporal covector
component, as given by the phase gradient). -/
public lemma series_seam (hp : ∀ j ≤ n, DifferentiableAt ℝ (D j k) z₀)
    (hm : ∀ j ≤ n, DifferentiableAt ℝ (D j (-k)) z₀) :
    (pd 0 (R n k) z₀ + ⅈ • cov (met l) s (x, k) 0 • R n k z₀) +
    bar (pd 0 (R n (-k)) z₀ + ⅈ • cov (met l) s (x, -k) 0 • R n (-k) z₀) =
    1 + jump s (D n) (x, k) := by
  rw [map_add, bar_smul, Complex.conj_I, map_smul, series_bar h hn, smul_neg, neg_smul_neg,
    add_add_add_comm, ← smul_add, ← add_smul, (roots h hn).1]
  exact jump_series h hp hm

end

section
omit [Fintype I] [DecidableEq I]

/-- Exact time-shift symmetry of the phase. -/
public lemma phi_shift (r : ℝ) :
    phi (shift r l) s k z = phi l (s + r) k (z + tx r 0) := by
  have e (y : V 3) :
      (route l (s + r) (y, k) ((z + tx r 0 : V 4) 0) = z + tx r 0) ↔
      route (shift r l) s (y, k) (z 0) = z := by
    simp only [Pi.add_apply, tx_zero, route, ← tx_shift, add_left_inj, met_shift, ray_shift]
  simp only [phi, seed, e]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.WKB
