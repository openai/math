module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Cross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Interaction

/-!
# Mixed ray interaction

Cd4: the algebraic coefficient of the interaction of waves (in the metric)
in the observed ray motion. See `beta_eq`.

A spacetime ray (test ray) with spatial covector p and full covector
ω meets waves at covectors ξ and η. They are transverse to the ray and
ξ + η is noncharacteristic; the case of interest is where ξ + η
evaluates to zero on the ray. If k and w are the polarization amplitudes,
the mixed wave amplitude at ξ + η is `cross`. We also have to account for
the interaction through variation of the ray. `beta` collects the
relevant terms.

At resonance this coefficient has an invariant expression in terms of
the actual TT amplitudes. Take an orthonormal screen for ω; using
transversality we can shift it along the ray to get orthonormal screens
for ξ and η. Then the coefficient is simply an explicit nonzero scalar
times the inner product of the TT amplitudes in those screens. In
particular it is fully sensitive to the TT modes, and vanishes for pure
gauge.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.EAlg

open scoped VacuumCollapse.Extensions.Matrix

open Matrix SmoothBranching.Bichar
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "Pair" => Fin 2 → V 4

local notation "Y" => G × V 3

/-- Hamiltonian for the test ray. -/
def root (y : Y) : ℝ := ham (decode y.1) y.2

def droot (y : Y) := fderiv ℝ root y

def ddroot (y : Y) := fderiv ℝ droot y

def testCov (y : Y) : X := wav (mat (body y.1)) y.2

def testQ (y : Y) : ℝ := Bichar.aff (mat (body y.1)) y.2

def T (y : Y) : X := tang (mat (body y.1)) y.2

def freq (y : Y) (ξ : X) : ℝ := ξ ⬝ᵥ T y

def slide (y : Y) (ξ : X) (e : Pair) : Pair :=
  fun i => e i - ((ξ ⬝ᵥ e i) / freq y ξ) • T y

/-- Phase correction for a single wave. -/
def ratio (y : Y) (ξ : X) (k : G) : ℝ := droot y (k, 0) / freq y ξ

/-- Coupled metric/spatial momentum variation. The resulting variation
of the characteristic covector is `-(ratio y ξ k) • ξ`; see `droot_corrected`. -/
def corrected (y : Y) (ξ : X) (k : G) : Y :=
  (k, -(ratio y ξ k) • sp ξ)

structure Test (y : Y) : Prop where
  good : Good y.1
  ne : y.2 ≠ 0

structure Resonance (y : Y) (ξ η : X) : Prop extends Test y where
  null₁ : quadChar (body y.1) ξ = 0
  null₂ : quadChar (body y.1) η = 0
  off : quadChar (body y.1) (ξ + η) ≠ 0
  trans₁ : freq y ξ ≠ 0
  stationary : freq y ξ + freq y η = 0

theorem root_body (y : Y) : root y = ham (mat (body y.1)) y.2 :=
  ham_scale (Real.exp_pos _)

theorem testCov_tx (y : Y) : testCov y = tx (-root y) y.2 := by
  rw [testCov, root_body]; rfl

theorem T_time (y : Y) : T y 0 = 1 := rfl

theorem freq_eq (y ξ) : freq y ξ = ξ 0 + Bichar.vel (mat (body y.1)) y.2 ⬝ᵥ sp ξ := by
  rw [freq, T, tang, Bichar.dot_tx, mul_one, dotProduct_comm]

section
variable {y : Y} {ξ η : X} {e : Pair}

theorem Resonance.trans₂ (h : Resonance y ξ η) : freq y η ≠ 0 := by
  rw [eq_neg_of_add_eq_zero_right h.stationary]
  exact neg_ne_zero.mpr h.trans₁

theorem Resonance.swap (h : Resonance y ξ η) : Resonance y η ξ :=
  ⟨h.toTest, h.null₂, h.null₁, by rw [add_comm]; exact h.off,
    h.trans₂, (add_comm ..).trans h.stationary⟩

theorem Test.spec (h : Test y) : Wav (mat (body y.1)) (testCov y) :=
  wav_spec h.good.sliced h.ne

theorem Test.null (h : Test y) : quadChar (body y.1) (testCov y) = 0 :=
  h.spec.null

theorem Test.neg (h : Test y) : testQ y < 0 := h.spec.neg

theorem Test.null_T (h : Test y) : bil (mat (body y.1)) (T y) (T y) = 0 :=
  tang_null h.good.sliced h.ne

theorem Test.dot (h : Test y) (v) :
    testCov y ⬝ᵥ v = testQ y * bil (mat (body y.1)) (T y) v :=
  wav_dot h.good.sliced h.ne _

theorem Test.vec (h : Test y) :
    (mat (body y.1))⁻¹ *ᵥ testCov y = testQ y • T y :=
  raise_wav h.good.sliced h.ne

theorem Test.screen (h : Test y) (he : IsScreen (body y.1) (testCov y) e)
    (hξ : freq y ξ ≠ 0) : IsScreen (body y.1) ξ (slide y ξ e) := by
  constructor
  · intro i
    rw [slide, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← freq,
      div_mul_cancel₀ _ hξ, sub_self]
  · have ht (i) : bil (mat (body y.1)) (T y) (e i) = 0 :=
      (mul_eq_zero.mp ((h.dot _).symm.trans (he.trans i))).resolve_left h.neg.ne
    intro i j
    rw [← bil]
    simp only [slide, bil_sub_left, bil_sub_right, bil_smul_left, bil_smul_right,
      h.null_T, bil_comm (isSymm_mat _) (e _) (T y), ht, mul_zero, sub_zero]
    exact he.gram _ _

theorem Test.eventually (h : Test y) : ∀ᶠ z in 𝓝 y, Test z :=
  (continuousAt_fst.eventually (isOpen_good.mem_nhds h.good)).mp <|
    (continuousAt_snd.eventually (eventually_ne_nhds h.ne)).mono fun _ hn hg =>
      ⟨hg, hn⟩

end

section Regular

variable {n : ℕ∞ω} {y : Y}

private theorem mat_cd :
    ContDiffAt ℝ n (fun y : Y => (mat (body y.1), y.2)) y :=
  (mat.contDiff.comp_contDiffAt y (body_cd contDiffAt_fst)).prodMk contDiffAt_snd

theorem root_cd (h : Test y) : ContDiffAt ℝ n root y := by
  rw [show root = _ from funext root_body]
  exact (cd_ham h.good.sliced h.ne).comp y mat_cd

theorem droot_cd (h : Test y) : ContDiffAt ℝ n droot y :=
  (root_cd (n := n+1) h).fderiv_right le_rfl

theorem ddroot_cd (h : Test y) : ContDiffAt ℝ n ddroot y :=
  (droot_cd (n := n+1) h).fderiv_right le_rfl

theorem testCov_cd (h : Test y) : ContDiffAt ℝ n testCov y :=
  (cd_wav h.good.sliced h.ne).comp (f := fun y : Y => (mat (body y.1), y.2)) y mat_cd

theorem T_cd (h : Test y) : ContDiffAt ℝ n T y :=
  (cd_tang h.good.sliced h.ne).comp (f := fun y : Y => (mat (body y.1), y.2)) y mat_cd

theorem testQ_cd (h : Test y) : ContDiffAt ℝ n testQ y :=
  (cd_aff h.good.sliced h.ne).comp (f := fun y : Y => (mat (body y.1), y.2)) y mat_cd

end Regular

section
open SmoothBranching.Extensions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {y : E → Y} {ξ : E → X} {e : E → Pair} {k : E → G} {x : E} {n : ℕ∞ω}

theorem freq_cd (hy : ContDiffAt ℝ n y x) (hξ : ContDiffAt ℝ n ξ x) (h : Test (y x)) :
    ContDiffAt ℝ n (fun z => freq (y z) (ξ z)) x :=
  hξ.dotProduct ((T_cd h).comp x hy)

theorem slide_cd (hy : ContDiffAt ℝ n y x) (hξ : ContDiffAt ℝ n ξ x)
    (he : ContDiffAt ℝ n e x) (h : Test (y x)) (hn : freq (y x) (ξ x) ≠ 0) :
    ContDiffAt ℝ n (fun z => slide (y z) (ξ z) (e z)) x :=
  contDiffAt_pi.mpr fun i =>
    have hi := contDiffAt_pi.mp he i
    hi.sub (((hξ.dotProduct hi).div (freq_cd hy hξ h) hn).smul ((T_cd h).comp x hy))

theorem ratio_cd (hy : ContDiffAt ℝ n y x) (hξ : ContDiffAt ℝ n ξ x)
    (hk : ContDiffAt ℝ n k x) (h : Test (y x)) (hn : freq (y x) (ξ x) ≠ 0) :
    ContDiffAt ℝ n (fun z => ratio (y z) (ξ z) (k z)) x :=
  (((droot_cd h).comp x hy).clm_apply (hk.prodMk contDiffAt_const)).div (freq_cd hy hξ h) hn

theorem corrected_cd (hy : ContDiffAt ℝ n y x) (hξ : ContDiffAt ℝ n ξ x)
    (hk : ContDiffAt ℝ n k x) (h : Test (y x)) (hn : freq (y x) (ξ x) ≠ 0) :
    ContDiffAt ℝ n (fun z => corrected (y z) (ξ z) (k z)) x :=
  hk.prodMk ((ratio_cd hy hξ hk h hn).neg.smul hξ.sp)

end

section Derivative

variable {y : Y}

theorem ddroot_sym (h : Test y) (v w) : ddroot y v w = ddroot y w v :=
  (root_cd (n := 2) h).isSymmSndFDerivAt (by simp) v w

theorem droot_sp (h : Test y) (b) :
    droot y (0, b) = Bichar.vel (mat (body y.1)) y.2 ⬝ᵥ b := by
  have hr := ((root_cd h).differentiableAt one_ne_zero).hasFDerivAt
  have hp := hr.comp (f := fun p => (y.1, p)) y.2
    ((hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id _))
  have he := DFunLike.congr_fun hp.fderiv.symm b
  simp only [Function.comp_def, root_body, fderiv_ham h.good.sliced h.ne] at he
  exact he.trans (dotProduct_comm ..)

theorem freq_droot (h : Test y) (ξ) : freq y ξ = ξ 0 + droot y (0, sp ξ) := by
  rw [freq_eq, droot_sp h]

variable {ξ η : X}

theorem corrected_eq (y ξ k) :
    corrected y ξ k = (k, 0) + -(ratio y ξ k) • ((0, sp ξ) : Y) := by
  simp [corrected, Prod.smul_mk]

theorem droot_corrected (h : Test y) (hf : freq y ξ ≠ 0) (k) :
    droot y (corrected y ξ k) = ratio y ξ k * ξ 0 := by
  rw [corrected_eq, map_add, map_smul, smul_eq_mul]
  rw [neg_mul, ← sub_eq_add_neg, sub_eq_iff_eq_add, ← mul_add, ← freq_droot h,
    ratio, div_mul_cancel₀ _ hf]

private theorem deriv_droot {z : ℝ → Y} {r v}
    (h : Test (z r)) (hz : HasDerivAt z v r) (w) :
    HasDerivAt (fun t => droot (z t) w) (ddroot (z r) v w) r := by
  have hd := ((droot_cd h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hz
  simpa only [map_zero, add_zero] using! hd.clm_apply (hasDerivAt_const r w)

theorem deriv_freq {z : ℝ → Y} {r v} (h : Test (z r)) (hz : HasDerivAt z v r) (ξ) :
    HasDerivAt (fun t => freq (z t) ξ) (ddroot (z r) v (0, sp ξ)) r :=
  ((deriv_droot h hz _).const_add _).congr_of_eventuallyEq <|
    (hz.continuousAt.eventually h.eventually).mono fun _ ht => freq_droot ht _

theorem deriv_ratio {z : ℝ → Y} {r v}
    (h : Test (z r)) (hz : HasDerivAt z v r) (hf : freq (z r) ξ ≠ 0) (k) :
    HasDerivAt (fun t => ratio (z t) ξ k)
      (ddroot (z r) v (corrected (z r) ξ k) / freq (z r) ξ) r := by
  refine ((deriv_droot h hz (k, 0)).div (deriv_freq h hz ξ) hf).congr_deriv ?_
  rw [corrected_eq, map_add, map_smul, smul_eq_mul, ratio]
  field_simp
  ring

theorem fderiv_ratio (h : Test y) (hf : freq y ξ ≠ 0) (k v) :
    fderiv ℝ (fun z => ratio z ξ k) y v = ddroot y v (corrected y ξ k) / freq y ξ := by
  obtain ⟨z, rfl, hz⟩ := Bichar.exists_curve y v
  have hd := ratio_cd (n := 1) contDiffAt_id contDiffAt_const
    (contDiffAt_const (c := k)) h hf
  exact ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hz).unique
    (deriv_ratio h hz hf k)

/-- At resonance the symmetric interaction coincides with the one-sided
interaction via perturbation of the ray by just the second wave. -/
theorem ddroot_resonance (h : Test y) (hs : freq y ξ + freq y η = 0)
    (hne : freq y η ≠ 0) (k l) :
    ddroot y (corrected y ξ k) (corrected y η l) =
      ddroot y (k, 0) (l, 0) +
      droot y (k, 0) * fderiv ℝ (fun z => ratio z η l) y (0, sp ξ) -
      ratio y η l * ddroot y (k, 0) (0, sp η) := by
  have hr : -(ratio y ξ k) = droot y (k, 0) / freq y η := by
    rw [ratio, eq_neg_of_add_eq_zero_left hs, div_neg, neg_neg]
  rw [fderiv_ratio h hne, corrected_eq, hr, map_add, map_smul,
    _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    div_mul_eq_mul_div, mul_div_assoc, sub_eq_add_neg, add_right_comm (ddroot y (k, 0) (l, 0))]
  congr 1
  rw [corrected_eq, map_add, map_smul, smul_eq_mul, neg_mul]

end Derivative

/-! ## Interaction coefficient -/

/-- Mixed interaction, including the mixed field variation and ray correction. -/
def beta (y : Y) (ξ η : X) (k l : G) : ℝ :=
  droot y (cross y.1 ξ η k l, 0) + ddroot y (corrected y ξ k) (corrected y η l)

/-- Geometric factor in the interaction formula at resonance. -/
def factor (y : Y) (ξ η : X) : ℝ :=
  testQ y * freq y ξ * freq y η / quadChar (body y.1) (ξ + η)

section

variable {y : Y} {ξ η : X}

theorem factor_ne (h : Resonance y ξ η) : factor y ξ η ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero h.toTest.neg.ne h.trans₁) h.trans₂) h.off

theorem beta_swap [ReducedAPI] (h : Test y) (ξ η k l) :
    beta y ξ η k l = beta y η ξ l k := by
  rw [beta, beta, cross_comm, ddroot_sym h]

theorem beta_left (h : Resonance y ξ η) (k l) :
    beta y ξ η k l =
      droot y (cross y.1 ξ η k l, 0) + ddroot y (k, 0) (l, 0) +
      droot y (k, 0) * fderiv ℝ (fun z => ratio z η l) y (0, sp ξ) -
      ratio y η l * ddroot y (k, 0) (0, sp η) := by
  rw [beta, ddroot_resonance h.toTest h.stationary h.trans₂, ← add_sub_assoc,
    ← add_assoc]

theorem beta_right (h : Resonance y ξ η) (k l) :
    beta y ξ η k l =
      droot y (cross y.1 ξ η k l, 0) + ddroot y (k, 0) (l, 0) +
      droot y (l, 0) * fderiv ℝ (fun z => ratio z ξ k) y (0, sp η) -
      ratio y ξ k * ddroot y (0, sp ξ) (l, 0) := by
  rw [beta, ddroot_sym h.toTest, ddroot_resonance h.toTest h.swap.stationary h.trans₁,
    ddroot_sym h.toTest (l, 0) (k, 0), ddroot_sym h.toTest (l, 0) (0, sp ξ),
    ← add_sub_assoc, ← add_assoc]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {y : E → Y} {ξ η : E → X} {k l : E → G} {x : E} {n : ℕ∞ω}

theorem factor_cd (hy : ContDiffAt ℝ n y x)
    (hξ : ContDiffAt ℝ n ξ x) (hη : ContDiffAt ℝ n η x)
    (h : Test (y x)) (hq : quadChar (body (y x).1) (ξ x + η x) ≠ 0) :
    ContDiffAt ℝ n (fun z => factor (y z) (ξ z) (η z)) x :=
  ((((testQ_cd h).comp x hy).mul (freq_cd hy hξ h)).mul (freq_cd hy hη h)).div
    (quadChar_cd (body_cd hy.fst) (hξ.add hη) h.good.det_ne) hq

theorem beta_cd (hy : ContDiffAt ℝ n y x)
    (hξ : ContDiffAt ℝ n ξ x) (hη : ContDiffAt ℝ n η x)
    (hk : ContDiffAt ℝ n k x) (hl : ContDiffAt ℝ n l x)
    (h : Test (y x)) (hq : quadChar (body (y x).1) (ξ x + η x) ≠ 0)
    (ht : freq (y x) (ξ x) ≠ 0) (hs : freq (y x) (η x) ≠ 0) :
    ContDiffAt ℝ n (fun z => beta (y z) (ξ z) (η z) (k z) (l z)) x := by
  have hc := cross_cd hy.fst hξ hη hk hl h.good (mt (bil_psym_zero h.good).mp hq)
  exact (((droot_cd h).comp x hy).clm_apply (hc.prodMk contDiffAt_const)).add
    ((((ddroot_cd h).comp x hy).clm_apply (corrected_cd hy hξ hk h ht)).clm_apply
      (corrected_cd hy hη hl h hs))

end

/-- Mixed interaction formula. -/
class Cd4API : Prop where
  beta_eq {y ξ η k l e}
      (h : Resonance y ξ η)
      (hk : sC y.1 ξ *ᵥ k = 0)
      (hl : sC y.1 η *ᵥ l = 0)
      (he : IsScreen (body y.1) (testCov y) e) :
    beta y ξ η k l = factor y ξ η *
      ((face y.1 (slide y ξ e) *ᵥ k) ⬝ᵥ (face y.1 (slide y η e) *ᵥ l))

export Cd4API (beta_eq)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Interaction
