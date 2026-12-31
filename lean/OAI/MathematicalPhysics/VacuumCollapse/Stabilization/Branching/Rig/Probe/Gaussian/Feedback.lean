module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian.Carrier
import Mathlib.Analysis.SpecialFunctions.Arsinh
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian

/-!
# Lifted polarization transport with feedback

On the central ray, transport of lifted polarization conserves an
energy (with ray tube density). The physical component carries a
positive residue energy from self-adjointness. For the extra variables
in the lift we are free to pick a feedback term to make the energy
coercive.

Main standard identity `Profile.Core.energy_identity`, size
`coercive`. The feedback `Profile.H` modifies evolution by a
multiple of the leading symbol, so in formal transport this only
costs a correction in the next amplitude (`OK.transport`).

`Profile.Regular.stable` plugs this energy into our general
transport toolkit, where `Cruise` assumes a positive weight.
`Cruise.central` solves an inhomogeneous transport on the ray; the
coercive weight means we lose only a logarithm of coordinate time.
All derivatives of the solution have subpower growth; the path
data and coordinate range are in `BeamAPI`.

Context: manuscript Mb2.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow BJ
open SmoothBranching SmoothBranching.Rig

open SmoothBranching.Ultra SmoothBranching.Bichar SmoothBranching.Cyl SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.WJ SmoothBranching.Rig.Zoom Filter
open Matrix
open scoped Matrix.Norms.Elementwise ContDiff Topology ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Carrier

section
variable {E m n p : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype n] [Fintype p]
  {x : E} {A : E → Matrix m n ℂ}

theorem diff_mul {B : E → Matrix n p ℂ} (ha : DifferentiableAt ℝ A x)
    (hb : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y => A y * B y) x :=
  let L := (isBoundedBilinearMap_of_linear
    (mulLinearMap (l := m) (m := n) (n := p) (A := ℂ) ℝ)).toContinuousLinearMap
  (L.differentiableAt.comp x ha).clm_apply hb

theorem diff_adj (ha : DifferentiableAt ℝ A x) :
    DifferentiableAt ℝ (fun y => (A y)ᴴ) x := adj.differentiableAt.comp x ha

theorem D_adj {A : V 4 → Matrix m n ℂ} {x : V 4} {i} (ha : DifferentiableAt ℝ A x) :
    D i (fun y => (A y)ᴴ) x = (D i A x)ᴴ := D_map adj ha
end

abbrev Speed := Ix → V 4 → ℂ

def adv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (c : Speed) (f : V 4 → E) (x : V 4) : E :=
  ∑ i, c i x • D i f x

def expandRate (c : Speed) (x : V 4) :=
  ∑ i, (D i (c i) x - (3 * dir x i) • c i x)

structure Profile where
  g : Fabric
  l : VField
  φ : V 4 → ℂ

namespace Profile

variable (m : Profile)

def z := zeta m.φ

def p (x) := quad (m.g x) (m.z x)
def c (i : Ix) (x) := Carrier.vel (m.g x) (m.z x) i

def γ := expandRate m.c
def L (x) := symb (m.g x) (m.l x) (m.z x)
def T (i) (x) := flux (m.g x) (m.z x) i
def B := lower m.g m.φ
def v (x) := residue (m.g x) (m.l x) (m.z x)
def v' (i) (x) := resD (m.g x) (m.l x) (m.z x) i

def P (x) := (m.c 0 x)⁻¹ • (m.L x * m.v' 0 x)
def U (x) := (∑ i, m.T i x * D i m.v x) + m.B x * m.v x

def Y (x) := m.v x * m.U x

def R (x) := 1 + m.P x - (m.P x)ᴴ

def H (x) := (m.c 0 x)⁻¹ • (m.v' 0 x *
    ((m.R x)⁻¹ * (adv m.c m.P x - m.P x * m.U x + (m.γ x / 2) • m.P x)))

def F (x) := m.U x + m.L x * m.H x

def W (x) := m.v x + (m.v x)ᴴ + (m.P x)ᴴ * m.P x

structure OK (x : V 4) : Prop where
  det : (mat (m.g x)).det ≠ 0
  paired : pairing (m.l x) (m.z x) ≠ 0

structure Core (x : V 4) : Prop where
  ok : ∀ᶠ y in 𝓝 x, m.OK y
  mem : x ∈ Cyl.X
  real : ∃ z, m.z x = cv z
  time : m.c 0 x ≠ 0
  characteristic : m.p x = 0
  stationary : ∀ i, D i m.p x = 0
  dg : DifferentiableAt ℝ m.g x
  dl : DifferentiableAt ℝ m.l x
  phase : ContDiffAt ℝ 2 m.φ x
  dp : DifferentiableAt ℝ m.p x
  dc : ∀ i, DifferentiableAt ℝ (m.c i) x
  dL : DifferentiableAt ℝ m.L x
  dT : ∀ i, DifferentiableAt ℝ (m.T i) x
  dv : DifferentiableAt ℝ m.v x
  dv' : ∀ i, DifferentiableAt ℝ (m.v' i) x
  dP : DifferentiableAt ℝ m.P x

variable {m} {x : V 4}

namespace OK

variable (a : m.OK x)
include a

theorem Lv : m.L x * m.v x = m.p x • 1 := symb_residue a.det a.paired
theorem vL : m.v x * m.L x = m.p x • 1 := residue_symb a.det a.paired

theorem Tv (i) : m.T i x * m.v x = m.c i x • 1 - m.L x * m.v' i x :=
  eq_sub_of_add_eq (flux_residue a.det a.paired i)
theorem vT (i) : m.v x * m.T i x = m.c i x • 1 - m.v' i x * m.L x :=
  eq_sub_of_add_eq (residue_flux a.det a.paired i)

theorem vTv (i) :
    m.v x * m.T i x * m.v x = m.c i x • m.v x - m.p x • m.v' i x := by
  rw [a.vT, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, a.Lv,
    Matrix.mul_smul, Matrix.mul_one]

theorem v_sym : (m.v x)ᵀ = m.v x := transpose_residue a.det ..
theorem v'_sym (i) : (m.v' i x)ᵀ = m.v' i x := transpose_resD a.det a.paired i
theorem L_sym : (m.L x)ᵀ = m.L x := transpose_symb a.det ..
theorem T_sym (i) : (m.T i x)ᵀ = m.T i x := transpose_flux a.det ..
theorem trans {z} (e : m.z x = cv z) : z ⬝ᵥ m.l x ≠ 0 := by
  simpa [e, pairing_cv] using a.paired

end OK

namespace Core

variable (a : m.Core x)
include a

theorem atx : m.OK x := a.ok.self_of_nhds

theorem v_real : MatReal (m.v x) := by
  obtain ⟨z, e⟩ := a.real
  rw [v, e]
  exact real_residue _ (a.atx.trans e)

theorem adj_v : (m.v x)ᴴ = m.v x := a.v_real.trans a.atx.v_sym
theorem v'_real (i) : MatReal (m.v' i x) := by
  obtain ⟨z, e⟩ := a.real
  rw [v', e]
  exact real_resD _ (a.atx.trans e) i

theorem c_real (i) : star (m.c i x) = m.c i x := by
  obtain ⟨z, e⟩ := a.real
  rw [c, e, vel_cv]
  exact Complex.conj_ofReal _
theorem vL : m.v x * m.L x = 0 := by rw [a.atx.vL, a.characteristic, zero_smul]
theorem vTv (i) : m.v x * m.T i x * m.v x = m.c i x • m.v x := by
  rw [a.atx.vTv, a.characteristic, zero_smul, sub_zero]

theorem Dv_sym (i) : (D i m.v x)ᵀ = D i m.v x := by
  rw [← D_transpose a.dv]
  exact D_congr (a.ok.mono fun _ h => h.v_sym)

theorem DLv (i) : m.L x * D i m.v x = -(D i m.L x * m.v x) := by
  apply eq_neg_of_add_eq_zero_right
  rw [← D_mul a.dL a.dv, D_congr (a.ok.mono fun _ h => h.Lv),
    D_csmul a.dp (differentiableAt_const _), a.characteristic, a.stationary, zero_smul, zero_smul, add_zero]

theorem DvTv (i) :
    m.v x * m.T i x * D i m.v x + D i m.v x * m.T i x * m.v x +
    m.v x * D i (m.T i) x * m.v x =
    m.c i x • D i m.v x + D i (m.c i) x • m.v x := by
  rw [add_comm _ (D i (m.c i) x • _), ← D_csmul (a.dc i) a.dv,
    add_assoc, ← Matrix.add_mul, add_comm,
    ← D_mul a.dv (a.dT i), ← D_mul (diff_mul a.dv (a.dT i)) a.dv,
    D_congr (a.ok.mono fun _ h => h.vTv i),
    D_sub ((a.dc i).fun_smul a.dv) (a.dp.fun_smul (a.dv' i)), D_csmul a.dp (a.dv' i)]
  simp [a.characteristic, a.stationary]

omit a in
theorem Y_expand :
    m.Y x = (∑ i, m.v x * m.T i x * D i m.v x) + m.v x * m.B x * m.v x := by
  simp only [Y, U, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_assoc]

theorem sum_Y [Gravity.API] :
    m.Y x + (m.Y x)ᵀ = adv m.c m.v x + m.γ x • m.v x := by
  have hd : m.B x + (m.B x)ᵀ =
    ∑ i, (D i (m.T i) x - (3 * dir x i) • m.T i x) :=
    lower_div a.atx.det a.dg a.mem a.phase
  simp only [Y_expand, transpose_add, transpose_sum, transpose_mul, a.Dv_sym, a.atx.T_sym, a.atx.v_sym,
    ← Matrix.mul_assoc]
  rw [add_add_add_comm, ← Matrix.add_mul, ← Matrix.mul_add, hd]
  simp only [Matrix.mul_sum, Matrix.sum_mul, adv, γ, expandRate, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, a.vTv,
    ← add_sub_assoc, a.DvTv, sub_smul, smul_assoc, add_sub_assoc]

private def curvature (m : Profile) (x) :=
  ∑ i, ∑ j, D2 i j m.φ x • (m.v' i x * m.T j x * m.v x)

private theorem curvature_sym :
    (curvature m x)ᵀ = curvature m x := by
  simp only [curvature, Matrix.mul_assoc, a.atx.Tv, Matrix.mul_sub,
    Matrix.mul_smul, Matrix.mul_one, smul_sub, Finset.sum_sub_distrib, transpose_sub,
    transpose_sum, transpose_smul, transpose_mul, a.atx.v'_sym, a.atx.L_sym, sub_right_inj]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [D2_symm a.phase]

private theorem Y_decomp :
    m.Y x = adv m.c m.v x +
    ((∑ i, m.v' i x *
    (D i m.L x - ∑ j, D2 i j m.φ x • m.T j x) * m.v x) + curvature m x) +
    m.v x * m.B x * m.v x := by
  rw [Y_expand, add_left_inj]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Finset.sum_sub_distrib, curvature, sub_add_cancel,
    adv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [a.atx.vT, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc, a.DLv, Matrix.mul_neg, Matrix.mul_assoc, sub_neg_eq_add]

theorem adv_v_sym :
    (adv m.c m.v x)ᵀ = adv m.c m.v x := by
  simp only [adv, transpose_sum, transpose_smul, a.Dv_sym]

theorem real_skew_Y :
    MatReal (m.Y x - (m.Y x)ᵀ) := by
  obtain ⟨z, e⟩ := a.real
  have h := MatReal.sum fun i => ((a.v'_real i).mul
    (real_D_symb a.atx.det a.dg a.mem a.phase a.dl e i)).mul a.v_real
  rw [a.Y_decomp, transpose_add, transpose_add, a.adv_v_sym, transpose_add, a.curvature_sym,
    add_sub_add_comm, add_sub_add_left_eq_sub, add_sub_add_right_eq_sub]
  refine MatReal.add (h.sub h.transpose) ?_
  rw [transpose_mul, transpose_mul, a.atx.v_sym, ← Matrix.mul_assoc, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (a.v_real.mul (real_skew_lower a.atx.det a.phase e)).mul a.v_real

/-- Both the formal transpose and skew reality are used here;
the phase Hessian may be complex even on the ray. -/
theorem Y_herm [Gravity.API] :
    (m.Y x + m.Y x) + (m.Y x + m.Y x)ᴴ =
    (adv m.c m.v x + (adv m.c m.v x)ᴴ) +
    (m.γ x + star (m.γ x)) • m.v x := by
  have h : _ := a.real_skew_Y
  rw [MatReal, transpose_sub, transpose_transpose, conjTranspose_sub] at h
  have k := congrArg conjTranspose a.sum_Y
  rw [conjTranspose_add, conjTranspose_add, conjTranspose_smul, a.adj_v] at k
  rw [conjTranspose_add, add_smul]
  -- rearrange
  rw [add_add_add_comm (adv ..), ← k, ← a.sum_Y]
  rw [← sub_eq_zero]
  calc
    _ = ((m.Y x)ᴴ - (m.Y x)ᵀᴴ) - ((m.Y x)ᵀ - m.Y x) := by abel
    _ = 0 := sub_eq_zero.mpr h

theorem P_decomp :
    m.P x + (m.c 0 x)⁻¹ • (m.T 0 x * m.v x) = 1 := by
  rw [P, a.atx.Tv, smul_sub, inv_smul_smul₀ a.time, add_sub_cancel]

theorem vP : m.v x * m.P x = 0 := by
  rw [P, Matrix.mul_smul, ← Matrix.mul_assoc, a.vL, Matrix.zero_mul, smul_zero]

theorem PP : m.P x * m.P x = m.P x := by
  have h := congrArg (· * m.P x) a.P_decomp
  rwa [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, a.vP,
    Matrix.mul_zero, smul_zero, add_zero, Matrix.one_mul] at h

theorem PR : (m.P x)ᴴ * m.R x = (m.P x)ᴴ * m.P x := by
  rw [R, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
    ← conjTranspose_mul, a.PP, add_sub_cancel_left]

end Core
end Profile

section
variable {m n : Type} [Fintype m] [Fintype n]

def ip : (m → ℂ) →L[ℝ] (m → ℂ) →L[ℝ] ℝ :=
  (isBoundedBilinearMap_of_linear (LinearMap.mk₂ ℝ (fun x y => (star x ⬝ᵥ y).re)
    (by intros; rw [star_add, add_dotProduct, Complex.add_re])
    (by intros; rw [star_smul, star_trivial, smul_dotProduct, Complex.smul_re])
    (by intros; rw [dotProduct_add, Complex.add_re])
    (by intros; rw [dotProduct_smul, Complex.smul_re]))).toContinuousLinearMap

variable (x y : m → ℂ)
theorem ip_eq : ip x y = (star x ⬝ᵥ y).re := rfl

theorem ip_symm : ip x y = ip y x := by
  rw [ip_eq, ip_eq, Matrix.star_dotProduct]; rfl

theorem ip_self : ip x x = ∑ i, ‖x i‖ ^ 2 := by
  rw [ip_eq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.sq_norm, Complex.normSq_apply]

theorem ip_nonneg : 0 ≤ ip x x := (ip_self x).symm ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_sq_le_ip : ‖x‖ ^ 2 ≤ ip x x := by
  rw [← Real.le_sqrt (norm_nonneg _) (ip_nonneg _), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) (ip_nonneg _), ip_self]
  exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

theorem ip_adj (A : Matrix n m ℂ) (z : n → ℂ) : ip x (Aᴴ *ᵥ z) = ip (A *ᵥ x) z := by
  rw [ip_eq, ip_eq, dotProduct_mulVec, star_mulVec]

open scoped ComplexOrder
variable {A : Matrix m m ℂ}

theorem ip_swap (h : A.IsHermitian) : ip x (A *ᵥ y) = ip y (A *ᵥ x) := by
  rw [ip_symm, ← ip_adj, h.eq]

theorem ip_psd (h : A.PosSemidef) : 0 ≤ ip x (A *ᵥ x) :=
  (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg x)).1

theorem ip_cauchy (h : A.PosSemidef) :
    ip x (A *ᵥ y) ^ 2 ≤ ip x (A *ᵥ x) * ip y (A *ᵥ y) := by
  have d : discrim (ip x (A *ᵥ x)) (2 * ip x (A *ᵥ y)) (ip y (A *ᵥ y)) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    apply (ip_psd (t • x + y) h).trans
    apply le_of_eq
    simp only [map_add, map_smul, mulVec_add, mulVec_smul,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      ip_swap y x h.1]
    ring
  unfold discrim at d
  linarith

variable [DecidableEq m]

theorem ip_col (j) : ip x (Pi.single j 1) = (x j).re := by
  simp [ip_eq]

def UnitRealPart (A : Matrix m m ℂ) :=
  ∀ x, ip x (A *ᵥ x) = ip x x

namespace UnitRealPart

theorem det (h : UnitRealPart A) : A.det ≠ 0 := by
  intro hd
  obtain ⟨x, n, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have v := norm_sq_le_ip x
  rw [← h x, e, map_zero] at v
  exact (sq_pos_of_pos (norm_pos_iff.mpr n)).not_ge v

theorem inverse (h : UnitRealPart A) : ‖A⁻¹‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  let x := A⁻¹ *ᵥ Pi.single j 1
  have e : A *ᵥ x = Pi.single j 1 := by
    dsimp only [x]
    rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr h.det), one_mulVec]
  have v := norm_sq_le_ip x
  rw [← h x, e, ip_col] at v
  have b := v.trans ((Complex.re_le_norm _).trans (norm_le_pi_norm x j))
  have le : ‖x‖ ≤ 1 := by nlinarith
  have eq : x i = A⁻¹ i j := congrFun (mulVec_single_one _ _) _
  rw [← eq]
  exact (norm_le_pi_norm ..).trans le

theorem skew (P : Matrix m m ℂ) : UnitRealPart (1 + P - Pᴴ) := by
  intro x
  rw [sub_mulVec, add_mulVec, one_mulVec, map_sub, map_add, ip_adj, ip_symm (P *ᵥ x), add_sub_cancel_right]

end UnitRealPart
end

namespace Profile

theorem R_good (m : Profile) (x) : UnitRealPart (m.R x) := .skew _

theorem W_hermitian (m : Profile) (x) : (m.W x)ᴴ = m.W x := by
  simp only [W, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [add_comm (m.v x)]

namespace Core

variable {m : Profile} {x : V 4} (a : m.Core x)
include a

theorem W_flux :
    m.W x * m.F x = (m.Y x + m.Y x) +
    ((m.P x)ᴴ * adv m.c m.P x + (m.γ x / 2) • ((m.P x)ᴴ * m.P x)) := by
  let j := adv m.c m.P x - m.P x * m.U x + (m.γ x / 2) • m.P x
  have h : m.L x * m.H x = m.P x * ((m.R x)⁻¹ * j) := by
    rw [H, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.smul_mul]
    rfl
  have f : m.v x * m.F x = m.Y x := by
    rw [F, Matrix.mul_add, ← Matrix.mul_assoc, a.vL, Matrix.zero_mul, add_zero, Y]
  rw [W, a.adj_v, Matrix.add_mul, Matrix.add_mul, f]
  rw [F, Matrix.mul_add, h, ← Matrix.mul_assoc _ (m.P x) ((m.R x)⁻¹ * j)]
  have e : (m.P x)ᴴ * m.P x * m.P x = (m.P x)ᴴ * m.R x := by
    rw [Matrix.mul_assoc, a.PP, a.PR]
  rw [e, Matrix.mul_assoc _ (m.R x), ← Matrix.mul_assoc (m.R x),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (m.R_good x).det), Matrix.one_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.mul_smul, ← Matrix.mul_add]
  dsimp only [j]
  rw [← add_assoc, add_sub_cancel]

theorem dW : DifferentiableAt ℝ m.W x :=
  (a.dv.add (diff_adj a.dv)).add (diff_mul (diff_adj a.dP) a.dP)

theorem adv_W :
    adv m.c m.W x =
    (adv m.c m.v x + (adv m.c m.v x)ᴴ) +
    ((adv m.c m.P x)ᴴ * m.P x + (m.P x)ᴴ * adv m.c m.P x) := by
  simp only [adv, conjTranspose_sum, conjTranspose_smul, a.c_real,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold W
  rw [D_add (a.dv.fun_add (diff_adj a.dv)) (diff_mul (diff_adj a.dP) a.dP),
    D_add a.dv (diff_adj a.dv), D_adj a.dv, D_mul (diff_adj a.dP) a.dP, D_adj a.dP]

theorem energy_identity [Gravity.API] :
    m.W x * m.F x + (m.F x)ᴴ * m.W x = adv m.c m.W x + (m.γ x).re • m.W x := by
  have adj : (m.F x)ᴴ * m.W x = (m.W x * m.F x)ᴴ := by rw [conjTranspose_mul, m.W_hermitian]
  rw [adj, a.W_flux, a.adv_W, conjTranspose_add, add_add_add_comm, a.Y_herm,
    conjTranspose_add, conjTranspose_mul, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
    W, a.adj_v]
  rw [add_add_add_comm ((m.P x)ᴴ * _), ← add_smul, star_div₀,
    show star (2 : ℂ) = 2 by simp, ← add_div,
    show (m.γ x + star (m.γ x)) / 2 = ↑(m.γ x).re from (Complex.re_eq_add_conj _).symm,
    show m.γ x + star (m.γ x) = ↑(2 * (m.γ x).re : ℝ) from Complex.add_conj _,
    Complex.coe_smul, Complex.coe_smul, two_mul, add_smul,
    add_comm ((m.P x)ᴴ * adv ..), add_add_add_comm, smul_add, smul_add]

end Core
end Profile

/-! ## Bounds and coercivity -/
section
variable {m n : Type} [Fintype m] [Fintype n]

def mv : Matrix m n ℂ →L[ℝ] (n → ℂ) →L[ℝ] (m → ℂ) :=
  (isBoundedBilinearMap_of_linear
        (Matrix.mulVecBilin (m := m) (n := n) (A := ℂ) ℝ ℝ)).toContinuousLinearMap

variable [Zoom]

theorem bound_mv (A : Hy (Matrix m n ℂ)) (x : Hy (n → ℂ)) :
    ‖A *ᵥ x‖ ≲[subp] ‖A‖ * ‖x‖ := by
  change ‖mv A x‖ ≲[subp] _
  vgrow []

theorem bound_ip (x y : Hy (m → ℂ)) :
    ip x y ≲[subp] ‖x‖ * ‖y‖ := by
  vgrow [show Ev (‖ip x y‖ = |ip x y|) from .of_forall (Real.norm_eq_abs _)]

open scoped ComplexOrder

theorem bound_psd {A : Hy (Matrix m m ℂ)} (h : Ev (A.PosSemidef)) (x : Hy (m → ℂ)) :
    ‖A *ᵥ x‖ ^ 2 ≲[subp] ‖A‖ * ip x (A *ᵥ x) := by
  let y : Hy (m → ℂ) := A *ᵥ x
  have e : Ev (‖y‖ ^ 2 ≤ ip y (A *ᵥ x) ∧
    ip y (A *ᵥ x) ^ 2 ≤ ip y (A *ᵥ y) * ip x (A *ᵥ x)) :=
    h.mono fun h => ⟨norm_sq_le_ip _, ip_cauchy _ _ h⟩
  ugrow [e, bound_ip y (A *ᵥ y), bound_mv A y]
end

namespace Profile.Core

open scoped ComplexOrder

variable {m : Profile} {x : V 4}

theorem positive (a : m.Core x) (h : (m.v x).PosSemidef) :
    (m.W x).PosSemidef := by
  rw [W, a.adj_v]
  exact (h.add h).add (posSemidef_conjTranspose_mul_self _)

theorem energy (a : m.Core x) (b) :
    ip b (m.W x *ᵥ b) = 2 * ip b (m.v x *ᵥ b) + ip (m.P x *ᵥ b) (m.P x *ᵥ b) := by
  rw [W, a.adj_v, add_mulVec, add_mulVec, map_add, map_add, two_mul, ← mulVec_mulVec, ip_adj]

theorem coercive [Zoom] {m : Hy Profile} {x : Hy (V 4)}
    (a : Ev (m.Core x)) (h : Ev ((m.v x).PosSemidef))
    (hv : ‖m.v x‖ ≲[subp] 1) (ht : ‖m.T 0 x‖ ≲[subp] 1) (hc : 1 ≲[subp] ‖m.c 0 x‖)
    (b : Hy (Ten ℂ)) :
    ‖b‖ ^ 2 ≲[subp] ip b (m.W x *ᵥ b) := by
  have e : Ev (ip b (m.W x *ᵥ b) =
      2 * ip b (m.v x *ᵥ b) + ip (m.P x *ᵥ b) (m.P x *ᵥ b) ∧
      0 ≤ ip b (m.v x *ᵥ b) ∧ ‖m.P x *ᵥ b‖ ^ 2 ≤ ip (m.P x *ᵥ b) (m.P x *ᵥ b)) := by
    filter_upwards [a, h] with i a h using ⟨a.energy _, ip_psd _ h, norm_sq_le_ip _⟩
  have d : Ev (m.P x *ᵥ b + (m.c 0 x)⁻¹ • (m.T 0 x *ᵥ m.v x *ᵥ b) = b) := by
    filter_upwards [a] with i a
    rw [mulVec_mulVec, ← smul_mulVec, ← add_mulVec, a.P_decomp, one_mulVec]
  vgrow [e, d, bound_psd h b, bound_mv (m.T 0 x) (m.v x *ᵥ b), hv, ht, hc]

end Profile.Core

section
open scoped SmoothBranching.Ultra.JGrow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy E} {b : Budget}
  {m n : Type} [Fintype m] [Fintype n]

private theorem jet_prod {ι : Type} {f : Hy (E → ι → ℂ)} (s : Finset ι)
    (h : ∀ i, AllJetAt b 1 (fun y => f y i) x) :
    AllJetAt b 1 (fun y => ∏ i ∈ s, f y i) x := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; jgrow []
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      bjet [h i, ih]

theorem jet_mat {A : Hy (E → Matrix m n ℂ)} {B : Hy ℝ}
    (h : ∀ i j, AllJetAt b B (fun y => A y i j) x) :
    AllJetAt b B A x := by
  change AllJetAt b B (fun y i j => A y i j) x
  exact .pi fun i => .pi (h i)

theorem jet_entry {A : Hy (E → Matrix m n ℂ)} {B : Hy ℝ}
    (h : AllJetAt b B A x) (i j) :
    AllJetAt b B (fun y => A y i j) x :=
  h.map (entryLinearMap ℝ ℂ i j).toContinuousLinearMap

variable [DecidableEq m] {A : Hy (E → Matrix m m ℂ)}

theorem jet_det (h : AllJetAt b 1 A x) :
    AllJetAt b 1 (fun y => (A y).det) x := by
  simp only [det_apply']
  refine AllJetAt.sum fun σ _ => ?_
  have j : AllJetAt b 1 (fun y => ∏ i, A y (σ i) i) x :=
    jet_prod _ fun i => jet_entry h (σ i) i
  bjet [j]

theorem bound_det {A : Hy (Matrix m m ℂ)} (h : ‖A‖ ≲[b] 1) :
    ‖A.det‖ ≲[b] 1 :=
  (jet_det (x := (0 : Hy ℝ)) (.const h)).val

theorem lower_det {A : Hy (Matrix m m ℂ)}
    (ha : Ev (A.det ≠ 0)) (h : ‖A⁻¹‖ ≲[b] 1) :
    1 ≲[b] ‖A.det‖ := by
  have e : Ev (‖A.det‖ * ‖A⁻¹.det‖ = 1) := by
    filter_upwards [ha] with i d
    rw [← norm_mul, ← det_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d), det_one, norm_one]
  ugrow [e, bound_det h]

theorem jet_adjugate (h : AllJetAt b 1 A x) :
    AllJetAt b 1 (fun y => (A y).adjugate) x := by
  refine jet_mat fun i j => ?_
  simp only [adjugate_apply]
  refine jet_det (jet_mat fun k l => ?_)
  by_cases e : k = j
  · simp only [e, updateRow_self]
    jgrow []
  simp only [updateRow_ne e]
  exact jet_entry h k l

theorem jet_minv (h : AllJetAt b 1 A x) (ha : 1 ≲[b] ‖(A x).det‖) :
    AllJetAt b 1 (fun y => (A y)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  bjet [jet_det h, ha, jet_adjugate h]
end

section
variable [Zoom] {x : Hy (V 4)} {δ : Hy ℝ}

theorem Grade.cinv {f : Hy (V 4 → ℂ)} (h : Grade δ 1 f x)
    (hl : 1 ≲[subp] ‖f x‖) :
    Grade δ 1 (fun y => (f y)⁻¹) x := by
  have e : Ev (‖f (x + (δ * rad x) • (0 : V 4))‖ = ‖f x‖) := .of_forall (by simp)
  bjet [h, hl, e]

theorem Grade.adv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {f : Hy (V 4 → E)} {c : Hy Speed}
    (h : Grade 1 1 f x) (u : Scale 1 x) (hc : ∀ i, Grade 1 1 (c i) x) :
    Grade 1 1 (adv c f) x := by
  refine Grade.sum fun i => ?_
  bjet [h.D u i, hc i]

namespace Profile

structure Regular (m : Hy Profile) (x : Hy (V 4)) : Prop where
  one : Scale 1 x
  bg : Background m.g
  axis : Grade 1 1 m.l x
  phase : Grade 1 1 m.φ x
  pair : 1 ≲[subp] ‖pairing (m.l x) (m.z x)‖
  time : 1 ≲[subp] ‖m.c 0 x‖

namespace Regular

variable {m : Hy Profile} (u : Regular m x)
include u

theorem time_ne : Ev (m.c 0 x ≠ 0) := by
  have h : Ev (‖m.c 0 x‖ ≠ 0) := by ugrow [u.time]
  exact h.mono norm_ne_zero_iff.mp

theorem gz : Grade 1 1 m.z x := grade_zeta u.one u.phase

variable [Early]

theorem gp : Grade 1 1 m.p x :=
  grade_quad u.gz u.one u.bg

theorem gL : Grade 1 1 m.L x :=
  grade_symb u.one u.bg u.axis u.gz

theorem gB : Grade 1 1 m.B x :=
  grade_lower u.one u.bg u.phase

theorem gc (i) : Grade 1 1 (m.c i) x :=
  (grade_vel u.gz u.one u.bg).apply i

theorem gT (i) : Grade 1 1 (m.T i) x :=
  grade_flux u.one u.bg u.gz i

theorem gv : Grade 1 1 m.v x :=
  grade_residue u.axis u.gz u.pair u.one u.bg

theorem gv' (i) : Grade 1 1 (m.v' i) x :=
  grade_resD u.axis u.gz u.pair u.one u.bg i

theorem gc0 : Grade 1 1 (fun y => (m.c 0 y)⁻¹) x :=
  (u.gc 0).cinv u.time

theorem gP : Grade 1 1 m.P x := by
  unfold P; bjet [u.gc0, u.gL, u.gv' 0]

theorem gγ : Grade 1 1 m.γ x := by
  unfold γ expandRate
  refine Grade.sum fun i => ?_
  bjet [u.gc i, (u.gc i).D u.one i, u.one.dir_grade]

theorem gU : Grade 1 1 m.U x := by
  refine Grade.add (Grade.sum fun i => ?_) ?_
  · bjet [u.gT i, u.gv.D u.one i]
  bjet [u.gB, u.gv]

theorem gR : Grade 1 1 m.R x := by
  have h : Grade 1 1 (fun _ => (1 : MatC)) x := Grade.const (by ugrow [])
  unfold R; bjet [h, u.gP]

theorem gRi : Grade 1 1 (fun y => (m.R y)⁻¹) x := by
  refine jet_minv u.gR.jet ?_
  refine lower_det (.of_forall ((m.R_good _).det)) ?_
  simp only [smul_zero, add_zero]
  ugrow [show Ev (‖(m.R x)⁻¹‖ ≤ 1) from .of_forall ((m.R_good _).inverse)]

theorem gH : Grade 1 1 m.H x := by
  unfold H
  bjet [u.gc0, u.gv' 0, u.gRi, u.gP.adv u.one u.gc, u.gP, u.gU, u.gγ]

theorem gF : Grade 1 1 m.F x := by
  unfold F; bjet [u.gU, u.gL, u.gH]

theorem gW : Grade 1 1 m.W x := by
  unfold W; bjet [u.gv, u.gP]

theorem ok : Ev (∀ᶠ y in 𝓝 x, m.OK y) := by
  have h : Grade 1 1 (fun y => pairing (m.l y) (m.z y)) x := jet_pairing u.axis u.gz
  have n : Ev (‖pairing (m.l x) (m.z x)‖ ≠ 0) := by ugrow [u.pair]
  filter_upwards [h.diff u.one, n, u.bg.near_det u.one.mem] with i h n d
  filter_upwards [d, h.continuousAt.eventually_ne (norm_ne_zero_iff.mp n)] with y hd ne
  exact ⟨hd.2, ne⟩

theorem core (hz : Ev (∃ z, m.z x = cv z)) (hp : Ev (m.p x = 0))
    (hs : Ev (∀ i, D i m.p x = 0)) :
    Ev (m.Core x) := by
  have dc : Ev (∀ i, DifferentiableAt ℝ (m.c i) x) :=
    eventually_all.mpr fun i => (u.gc i).diff u.one
  have dt : Ev (∀ i, DifferentiableAt ℝ (m.T i) x) :=
    eventually_all.mpr fun i => (u.gT i).diff u.one
  have dv' : Ev (∀ i, DifferentiableAt ℝ (m.v' i) x) :=
    eventually_all.mpr fun i => (u.gv' i).diff u.one
  filter_upwards [u.ok, u.one.mem, hz, u.time_ne, hp, hs, (u.bg.grade u.one).diff u.one,
    u.axis.diff u.one, u.phase.cd u.one 2, u.gp.diff u.one, dc, u.gL.diff u.one, dt,
    u.gv.diff u.one, dv', u.gP.diff u.one] with i
  exact Core.mk

end Regular
end Profile
end

/-! ## Lift of formal transport -/

namespace Profile

variable (m : Profile)

def project (b : CField) : CField := fun x => m.v x *ᵥ b x

def adjust (b : CField) : CField :=
  fun x => m.H x *ᵥ b x + ∑ i, m.v' i x *ᵥ D i b x

def evolve (b : CField) : CField :=
  fun x => adv m.c b x + m.F x *ᵥ b x

variable {m} {x : V 4}

theorem OK.prime (a : m.OK x) (b : CField) :
    m.L x *ᵥ m.project b x = m.p x • b x := by
  rw [project, mulVec_mulVec, a.Lv, smul_mulVec, one_mulVec]

theorem OK.transport (a : m.OK x)
    (dv : DifferentiableAt ℝ m.v x) {b : CField} (db : DifferentiableAt ℝ b x) :
    Carrier.transport m.g m.φ (m.project b) x =
    m.evolve b x - m.L x *ᵥ m.adjust b x := by
  change (∑ i, m.T i x *ᵥ D i (m.project b) x) + m.B x *ᵥ m.project b x = _
  unfold project
  simp only [D_mulVec dv db, mulVec_add, mulVec_mulVec, a.Tv,
    sub_mulVec, smul_mulVec, one_mulVec, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    evolve, adv, F, U, adjust, add_mulVec, sum_mulVec, mulVec_sum]
  abel

def load (m : Profile) (x) (h) := (m.c 0 x)⁻¹ • (m.T 0 x *ᵥ h)

theorem OK.v_load (a : m.OK x) (time : m.c 0 x ≠ 0) {h} (ker : m.L x *ᵥ h = 0) :
    m.v x *ᵥ m.load x h = h := by
  rw [load, mulVec_smul, mulVec_mulVec, a.vT, sub_mulVec, smul_mulVec, one_mulVec,
    ← mulVec_mulVec, ker, mulVec_zero, sub_zero, inv_smul_smul₀ time]

namespace Regular

variable [Zoom] [Early] {m : Hy Profile} {x : Hy (V 4)} (u : Regular m x)
include u

theorem load_bound {h : Hy (Ten ℂ)} (hh : ‖h‖ ≲[subp] 1) :
    ‖m.load x h‖ ≲[subp] 1 := by
  unfold load
  vgrow [hh, u.gc0.val, (u.gT 0).val, bound_mv (m.T 0 x) h]

variable {b : Hy CField} (hb : Grade 1 1 b x)
include hb

theorem gproject : Grade 1 1 (m.project b) x := by
  unfold project; bjet [hb, u.gv]

theorem gadjust : Grade 1 1 (m.adjust b) x := by
  refine Grade.add ?_ (Grade.sum fun i => ?_)
  · bjet [hb, u.gH]
  bjet [hb.D u.one i, u.gv' i]

theorem gevolve : Grade 1 1 (m.evolve b) x := by
  unfold evolve; bjet [hb, u.gF, hb.adv u.one u.gc]

end Regular
end Profile

/-! ## The energy estimate along a ray -/

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def Rate (t : ℝ) (f : ℝ → E) (a : E) (q : ℝ) :=
  HasDerivAt f (t⁻¹ • a) q

namespace Rate

variable {t q : ℝ} {f : ℝ → E} {a : E} {g : ℝ → F} {b : F}
theorem unique (ht : t ≠ 0) (h : Rate t f a q) {a'} (h' : Rate t f a' q) : a = a' :=
  smul_right_injective E (inv_ne_zero ht) (HasDerivAt.unique h h')
theorem post (h : Rate t f a q) {g : E → F} {L : E →L[ℝ] F} (k : HasFDerivAt g L (f q)) :
    Rate t (fun s => g (f s)) (L a) q := by
  unfold Rate
  rw [← map_smul]
  exact k.comp_hasDerivAt q h
theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) (h : Rate t f a q) (k : Rate t g b q) :
    Rate t (fun s => L (f s) (g s)) (L a (g q) + L (f q) b) q := by
  unfold Rate
  rw [smul_add, ← _root_.smul_apply, ← map_smul, ← map_smul]
  exact (L.hasFDerivAt.comp_hasDerivAt q h).clm_apply k

theorem smul {c : ℝ → ℝ} {d} (k : Rate t c d q) (h : Rate t f a q) :
    Rate t (fun s => c s • f s) (d • f q + c q • a) q :=
  k.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h
theorem const (e : E) : Rate t (fun _ => e) 0 q := by
  rw [Rate, smul_zero]; exact hasDerivAt_const ..
theorem add (h : Rate t f a q) {f' a'} (k : Rate t f' a' q) :
    Rate t (fun s => f s + f' s) (a + a') q := by
  rw [Rate, smul_add]; exact HasDerivAt.add h k
theorem sqrt {f : ℝ → ℝ} {a} (h : Rate t f a q) (n : f q ≠ 0) :
    Rate t (fun s => Real.sqrt (f s)) (a / (2 * Real.sqrt (f q))) q := by
  rw [Rate, smul_eq_mul, ← mul_div_assoc]; exact HasDerivAt.sqrt h n
end Rate
end

def tick (d : BeamPath) (c : Speed) (q : ℝ) :=
  rad (d.center q) * (c 0 (d.center q)).re

structure Tangent (d : BeamPath) (c : Speed) (q : ℝ) : Prop where
  ne : tick d c q ≠ 0
  real : ∀ i, (↑(c i (d.center q)).re : ℂ) = c i (d.center q)
  path : Rate (tick d c q) d.center
    (rad (d.center q) • fun i => (c i (d.center q)).re) q

theorem Tangent.rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {f : V 4 → E}
    {d : BeamPath} {c : Speed} {q : ℝ} (a : Tangent d c q)
    (h : DifferentiableAt ℝ f (d.center q)) :
    Rate (tick d c q) (fun s => f (d.center s)) (adv c f (d.center q)) q := by
  have e := a.path.post h.hasFDerivAt
  rw [fderiv_apply_eq_sum_pd] at e
  convert e using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D, Pi.smul_apply, smul_eq_mul, mul_comm, mul_smul]
  generalize rad (d.center q) • (_ : E) = v
  simpa [Complex.real_smul, a.real] using smul_assoc (c i (d.center q)).re (1 : ℂ) v

def density (d : BeamPath) (c : Speed) (σ : ℝ → ℝ) (q : ℝ) :=
  Rate (tick d c q) σ (σ q * (expandRate c (d.center q)).re) q

open scoped ComplexOrder
abbrev Medium := V 4 → MatC

structure Symmetrizer (d : BeamPath) (c : Speed) (F : Medium) (W : ℝ → MatC) (q : ℝ) : Prop where
  psd : (W q).PosSemidef
  rate : Rate (tick d c q) W (W q * F (d.center q) + (F (d.center q))ᴴ * W q) q

def Profile.weight (m : Profile) (d : BeamPath) (σ : ℝ → ℝ) (q) :=
  σ q • m.W (d.center q)

theorem Profile.Core.symmetrizer [Gravity.API] {d : BeamPath} {q} {m : Profile}
    (a : m.Core (d.center q)) (t : Tangent d m.c q)
    (p : (m.v (d.center q)).PosSemidef)
    {σ} (hs : density d m.c σ q) (hn : 0 ≤ σ q) :
    Symmetrizer d m.c m.F (m.weight d σ) q where
  psd := (a.positive p).smul hn
  rate := by
    rw [weight, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a.energy_identity,
      smul_add, add_comm, ← mul_smul]
    exact Rate.smul hs (t.rate a.dW)

def Driven (d : BeamPath) (c : Speed) (F : Medium) (b : ℝ → Ten ℂ) (q) (f) :=
  Rate (tick d c q) b (f - F (d.center q) *ᵥ b q) q

def energyRoot (W : ℝ → MatC) (b : ℝ → Ten ℂ) (q : ℝ) :=
  Real.sqrt (1 + ip (b q) (W q *ᵥ b q))

theorem Rate.mv {m n : Type} [Fintype m] [Fintype n]
    {t q : ℝ} {A : ℝ → Matrix m n ℂ} {B} {x y} (h : Rate t A B q) (k : Rate t x y q) :
    Rate t (fun s => A s *ᵥ x s) (B *ᵥ x q + A q *ᵥ y) q := h.bilinear Gaussian.mv k

namespace Symmetrizer

variable {d : BeamPath} {c : Speed} {F : Medium} {W : ℝ → MatC} {b : ℝ → Ten ℂ}
  {q : ℝ} (h : Symmetrizer d c F W q)
include h

theorem eqn {f} (g : Driven d c F b q f) :
    Rate (tick d c q) (fun s => ip (b s) (W s *ᵥ b s))
      (2 * ip (b q) (W q *ᵥ f)) q := by
  have r := Rate.bilinear ip g (h.rate.mv g)
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub,
    map_sub, _root_.sub_apply, map_add, map_add, map_sub, ip_adj,
    ip_swap f _ h.psd.1] at r
  convert r using 1
  rw [two_mul]
  abel

theorem pos : 0 < 1 + ip (b q) (W q *ᵥ b q) := add_pos_of_pos_of_nonneg zero_lt_one (ip_psd _ h.psd)

theorem sq : energyRoot W b q ^ 2 = 1 + ip (b q) (W q *ᵥ b q) :=
  Real.sq_sqrt h.pos.le

theorem root {f} (g : Driven d c F b q f) :
    Rate (tick d c q) (energyRoot W b) (ip (b q) (W q *ᵥ f) / energyRoot W b q) q := by
  have r := ((Rate.const 1).add (h.eqn g)).sqrt h.pos.ne'
  rw [zero_add, mul_div_mul_left _ _ (by norm_num)] at r
  exact r

theorem root_bound (f) :
    (ip (b q) (W q *ᵥ f) / energyRoot W b q) ^ 2 ≤ ip f (W q *ᵥ f) := by
  rw [div_pow, h.sq, div_le_iff₀ h.pos, mul_comm]
  exact (ip_cauchy _ _ h.psd).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (ip_psd _ h.psd))

end Symmetrizer

section
variable {d : BeamPath} {s t : ℝ}

private theorem lag_log (hs : s ∈ d.interval) :
    - (2 * Real.log (1 + |d.lo|)) ≤ Real.arsinh s ∧
    Real.arsinh s ≤ 2 * Real.log (1 + |d.hi|) := by
  have hi (x : ℝ) (hx : 0 ≤ x) : Real.arsinh x ≤ 2 * Real.log (1 + x) := by
    rw [← Real.exp_le_exp, Real.exp_arsinh, two_mul, Real.exp_add,
      Real.exp_log (by positivity)]
    have : Real.sqrt (1 + x ^ 2) ≤ 1 + x := (Real.sqrt_le_iff).mpr ⟨by positivity, by linarith⟩
    linarith [sq_nonneg x]
  constructor
  · rw [neg_le, ← Real.arsinh_neg]
    exact (Real.arsinh_strictMono.monotone ((neg_le_neg hs.1.le).trans (neg_le_abs _))).trans
      (hi _ (abs_nonneg _))
  · exact (Real.arsinh_strictMono.monotone (hs.2.le.trans (le_abs_self _))).trans (hi _ (abs_nonneg _))

variable {f : ℝ → ℝ} (h : ∀ q ∈ d.interval, DifferentiableAt ℝ f q)
include h

private theorem lag_ratio_lt (hs : s ∈ d.interval) (ht : t ∈ d.interval) (l : s < t) :
    ∃ q ∈ d.interval, (Real.arsinh t - Real.arsinh s) * deriv f q =
    (f t - f s) * (Real.sqrt (1 + q ^ 2))⁻¹ := by
  have c : Set.Icc s t ⊆ d.interval :=
    fun _ hq => ⟨hs.1.trans_le hq.1, hq.2.trans_lt ht.2⟩
  obtain ⟨q, hq, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) l
    (fun q hq => (h q (c hq)).continuousAt.continuousWithinAt)
    (fun q hq => (h q (c (Set.Ioo_subset_Icc_self hq))).hasDerivAt)
    Real.arsinh _ Real.continuous_arsinh.continuousOn
    (fun q _ => Real.hasDerivAt_arsinh q)
  exact ⟨q, c (Set.Ioo_subset_Icc_self hq), e⟩

private theorem lag_ratio (hs : s ∈ d.interval) (ht : t ∈ d.interval) :
    ∃ q ∈ d.interval, (Real.arsinh t - Real.arsinh s) * deriv f q =
    (f t - f s) * (Real.sqrt (1 + q ^ 2))⁻¹ := by
  rcases lt_trichotomy s t with l | rfl | l
  · exact lag_ratio_lt h hs ht l
  · exact ⟨_, hs, by simp⟩
  obtain ⟨q, hq, e⟩ := lag_ratio_lt h ht hs l
  exact ⟨q, hq, by linarith⟩
end

theorem lag_estimate [Zoom] [Depth] {d : Hy BeamPath} (a : Input d)
    {s t : Hy ℝ} (hs : Ev (s ∈ d.interval)) (ht : Ev (t ∈ d.interval))
    {f : Hy (ℝ → ℝ)}
    (h : ∀ q : Hy ℝ, Ev (q ∈ d.interval) →
    Ev (DifferentiableAt ℝ f q) ∧ (1 + |q|) * deriv f q ≲[subp] 1)
    (ini : f s ≲[subp] 1) :
    f t ≲[subp] 1 := by
  have diff : Ev (∀ q ∈ d.interval, DifferentiableAt ℝ f q) :=
    ev_forall.mpr fun q => ev_imp.mpr fun hq => (h q hq).1
  have j : Ev (∃ q ∈ d.interval, (Real.arsinh t - Real.arsinh s) * deriv f q =
    (f t - f s) * (Real.sqrt (1 + q ^ 2))⁻¹) := by
    filter_upwards [diff, hs, ht] with i diff hs ht using lag_ratio diff hs ht
  obtain ⟨q, e⟩ := ev_exists.mp j
  obtain ⟨hq, e⟩ := ev_and.mp e
  ugrow [a.right_log, a.left, hs.mono lag_log, ht.mono lag_log, (h q hq).2, e, ini]

section
variable [Zoom]

structure Clock (d : Hy BeamPath) (c : Hy Speed) (q : Hy ℝ) : Prop where
  tangent : Ev (Tangent d c q)
  tick_size : tick d c q ≐[subp] 1 + |q|

structure Stable (d : Hy BeamPath) (c : Hy Speed) (F : Hy Medium)
  (W : Hy (ℝ → MatC)) (q : Hy ℝ) : Prop extends Clock d c q where
  sym : Ev (Symmetrizer d c F W q)
  bound : ‖W q‖ ≲[subp] 1
  lower : ∀ b : Hy (Ten ℂ), ‖b‖ ^ 2 ≲[subp] ip b (W q *ᵥ b)

variable {d : Hy BeamPath} {c : Hy Speed} {F : Hy Medium}
  {W : Hy (ℝ → MatC)} {q : Hy ℝ}

theorem Clock.free (a : Clock d c q) :
    Stable d c 0 (fun _ => 1) q where
  toClock := a
  sym := .of_forall (by
    refine ⟨.one, ?_⟩
    simpa using Rate.const (t := tick d c q) (q := q) (1 : MatC))
  bound := by ugrow []
  lower b := by
    simp only [one_mulVec]
    ugrow [show Ev (‖b‖ ^ 2 ≤ ip b b) from .of_forall (norm_sq_le_ip _)]

theorem Profile.Regular.stable [Early] [Gravity.API] {m : Hy Profile}
    (u : Profile.Regular m (d.center q)) (k : Clock d m.c q)
    (a : Ev (m.Core (d.center q))) (p : Ev ((m.v (d.center q)).PosSemidef))
    {σ : Hy (ℝ → ℝ)} (r : Ev (density d m.c σ q)) (n : Ev (0 ≤ σ q)) (s : σ q ≐[subp] 1) :
    Stable d m.c m.F (m.weight d σ) q where
  toClock := k
  sym := by
    filter_upwards [a, k.tangent, p, r, n] with i a k p r n using a.symmetrizer k p r n
  bound := by
    unfold Profile.weight
    vgrow [u.gW.val, s]
  lower b := by
    simp only [Profile.weight, smul_mulVec, map_smul, smul_eq_mul]
    ugrow [Profile.Core.coercive a p u.gv.val (u.gT 0).val u.time b, s]

variable {b : Hy (ℝ → Ten ℂ)}

namespace Stable

variable (a : Stable d c F W q)
include a

theorem small {x : Hy (Ten ℂ)} (h : ‖x‖ ≲[subp] 1) :
    ip x (W q *ᵥ x) ≲[subp] 1 := by
  ugrow [bound_ip x (W q *ᵥ x), bound_mv (W q) x, a.bound, h]

theorem root_iff :
    energyRoot W b q ≲[subp] 1 ↔ ‖b q‖ ≲[subp] 1 := by
  have e : Ev (energyRoot W b q ^ 2 = 1 + ip (b q) (W q *ᵥ b q)) :=
    a.sym.mono Symmetrizer.sq
  constructor
  · intro h; ugrow [h, e, a.lower (b q)]
  · intro h; ugrow [e, a.small h]

theorem estimate {f : Hy (Ten ℂ)}
    (h : Ev (Driven d c F b q f)) (hf : ‖f‖ ≲[subp] 1) :
    Ev (DifferentiableAt ℝ (energyRoot W b) q) ∧
    (1 + |q|) * deriv (energyRoot W b) q ≲[subp] 1 := by
  have e : Ev (DifferentiableAt ℝ (energyRoot W b) q ∧
    deriv (energyRoot W b) q = (tick d c q)⁻¹ * (ip (b q) (W q *ᵥ f) / energyRoot W b q) ∧
    (ip (b q) (W q *ᵥ f) / energyRoot W b q) ^ 2 ≤ ip f (W q *ᵥ f)) := by
    filter_upwards [a.sym, h] with i j h
    exact ⟨HasDerivAt.differentiableAt (j.root h), HasDerivAt.deriv (j.root h), j.root_bound f⟩
  obtain ⟨hd, e⟩ := ev_and.mp e
  exact ⟨hd, by ugrow [e, a.tick_size, a.small hf]⟩

end Stable

theorem driven_estimate [Depth] (a : Input d)
    (s : ∀ q : Hy ℝ, Ev (q ∈ d.interval) → Stable d c F W q)
    (g : ∀ q : Hy ℝ, Ev (q ∈ d.interval) →
    ∃ f : Hy (Ten ℂ), Ev (Driven d c F b q f) ∧ ‖f‖ ≲[subp] 1)
    (ini : ‖b (d.x 0)‖ ≲[subp] 1)
    (hq : Ev (q ∈ d.interval)) : ‖b q‖ ≲[subp] 1 := by
  have e := (ev_and.mp a.event).2
  refine (s q hq).root_iff.mp (lag_estimate a e hq ?_ ((s _ e).root_iff.mpr ini))
  intro q hq
  obtain ⟨_, h, n⟩ := g q hq
  exact (s q hq).estimate h n
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem jet_continue {b : Budget} {x : Hy E} {A : Hy ℝ}
    {f : Hy (E → F)} {g : Hy (E → E →L[ℝ] F)}
    (d : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (g y) y)) (h : ‖f x‖ ≲[b] A)
    (s : ∀ k : ℕ, JetAt b k A f x → JetAt b k A g x) :
    AllJetAt b A f x := by
  intro k; induction k with
  | zero =>
      refine JetAt.of_order_zero ?_ h
      filter_upwards [d] with i d
      obtain ⟨u, n, p⟩ := d.exists_mem
      exact contDiffAt_zero.mpr ⟨u, n, fun _ hy => (p _ hy).continuousAt.continuousWithinAt⟩
  | succ k ih => exact JetAt.of_hasFDerivAt (s k ih) h d

private def stripe : E →L[ℝ] V 4 →L[ℝ] E :=
  ContinuousLinearMap.smulRightL ℝ _ _ (ContinuousLinearMap.proj 0)

private theorem stripe_deriv (x : V 4) (r : ℝ) {b : ℝ → E} {v y}
    (h : HasDerivAt b v ((x + r • y) 0)) :
    HasFDerivAt (fun z => b ((x + r • z) 0)) (stripe (r • v)) y := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  convert h.hasFDerivAt.comp y (((r • L).hasFDerivAt).const_add (x 0)) using 1
  · rfl
  ext z
  change z 0 • r • v = (r * z 0) • v
  rw [mul_smul, smul_comm]
end

def evolve (c : Speed) (F : Medium) (b : CField) (x) :=
  adv c b x + F x *ᵥ b x

section
variable [Zoom] [Depth]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Mild (d : Hy BeamPath) (f : Hy (V 4 → E)) :=
  ∀ x : Hy (V 4), OnTube d x → Grade 1 1 f x

structure Rails (d : Hy BeamPath) : Prop extends Input d where
  center_jet {x : Hy (V 4)} : OnTube d x →
    Grade 1 (rad x) (fun y => d.center (y 0)) x

structure Cruise (d : Hy BeamPath) (c : Hy Speed) (F : Hy Medium) : Prop extends Rails d where
  speed_jet (i : Ix) : Mild d (c i)
  coeff : Mild d F
  weight : ∃ W : Hy (ℝ → MatC), ∀ q : Hy ℝ, Ev (q ∈ d.interval) → Stable d c F W q

variable {d : Hy BeamPath} {c : Hy Speed} {F : Hy Medium}
  {x : Hy (V 4)} {q : Hy ℝ}

theorem Cruise.clock (a : Cruise d c F) (hq : Ev (q ∈ d.interval)) : Clock d c q :=
  let ⟨_, s⟩ := a.weight
  (s q hq).toClock

variable [Early] [Slow]

theorem Rails.on_center (a : Rails d) (s : OnTube d x) {A : Hy ℝ} {f : Hy (V 4 → E)}
    (hf : Grade 1 A f (d.center (x 0))) :
    Grade 1 A (fun y => f (d.center (y 0))) x := by
  refine hf.plot (a.toInput.ctr s.time).one (w := fun y => d.center ((x + (1 * rad x) • y) 0))
    (.of_forall (by simp)) ?_
  have h : Grade 1 (rad x) (fun y => d.center (y 0) - d.center (x 0)) x := by
    bjet [a.center_jet s, (a.center_jet s).val]
  exact h.mono (by ugrow [s.near_rad.2])

namespace Cruise

variable (a : Cruise d c F)
include a

theorem tick_jet (s : OnTube d x) :
    Grade 1 (rad x)⁻¹ (fun y => (tick d c (y 0))⁻¹) x := by
  let t := a.toInput.ctr s.time
  have h : Grade 1 (rad x) (fun y => tick d c (y 0)) x := by
    unfold tick
    bjet [a.toRails.on_center s t.one.rad_grade, a.toRails.on_center s (a.speed_jet 0 _ t), s.near_rad.2]
  have e : tick d c ((x + (1 * rad x) • (0 : V 4)) 0) ≐[subp] rad x := by
    simp only [smul_zero, add_zero]
    ugrow [(a.clock s.time).tick_size, a.radius s.time, s.near_rad.2]
  bjet [h, e, s.one.rad_pos]

theorem mild {b : Hy CField} (h : Mild d b) :
    Mild d (evolve c F b) := by
  intro x s
  unfold evolve
  bjet [(h _ s).adv s.one (fun i => a.speed_jet i _ s), a.coeff _ s, h _ s]

theorem extension {b : Hy (ℝ → Ten ℂ)} {f : Hy CField} (hf : Mild d f)
    (hb : Ev (∀ q ∈ d.interval, Driven d c F b q (f (d.center q))))
    (ini : ‖b (d.x 0)‖ ≲[subp] 1) :
    Mild d (fun y => b (y 0)) := by
  intro x s
  have v : ‖b (x 0)‖ ≲[subp] 1 := by
    obtain ⟨_, w⟩ := a.weight
    exact driven_estimate a.toInput w (fun q hq =>
        ⟨_, ev_imp.mp (hb.all q) hq, (hf _ (a.toInput.ctr hq)).val⟩) ini s.time
  let g : Hy CField := fun y => (1 * rad x) • (tick d c (y 0))⁻¹ •
    (f (d.center (y 0)) - F (d.center (y 0)) *ᵥ b (y 0))
  refine jet_continue (g := fun y => stripe (g (x + (1 * rad x) • y))) ?_ (by simpa) ?_
  · filter_upwards [hb, s.time] with i hb t
    have h : ContinuousAt (fun y => (x + (1 * rad x) • y) 0) 0 := by fun_prop
    filter_upwards [h.eventually (isOpen_Ioo.mem_nhds (by simp only [smul_zero, add_zero]; exact t))] with y hy
    exact stripe_deriv _ _ (hb _ hy)
  · intro k ih
    apply JetAt.map stripe
    let t := a.toInput.ctr s.time
    dsimp only [g]
    have pk : subp.PowClosed k := .const k
    have j := (a.toRails.on_center s (a.coeff _ t) k).bilinear mv ih pk
    have e := (a.toRails.on_center s (hf _ t) k).sub (j.mono (by ugrow []))
    have r : ‖1 * rad x‖ ≲[subp] rad x := by ugrow []
    exact ((JetAt.const r).smul ((a.tick_jet s k).smul e pk) pk).mono (by ugrow [])

omit a [Zoom] [Depth] [Early] [Slow] in
private theorem path_ode {d : BeamPath} {c : Speed} {F : Medium} {f : CField}
    (evt : d.x 0 ∈ d.interval)
    (h : ∀ q ∈ d.interval, ContinuousAt (fun s => (tick d c s)⁻¹) q ∧
    ContinuousAt (fun s => F (d.center s)) q ∧ ContinuousAt (fun s => f (d.center s)) q)
    (v : Ten ℂ) :
    ∃ b, b (d.x 0) = v ∧ ∀ q ∈ d.interval, Driven d c F b q (f (d.center q)) := by
  let A := fun s => (-(tick d c s)⁻¹) • mv (F (d.center s))
  let g := fun s => (tick d c s)⁻¹ • f (d.center s)
  have ha : ContinuousOn A d.interval := by
    intro s hs
    obtain ⟨t, hf, _⟩ := h s hs
    exact (t.neg.smul (mv.continuous.continuousAt.comp hf)).continuousWithinAt
  have hg : ContinuousOn g d.interval :=
    fun _ hs => ((h _ hs).1.smul (h _ hs).2.2).continuousWithinAt
  obtain ⟨b, ini, o⟩ := exists_linear_ode isPreconnected_Ioo ha hg evt v
  refine ⟨b, ini, fun q hq => ?_⟩
  have db := (o q hq).hasDerivAt (isOpen_Ioo.mem_nhds hq)
  dsimp only [A, g] at db
  rw [_root_.smul_apply, neg_smul, add_comm, ← sub_eq_add_neg, ← smul_sub] at db
  exact db

/-- Solve on the central ray; extend constantly in space. -/
theorem central {f : Hy CField} (hf : Mild d f) {v : Hy (Ten ℂ)} (hv : ‖v‖ ≲[subp] 1) :
    ∃ B : Hy CField, Mild d B ∧ Ev (B d.x = v) ∧
    Ev (∀ q ∈ d.interval, evolve c F B (d.center q) = f (d.center q)) := by
  have h : Ev (∀ q ∈ d.interval, ContinuousAt (fun s => (tick d c s)⁻¹) q ∧
      ContinuousAt (fun s => F (d.center s)) q ∧ ContinuousAt (fun s => f (d.center s)) q) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    let t := a.toInput.ctr hq
    filter_upwards [(a.tick_jet t).diff t.one, (a.coeff _ t).diff t.one, (hf _ t).diff t.one,
      (a.clock hq).tangent] with i z f g k
    have p := HasDerivAt.continuousAt k.path
    exact ⟨z.continuousAt.comp p, f.continuousAt.comp p, g.continuousAt.comp p⟩
  have j : Ev (∃ b, b (d.x 0) = v ∧ ∀ q ∈ d.interval, Driven d c F b q (f (d.center q))) := by
    filter_upwards [h, a.event] with i h e using path_ode e.2 h v
  obtain ⟨b, j⟩ := ev_exists.mp j
  obtain ⟨ini, o⟩ := ev_and.mp j
  have m := a.extension hf o (by vgrow [ini, hv])
  refine ⟨_, m, ini, ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_⟩
  let t := a.toInput.ctr hq
  filter_upwards [(a.clock hq).tangent, (m _ t).diff t.one, ev_imp.mp (o.all q) hq] with i k db eq
  rw [evolve, Rate.unique k.ne (k.rate db) eq]
  exact sub_add_cancel ..

end Cruise
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Probe.Gaussian
