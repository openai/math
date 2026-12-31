module

public import OAI.Analysis.VectorCalculus.ScopedInstances
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.VectorCalculus.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set _root_.MeasureTheory Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace TerminalTrace.Carleman
open scoped FastVector

/-! ## Smooth fields on the unit time slab -/

abbrev Z := ℝ × R3

def On (z : Z) : Prop := z.1 ∈ Icc (0 : ℝ) 1

/-- Smooth fields: smoothness required at every point of the slab. -/
structure Field (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : Z → E
  smooth {z : Z} : On z → ContDiffAt ℝ ∞ toFun z

namespace Field
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : CoeFun (Field E) (fun _ => Z → E) := ⟨toFun⟩

theorem diff (f : Field E) {z : Z} (hz : On z) : DifferentiableAt ℝ f z :=
  (f.smooth hz).differentiableAt (by simp)

def d (f : Field E) (z : Z) : Z →L[ℝ] E := fderiv ℝ f z

def K (c : E) : Field E :=
  ⟨fun _ => c, fun _ => contDiffAt_const⟩
instance : Add (Field E) :=
  ⟨fun f g => ⟨fun z => f z + g z, fun h => (f.smooth h).add (g.smooth h)⟩⟩
instance : Sub (Field E) :=
  ⟨fun f g => ⟨fun z => f z - g z, fun h => (f.smooth h).sub (g.smooth h)⟩⟩
instance : SMul (Field ℝ) (Field E) :=
  ⟨fun f g => ⟨fun z => f z • g z, fun h => (f.smooth h).smul (g.smooth h)⟩⟩
instance : Mul (Field ℝ) := ⟨(· • ·)⟩

def pair (f g : Field R3) : Field ℝ :=
  ⟨fun z => ⟪f z, g z⟫, fun h => (f.smooth h).inner ℝ (g.smooth h)⟩

/-- Differentiate `f` in the direction field `g`. -/
def dir (f : Field E) (g : Field Z) : Field E :=
  ⟨fun z => f.d z (g z),
    fun h => ((f.smooth h).fderiv_right (by simp)).clm_apply (g.smooth h)⟩

theorem K_eval (c : E) (z : Z) : K c z = c := rfl
theorem add_eval (f g : Field E) (z : Z) : (f + g) z = f z + g z := rfl
theorem sub_eval (f g : Field E) (z : Z) : (f - g) z = f z - g z := rfl
theorem mul_eval (f g : Field ℝ) (z : Z) : (f * g) z = f z * g z := rfl
theorem pair_eval (f g : Field R3) (z : Z) : pair f g z = ⟪f z, g z⟫ := rfl

variable {z : Z}

theorem d_K (c : E) (v : Z) : (K c).d z v = 0 :=
  (DFunLike.congr_fun (fderiv_const_apply (𝕜 := ℝ) (x := z) c) v :)

variable (hz : On z)
include hz

theorem d_add (f g : Field E) (v : Z) :
    (f + g).d z v = f.d z v + g.d z v :=
  (DFunLike.congr_fun (fderiv_fun_add (f.diff hz) (g.diff hz)) v :)

theorem d_sub (f g : Field E) (v : Z) :
    (f - g).d z v = f.d z v - g.d z v :=
  (DFunLike.congr_fun (fderiv_fun_sub (f.diff hz) (g.diff hz)) v :)

theorem d_smul (f : Field ℝ) (g : Field E) (v : Z) :
    (f • g).d z v = f z • g.d z v + f.d z v • g z :=
  (DFunLike.congr_fun (fderiv_fun_smul (f.diff hz) (g.diff hz)) v :)

theorem d_mul (f g : Field ℝ) (v : Z) :
    (f * g).d z v = f z * g.d z v + f.d z v * g z := d_smul hz f g v

theorem d_pair (f g : Field R3) (v : Z) :
    (pair f g).d z v = ⟪f z, g.d z v⟫ + ⟪f.d z v, g z⟫ :=
  (fderiv_inner_apply ℝ (f.diff hz) (g.diff hz) v :)

/-- Commuting derivatives along a field and a constant direction. -/
theorem d_dir (f : Field E) (g : Field Z) (v : Z) :
    (dir f g).d z v = f.d z (g.d z v) + (dir f (K v)).d z (g z) := by
  have h := f.smooth hz
  have h' := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have formula (a : Field Z) (b : Z) :
      (dir f a).d z b = f.d z (a.d z b) + fderiv ℝ (fderiv ℝ f) z b (a z) :=
    (DFunLike.congr_fun (fderiv_clm_apply h' (a.diff hz)) b :)
  rw [formula, formula, d_K, K_eval, map_zero, zero_add,
    (h.isSymmSndFDerivAt (by simp)).eq]

end Field

open Carleman.Field
def τ : Z := (1, 0)
def axis (i : Fin 3) : Z := (0, unitVec i)

def dx (w : Field R3) (i : Fin 3) : Field R3 := w.dir (K (axis i))

def N (w : Field R3) : Field ℝ := pair w w

theorem N_eval (w : Field R3) (z : Z) : N w z = ‖w z‖ ^ 2 :=
  real_inner_self_eq_norm_sq _

theorem d_N {z : Z} (hz : On z) (w : Field R3) (v : Z) :
    (N w).d z v = 2 * ⟪w z, w.d z v⟫ := by
  rw [N, d_pair hz, real_inner_comm (w.d z v), two_mul]

/-- Gradient square. -/
def G (w : Field R3) : Field ℝ :=
  ⟨fun z => ∑ i, N (dx w i) z, fun h => ContDiffAt.sum fun i _ => (N (dx w i)).smooth h⟩

theorem G_eval (w : Field R3) (z : Z) : G w z = ∑ i, N (dx w i) z := rfl

theorem d_G {z : Z} (hz : On z) (w : Field R3) (v : Z) :
    (G w).d z v = ∑ i, (N (dx w i)).d z v := by
  have h := fderiv_fun_sum (u := Finset.univ) (fun i _ => (N (dx w i)).diff hz)
  exact (DFunLike.congr_fun h v).trans (sum_apply ..)

def div (f : Fin 3 → Field ℝ) (z : Z) : ℝ :=
  ∑ i, (f i).d z (axis i)

def lapX (w : Field R3) (z : Z) : R3 :=
  ∑ i, (dx w i).d z (axis i)

theorem sum_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Field E) (z : Z) (x : R3) :
    ∑ i, x i • f.d z (axis i) = f.d z (0, x) := by
  simp_rw [← map_smul, ← map_sum]
  congr 1
  exact Prod.ext (by simp [axis, Prod.fst_sum]) (by simp [axis, Prod.snd_sum, sum_unitVec])

/-! ## Weight -/

-- Explicit: avoid a Lean compiler ExplicitBoxing panic.
noncomputable def X : Field R3 := ⟨Prod.snd, fun _ => contDiffAt_snd⟩

theorem X_eval (z : Z) : X z = z.2 := rfl

theorem d_X (z v : Z) : X.d z v = v.2 :=
  (DFunLike.congr_fun (fderiv_snd (𝕜 := ℝ) (p := z)) v :)

def profile (u : ℝ) : ℝ :=
  Real.exp (2 * u) * Real.smoothTransition (u - 1)

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  (contDiff_const.mul contDiff_id).exp.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

def defect (u : ℝ) : ℝ := deriv profile u - 2 * profile u

def ramp (κ t : ℝ) : ℝ :=
  (Real.exp (κ * (t - 1)) - Real.exp (-κ)) / κ

/-- `e` is chosen to aim the weight at a bubble; `a`, `κ` large depending
on M; R ≥ 1, to be chosen large in terms of M and δ. All choices in `backward`. -/
structure Parameters where
  M : ℝ
  δ : ℝ
  R : ℝ
  e : R3
  a : ℝ
  κ : ℝ
  hM : 0 < M
  hδ : 0 < δ
  hR : 1 ≤ R
  he : ‖e‖ = 1
  ha : 10 * (M + 1) ^ 2 ≤ a
  hκ : 100 * a ≤ κ

namespace Parameters

variable (p : Parameters)

theorem a_large : 2 ≤ p.a :=
  le_trans (by nlinarith only [p.hM]) p.ha
theorem κ_large : 1 ≤ p.κ := by linarith only [p.hκ, p.a_large]

def b : Field ℝ :=
  ⟨fun z => p.R * ramp p.κ z.1, fun _ => by unfold ramp; fun_prop⟩

def b' : Field ℝ :=
  ⟨fun z => p.R * Real.exp (p.κ * (z.1 - 1)), fun _ => by fun_prop⟩

theorem slope (t : ℝ) :
    HasDerivAt (fun t => Real.exp (p.κ * (t - 1)))
      (Real.exp (p.κ * (t - 1)) * p.κ) t := by
  simpa only [mul_one] using (((hasDerivAt_id' t).sub_const 1).const_mul p.κ).exp

theorem d_b (z v : Z) : p.b.d z v = p.b' z * v.1 := by
  have hr : HasDerivAt (ramp p.κ) (Real.exp (p.κ * (z.1 - 1))) z.1 := by
    simpa only [mul_div_cancel_right₀ _ (zero_lt_one.trans_le p.κ_large).ne'] using!
      ((p.slope z.1).sub_const (Real.exp (-p.κ))).div_const p.κ
  have h := (hr.const_mul p.R).comp_hasFDerivAt (𝕜 := ℝ) z hasFDerivAt_fst
  exact (DFunLike.congr_fun h.fderiv v :)

theorem d_b' (z v : Z) : p.b'.d z v = p.b' z * p.κ * v.1 := by
  have h := ((p.slope z.1).const_mul p.R).comp_hasFDerivAt (𝕜 := ℝ) z hasFDerivAt_fst
  rw [← mul_assoc p.R _ p.κ] at h
  exact (DFunLike.congr_fun h.fderiv v :)

def s : Field ℝ := pair (K p.e) X - K p.δ
def φ : Field ℝ := p.b * p.s - K (p.a / 2) * N X
/-- Spatial gradient of φ. -/
def g : Field R3 := p.b • K p.e - K p.a • X
def D : Field Z :=
  ⟨fun z => (1, (2 : ℝ) • p.g z),
    fun h => contDiffAt_const.prodMk ((contDiffAt_const (c := (2 : ℝ))).smul (p.g.smooth h))⟩
/-- Potential, transport derivative of φ. -/
def V : Field ℝ := p.b' * p.s + K 2 * N p.g
/-- Spatial gradient of V. -/
def h : Field R3 := p.b' • K p.e - K (4 * p.a) • p.g

def weight : Field ℝ :=
  ⟨fun z => profile (p.φ z), fun h => profile_smooth.contDiffAt.comp _ (p.φ.smooth h)⟩

theorem s_eval (z : Z) : p.s z = ⟪p.e, z.2⟫ - p.δ := rfl
theorem φ_eval (z : Z) :
    p.φ z = p.b z * p.s z - p.a / 2 * ‖z.2‖ ^ 2 := by
  rw [← X_eval z, ← N_eval]; rfl
theorem g_eval (z : Z) :
    p.g z = p.b z • p.e - p.a • z.2 := rfl
theorem D_eval (z : Z) : p.D z = (1, (2 : ℝ) • p.g z) := rfl
theorem V_eval (z : Z) :
    p.V z = p.b' z * p.s z + 2 * ‖p.g z‖ ^ 2 := by
  rw [← N_eval]; rfl
theorem h_eval (z : Z) :
    p.h z = p.b' z • p.e - (4 * p.a) • p.g z := rfl
theorem weight_eval (z : Z) : p.weight z = profile (p.φ z) := rfl

/-- Time derivative of the potential. -/
def Vt (z : Z) : ℝ :=
  p.κ * p.b' z * p.s z + 4 * p.b' z * ⟪p.g z, p.e⟫

variable {z : Z}

theorem d_s (hz : On z) (v : Z) :
    p.s.d z v = ⟪p.e, v.2⟫ := by
  simp [s, d_sub hz, d_pair hz, d_K, d_X, K_eval]

theorem d_g (hz : On z) (v : Z) :
    p.g.d z v = (p.b' z * v.1) • p.e - p.a • v.2 := by
  simp [g, d_sub hz, d_smul hz, d_K, d_b, K_eval, d_X]

theorem d_φ (hz : On z) (v : Z) :
    p.φ.d z v = p.b' z * p.s z * v.1 + ⟪p.g z, v.2⟫ := by
  rw [φ, d_sub hz, d_mul hz, d_mul hz, d_N hz, d_X, d_s _ hz, d_b, d_K, K_eval, X_eval,
    g_eval, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  ring

theorem d_V (hz : On z) (v : Z) :
    p.V.d z v = p.Vt z * v.1 + ⟪p.h z, v.2⟫ := by
  rw [V, d_add hz, d_mul hz, d_mul hz, d_N hz, d_s _ hz, d_g _ hz, d_b', d_K, K_eval,
    Vt, h_eval, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem d_g_axis (hz : On z) (i : Fin 3) :
    p.g.d z (axis i) = -p.a • unitVec i := by simp [d_g _ hz, axis]

theorem d_h_axis (hz : On z) (i : Fin 3) :
    p.h.d z (axis i) = (4 * p.a ^ 2) • unitVec i := by
  rw [h, d_sub hz, d_smul hz, d_smul hz, d_b', d_K, d_K, d_g_axis _ hz]
  simp [axis, K_eval, smul_smul, sq, mul_assoc]

theorem d_D_axis (hz : On z) (i : Fin 3) :
    p.D.d z (axis i) = (-(2 * p.a)) • axis i := by
  have f := (hasFDerivAt_const (1 : ℝ) z).prodMk
    ((p.g.diff hz).hasFDerivAt.const_smul (2 : ℝ))
  have eq : p.D.d z (axis i) = (0, (2 : ℝ) • p.g.d z (axis i)) :=
    (DFunLike.congr_fun f.fderiv (axis i) :)
  rw [eq, d_g_axis _ hz]
  simp [axis, smul_smul]

theorem d_weight (hz : On z) (v : Z) :
    p.weight.d z v = deriv profile (p.φ z) * p.φ.d z v := by
  have f := ((profile_smooth.differentiable (by simp)) (p.φ z)).hasDerivAt
  have h := f.comp_hasFDerivAt z (p.φ.diff hz).hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv v :)

theorem unit (x : R3) (i : Fin 3) : ⟪x, unitVec i⟫ = x i :=
  (dot_eq_inner ..).symm.trans (dot_unitVec_right ..)

theorem d_weight_D (hz : On z) :
    p.weight.d z (p.D z) = deriv profile (p.φ z) * p.V z := by
  rw [d_weight _ hz, d_φ _ hz, D_eval]
  simp only [V_eval, mul_one, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem d_weight_axis (hz : On z) (i : Fin 3) :
    p.weight.d z (axis i) = deriv profile (p.φ z) * p.g z i := by
  simp [d_weight _ hz, d_φ _ hz, axis, unit]

theorem d_V_D (hz : On z) :
    p.V.d z (p.D z) = p.Vt z + 2 * ⟪p.g z, p.h z⟫ := by
  simp [d_V _ hz, D_eval, real_inner_smul_right, real_inner_comm (p.h z)]

theorem d_V_axis (hz : On z) (i : Fin 3) :
    p.V.d z (axis i) = p.h z i := by
  simp [d_V _ hz, axis, unit]

theorem split_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Field E) :
    f.d z (p.D z) = f.d z τ + (2 : ℝ) • f.d z (0, p.g z) := by
  rw [← map_smul, ← map_add, D_eval]
  simp [τ]

/-! ## Stress and energy -/

variable (w : Field R3)

def B : Field R3 := w.dir p.D + p.V • w

def stress (i : Fin 3) : Field ℝ :=
  K 2 * pair (dx w i) (p.B w) - pair p.h (K (unitVec i)) * N w

def H (j : ℝ) : Field ℝ := G w - (p.V + K j) * N w

def energy (j : ℝ) : Field ℝ := p.weight * p.H w j

def flux (j : ℝ) (i : Fin 3) : Field ℝ :=
  p.weight * p.stress w i - K 2 * pair p.g (K (unitVec i)) * p.energy w j

theorem H_eval (j : ℝ) (z : Z) :
    p.H w j z = G w z - (p.V z + j) * N w z := rfl
theorem energy_eval (j : ℝ) (z : Z) :
    p.energy w j z = p.weight z * p.H w j z := rfl

theorem B_eval :
    p.B w z = w.d z τ + (2 : ℝ) • w.d z (0, p.g z) + p.V z • w z := by
  rw [← split_D]; rfl

theorem d_B (hz : On z) (i : Fin 3) :
    (p.B w).d z (axis i) =
      (-(2 * p.a)) • dx w i z + (dx w i).d z (p.D z) +
      (p.V z • dx w i z + p.h z i • w z) := by
  rw [B, d_add hz, d_dir hz, d_D_axis _ hz, map_smul, d_smul hz, d_V_axis _ hz]
  rfl

theorem d_stress (hz : On z) (i : Fin 3) :
    (p.stress w i).d z (axis i) =
      (N (dx w i)).d z (p.D z) +
        2 * ⟪(dx w i).d z (axis i), p.B w z⟫ +
        (2 * p.V z - 4 * p.a) * N (dx w i) z - 4 * p.a ^ 2 * N w z := by
  have dwi : w.d z (axis i) = dx w i z := rfl
  simp only [stress, d_sub hz, d_mul hz, d_pair hz, d_K, pair_eval, K_eval, d_N hz, dwi,
    d_h_axis _ hz, d_B _ _ hz, inner_add_right, real_inner_smul_right,
    real_inner_smul_left, N_eval, real_inner_self_eq_norm_sq,
    unit (p.h z), norm_unitVec, inner_zero_right, real_inner_comm (w z)]
  ring

theorem div_stress (hz : On z) :
    div (p.stress w) z =
      (G w).d z (p.D z) +
        2 * ⟪lapX w z, p.B w z⟫ +
        (2 * p.V z - 4 * p.a) * G w z - 12 * p.a ^ 2 * N w z := by
  simp only [div, p.d_stress w hz, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← d_G hz, ← Finset.mul_sum, ← sum_inner, lapX, ← Finset.mul_sum, G_eval]
  congr 1
  simp
  ring

theorem g_stress :
    ∑ i, p.g z i * p.stress w i z =
      2 * ⟪w.d z (0, p.g z), p.B w z⟫ - ⟪p.g z, p.h z⟫ * N w z := by
  have rhs := dot_eq_inner (p.g z) (p.h z)
  rw [← sum_d, sum_inner, Finset.mul_sum, ← rhs, dot, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have dwi : w.d z (axis i) = dx w i z := rfl
  rw [real_inner_smul_left, dwi, stress, sub_eval, mul_eval, mul_eval, pair_eval, pair_eval,
    K_eval, K_eval, unit]
  ring

variable (j : ℝ)

theorem d_flux (hz : On z) (i : Fin 3) :
    (p.flux w j i).d z (axis i) =
      p.weight z * (p.stress w i).d z (axis i) +
        deriv profile (p.φ z) * (p.g z i * p.stress w i z) +
        2 * p.a * p.energy w j z -
        2 * (p.g z i • (p.energy w j).d z (axis i)) := by
  simp only [flux, d_sub hz, d_mul hz, d_K, d_pair hz, d_weight_axis _ hz, d_g_axis _ hz,
    K_eval, mul_eval, pair_eval, unit (p.g z), real_inner_smul_left, inner_zero_right,
    real_inner_self_eq_norm_sq, norm_unitVec, smul_eq_mul]
  ring

theorem div_flux (hz : On z) :
    div (p.flux w j) z =
      p.weight z * div (p.stress w) z +
        deriv profile (p.φ z) * (∑ i, p.g z i * p.stress w i z) +
        6 * p.a * p.energy w j z +
        (p.energy w j).d z τ - (p.energy w j).d z (p.D z) := by
  simp only [div, p.d_flux w j hz, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sum_d, split_D]
  simp
  ring

/-! ## Balance identity -/

/-- Paired with B: B - A = (∂t - Δ)w - jw. -/
def A (z : Z) : R3 :=
  lapX w z + (2 : ℝ) • w.d z (0, p.g z) + (p.V z + j) • w z

/-- (∂t - Δ)V - 6a(V+j). -/
def gain (z : Z) : ℝ :=
  p.Vt z - 12 * p.a ^ 2 - 6 * p.a * (p.V z + j)

def bulk (z : Z) : ℝ :=
  -(2 * p.a * G w z) - p.gain j z * N w z - 2 * ⟪p.A w j z, p.B w z⟫

/-- VH - g dotted with stress. Multiplied by cutoff defect in balance. -/
def fringe (z : Z) : ℝ :=
  p.V z * p.H w j z -
    (2 * ⟪w.d z (0, p.g z), p.B w z⟫ - ⟪p.g z, p.h z⟫ * N w z)

theorem bulk_eq (hz : On z) :
    p.bulk w j z =
      (p.H w j).d z (p.D z) - 6 * p.a * p.H w j z -
      div (p.stress w) z + 2 * p.fringe w j z := by
  have dw : w.d z (p.D z) = p.B w z - p.V z • w z := by
    rw [B_eval, add_sub_cancel_right, split_D]
  rw [bulk, gain, A, inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left,
    div_stress _ _ hz, fringe, H_eval,
    H, d_sub hz, d_mul hz, d_add hz, d_K, d_V_D _ hz, d_N hz,
    dw, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ← N_eval, add_eval, K_eval]
  ring

/-- Local Carleman identity. `bulk` has good sign in the application;
`fringe` will only cost polynomially. -/
theorem balance (hz : On z) :
    (p.energy w j).d z τ - div (p.flux w j) z =
      p.weight z * p.bulk w j z + defect (p.φ z) * p.fringe w j z := by
  have hf : p.fringe w j z = p.V z * p.H w j z - ∑ i, p.g z i * p.stress w i z := by
    rw [g_stress, fringe]
  rw [div_flux _ _ _ hz, bulk_eq _ _ _ hz, hf, defect, ← weight_eval,
    energy_eval, energy, d_mul hz _ _ (p.D z), d_weight_D _ hz]
  ring

end Parameters

/-! ## Slices and spatial derivatives -/

namespace Field
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : Field E) {t : ℝ}

def slice (t : ℝ) (x : R3) : E := f (t, x)

theorem slice_smooth (ht : t ∈ Icc (0 : ℝ) 1) : ContDiff ℝ ∞ (f.slice t) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (f.smooth (z := (t, x)) ht).comp _ (contDiffAt_const.prodMk contDiffAt_id)

theorem slice_pd (ht : t ∈ Icc (0 : ℝ) 1) (x : R3) (i : Fin 3) :
    partialDeriv i (f.slice t) x = f.d (t, x) (axis i) := by
  have h := (f.diff (z := (t, x)) ht).hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id _))
  exact (DFunLike.congr_fun h.fderiv (unitVec i) :)

theorem time_deriv (ht : t ∈ Icc (0 : ℝ) 1) (x : R3) :
    HasDerivAt (fun t => f (t, x)) (f.d (t, x) τ) t :=
  (f.diff (z := (t, x)) ht).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

end Field

section
variable (w : Field R3) {z : Z}

theorem slice_lap (hz : On z) :
    coordLaplacian (w.slice z.1) z.2 = lapX w z := by
  apply Finset.sum_congr rfl
  intro i _
  have hi : partialDeriv i (w.slice z.1) = (dx w i).slice z.1 :=
    funext fun x => w.slice_pd hz x i
  rw [hi, Field.slice_pd _ hz]

theorem G_nonneg (z : Z) : 0 ≤ G w z := by
  simp only [G_eval, N_eval]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

def gradNorm (z : Z) : ℝ := ‖fderiv ℝ (w.slice z.1) z.2‖

theorem G_both (hz : On z) :
    G w z ≤ 3 * gradNorm w z ^ 2 ∧ gradNorm w z ^ 2 ≤ 3 * G w z := by
  let F := fderiv ℝ (w.slice z.1) z.2
  have hi (i : Fin 3) : dx w i z = F (unitVec i) :=
    (w.slice_pd hz _ _).symm
  change G w z ≤ 3 * ‖F‖ ^ 2 ∧ ‖F‖ ^ 2 ≤ _
  simp only [G_eval, N_eval, hi]
  constructor
  · have each (i : Fin 3) : ‖F (unitVec i)‖ ^ 2 ≤ ‖F‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa using F.le_opNorm (unitVec i)) _
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  · apply (pow_le_pow_left₀ (norm_nonneg _) (norm_mat_le F) 2).trans
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1)
      (fun i => ‖F (unitVec i)‖)

public structure Bound (M : ℝ) (u ut : R3) (g : ℝ) (l : R3) : Prop where
  norm : ‖u‖ ≤ M
  dt : ‖ut‖ ≤ M
  grad : g ≤ M
  parabolic : ‖ut - l‖ ≤ M * (‖u‖ + g)

/-- Pointwise bounds for spatial slice `u` with time derivative `ut`
(required on the exterior part of the slab). -/
@[expose] public def ParabolicAt (M : ℝ) (u : R3 → R3) (x ut : R3) : Prop :=
  Bound M (u x) ut ‖fderiv ℝ u x‖ (coordLaplacian u x)

abbrev Control (M : ℝ) (z : Z) :=
  Bound M (w z) (w.d z τ) (gradNorm w z) (lapX w z)

end

/-! ## Weight cutoff -/

theorem profile_zero {u : ℝ} (hu : u ≤ 1) : profile u = 0 := by
  rw [profile, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), mul_zero]

theorem profile_high {u : ℝ} (hu : 2 ≤ u) : profile u = Real.exp (2 * u) := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem defect_low {u : ℝ} (hu : u < 1) : defect u = 0 := by
  have h := Filter.eventuallyEq_of_mem (gt_mem_nhds hu)
    (show EqOn profile (fun _ => 0) (Iio 1) from fun _ hx => profile_zero (le_of_lt hx))
  rw [defect, h.deriv_eq, deriv_const, profile_zero hu.le, mul_zero, sub_zero]

theorem exponential (u : ℝ) :
    HasDerivAt (fun t => Real.exp (2 * t)) (Real.exp (2 * u) * 2) u := by
  simpa using ((hasDerivAt_id' u).const_mul 2).exp

theorem defect_high {u : ℝ} (hu : 2 < u) : defect u = 0 := by
  have h := Filter.eventuallyEq_of_mem (lt_mem_nhds hu)
    (show EqOn profile (fun t => Real.exp (2 * t)) (Ioi 2) from
      fun _ hx => profile_high (le_of_lt hx))
  rw [defect, h.deriv_eq, (exponential u).deriv, profile_high hu.le, mul_comm, sub_self]

theorem defect_nonneg (u : ℝ) : 0 ≤ defect u := by
  let f (t : ℝ) := Real.smoothTransition (t - 1)
  have hf : ContDiff ℝ ∞ f :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have h := (exponential u).mul ((hf.differentiable (by simp)) u).hasDerivAt
  have eq : defect u = Real.exp (2 * u) * deriv f u := by
    unfold defect
    change deriv ((fun t => Real.exp (2 * t)) * f) u - 2 * (Real.exp (2 * u) * f u) = _
    rw [h.deriv]
    ring
  have mono : Monotone f :=
    fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_right h _)
  rw [eq]
  exact mul_nonneg (Real.exp_pos _).le mono.deriv_nonneg

theorem defect_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u, defect u ≤ C := by
  have h : Continuous defect :=
    (profile_smooth.continuous_deriv (by simp)).sub
      (continuous_const.mul profile_smooth.continuous)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).bddAbove_image h.continuousOn
  have c := (defect_nonneg 1).trans (hC (mem_image_of_mem defect (left_mem_Icc.mpr (by norm_num))))
  refine ⟨C, c, fun u => ?_⟩
  rcases lt_or_ge u 1 with hu | hu
  · rwa [defect_low hu]
  rcases lt_or_ge 2 u with hu' | hu'
  · rwa [defect_high hu']
  exact hC (mem_image_of_mem defect ⟨hu, hu'⟩)

/-! ## Weight geometry -/

namespace Parameters
variable (p : Parameters) {z : Z}

theorem R_pos : 0 < p.R := zero_lt_one.trans_le p.hR
theorem κ_pos : 0 < p.κ := zero_lt_one.trans_le p.κ_large
theorem a_pos : 0 < p.a := lt_of_lt_of_le (by norm_num) p.a_large

theorem weight_nonneg : 0 ≤ p.weight z :=
  mul_nonneg (Real.exp_pos _).le (Real.smoothTransition.nonneg _)

theorem b_nonneg (hz : On z) : 0 ≤ p.b z := by
  refine mul_nonneg p.R_pos.le (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) p.κ_pos.le)
  linarith only [mul_nonneg p.κ_pos.le hz.1]

theorem slope_high : p.κ * p.b z ≤ p.b' z := by
  change _ * (p.R * ramp p.κ z.1) ≤ p.R * _
  rw [mul_left_comm, ramp, mul_div_cancel₀ _ p.κ_pos.ne']
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) p.R_pos.le

theorem slope_nonneg : 0 ≤ p.b' z :=
  mul_nonneg p.R_pos.le (Real.exp_pos _).le

theorem slope_le (hz : On z) : p.b' z ≤ p.R :=
  mul_le_of_le_one_right p.R_pos.le (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos p.κ_pos.le (sub_nonpos.mpr hz.2)))

theorem b_le (hz : On z) : p.b z ≤ p.R :=
  (le_mul_of_one_le_left (p.b_nonneg hz) p.κ_large).trans
    (p.slope_high.trans (p.slope_le hz))

theorem coercive : p.φ z + ‖z.2‖ ^ 2 ≤ p.b z * p.s z := by
  rw [φ_eval]
  linarith only [mul_le_mul_of_nonneg_right p.a_large (sq_nonneg ‖z.2‖)]

theorem s_le : p.s z ≤ ‖z.2‖ - p.δ := by
  rw [s_eval]
  have h := real_inner_le_norm p.e z.2
  rw [p.he, one_mul] at h
  exact sub_le_sub_right h _

theorem weight_start (x : R3) : p.weight (0, x) = 0 := by
  have hb : p.b (0, x) = 0 := by
    change p.R * ramp p.κ 0 = 0
    simp [ramp]
  have h := p.coercive (z := (0, x))
  rw [hb, zero_mul] at h
  apply profile_zero
  linarith [sq_nonneg ‖x‖]

/-- On the slab and in the weight region. -/
structure Active (z : Z) : Prop where
  hz : On z
  high : 1 ≤ p.φ z

namespace Active
variable {p} (h : p.Active z)
include h

theorem s_nonneg : 0 ≤ p.s z := by
  by_contra! hs
  linarith only [h.high, p.coercive (z := z), sq_nonneg ‖z.2‖,
    mul_nonpos_of_nonneg_of_nonpos (p.b_nonneg h.hz) hs.le]

theorem exterior : p.δ ≤ ‖z.2‖ :=
  sub_nonneg.mp (h.s_nonneg.trans p.s_le)

theorem small : ‖z.2‖ ≤ p.R := by
  by_contra! hx
  have hs := (p.s_le (z := z)).trans (sub_le_self _ p.hδ.le)
  have hi := mul_le_mul ((p.b_le h.hz).trans hx.le) hs h.s_nonneg (norm_nonneg _)
  linarith only [h.high, p.coercive (z := z), hi]

theorem s_small : p.s z ≤ p.R :=
  p.s_le.trans ((sub_le_self _ p.hδ.le).trans h.small)

theorem weight_le : p.weight z ≤ Real.exp (2 * p.R ^ 2) := by
  have hi := mul_le_mul (p.b_le h.hz) h.s_small h.s_nonneg p.R_pos.le
  rw [weight_eval, profile]
  apply (mul_le_of_le_one_right (Real.exp_pos _).le (Real.smoothTransition.le_one _)).trans
  apply Real.exp_le_exp.mpr
  linarith only [hi, p.coercive (z := z), sq_nonneg ‖z.2‖]

theorem g_bounds :
    ‖p.g z‖ ^ 2 ≤ p.b z ^ 2 ∧
    2 * p.a ≤ p.b z ^ 2 ∧
    2 * p.a * p.δ ≤ p.b z := by
  have id :
      ‖p.g z‖ ^ 2 = p.b z ^ 2 - 2 * p.a * p.δ * p.b z - 2 * p.a * p.φ z := by
    rw [g_eval, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, p.he, norm_smul, mul_one, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs, φ_eval, s_eval]
    ring
  have hb := p.b_nonneg h.hz
  have hδ := mul_nonneg (mul_nonneg p.a_pos.le p.hδ.le) hb
  have hφ := mul_le_mul_of_nonneg_left h.high p.a_pos.le
  refine ⟨?_, ?_, ?_⟩
  · linarith only [id, hδ, hφ, p.a_pos]
  · linarith only [id, hδ, hφ, sq_nonneg ‖p.g z‖]
  · by_contra! hd
    linarith only [id, hφ, sq_nonneg ‖p.g z‖, p.a_pos, mul_le_mul_of_nonneg_right hd.le hb]

theorem V_nonneg : 0 ≤ p.V z := by
  rw [V_eval]
  exact add_nonneg (mul_nonneg p.slope_nonneg h.s_nonneg) (by positivity)

theorem V_small : p.V z ≤ 3 * p.R ^ 2 := by
  rw [V_eval]
  have hb := pow_le_pow_left₀ (p.b_nonneg h.hz) (p.b_le h.hz) 2
  have hbs := mul_le_mul (p.slope_le h.hz) h.s_small h.s_nonneg p.R_pos.le
  linarith only [hb, hbs, h.g_bounds.1]

theorem gh_small : ⟪p.g z, p.h z⟫ ≤ p.R ^ 2 := by
  have hb := sq_le_sq.mp h.g_bounds.1
  rw [abs_norm, abs_of_nonneg (p.b_nonneg h.hz)] at hb
  have he := real_inner_le_norm (p.g z) p.e
  rw [p.he, mul_one] at he
  rw [h_eval, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have := p.a_pos
  apply (sub_le_self _ (by positivity)).trans
  rw [sq]
  exact mul_le_mul_of_nonneg (p.slope_le h.hz) (he.trans (hb.trans (p.b_le h.hz)))
    p.slope_nonneg p.R_pos.le

/-- The crucial Carleman gain in the weight region. -/
theorem gain_large {j : ℝ} (hj : j ≤ 1) :
    2 * p.a ≤ p.gain j z := by
  obtain ⟨hg, ha, hδ⟩ := h.g_bounds
  have he : ⟪p.g z, p.e⟫ = p.b z - p.a * (p.s z + p.δ) := by
    rw [g_eval, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, p.he, one_pow, mul_one, s_eval, sub_add_cancel,
      real_inner_comm]
  have hV :
      2 * p.b' z * p.b z - 12 * p.a * p.b z ^ 2 ≤ p.Vt z - 6 * p.a * p.V z := by
    rw [Vt, he, V_eval]
    linear_combination 12 * mul_le_mul_of_nonneg_left hg p.a_pos.le +
      2 * mul_le_mul_of_nonneg_left hδ (p.slope_nonneg (z := z)) +
      mul_le_mul_of_nonneg_right (show 10 * p.a ≤ p.κ by linarith only [p.hκ, p.a_pos])
        (mul_nonneg p.slope_nonneg h.s_nonneg)
  have hs := (mul_le_mul_of_nonneg_right p.hκ (p.b_nonneg h.hz)).trans p.slope_high
  rw [gain]
  linarith only [hV,
    mul_le_mul_of_nonneg_right hs (p.b_nonneg h.hz),
    mul_le_mul_of_nonneg_left ha p.a_pos.le,
    mul_le_mul_of_nonneg_left hj p.a_pos.le,
    mul_le_mul_of_nonneg_left p.a_large p.a_pos.le, p.a_pos]

end Active

/-! ## The estimate -/

variable (w : Field R3) (j : ℝ)

theorem fringe_aux (q u v : R3) (c : ℝ) :
    -(2 * ⟪q, u + (2 : ℝ) • q + c • v⟫) ≤ ‖u‖ ^ 2 + c ^ 2 * ‖v‖ ^ 2 := by
  have hu := sq_nonneg ‖q + u‖
  have hv := sq_nonneg ‖q + c • v‖
  rw [norm_add_sq_real] at hu
  rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hv
  rw [inner_add_right, inner_add_right, real_inner_smul_right (r := 2),
    real_inner_self_eq_norm_sq]
  linarith only [hu, hv, sq_nonneg ‖q‖]

theorem fringe_le (hj : 0 ≤ j) (h : p.Active z)
    (hw : Control w p.M z) :
    p.fringe w j z ≤ (11 * p.M ^ 2) * p.R ^ 2 := by
  have hVG : p.V z * G w z ≤ (3 * p.R ^ 2) * (3 * p.M ^ 2) :=
    mul_le_mul h.V_small ((G_both _ h.hz).1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.grad 2) (by norm_num)))
      (G_nonneg ..) (by positivity)
  have ht := (pow_le_pow_left₀ (norm_nonneg _) hw.dt 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ p.hR (n := 2)))
  have hgh := mul_le_mul h.gh_small (pow_le_pow_left₀ (norm_nonneg _) hw.norm 2)
    (sq_nonneg _) (sq_nonneg _)
  rw [fringe, H_eval, B_eval, N_eval]
  linear_combination hVG + ht + hgh +
    fringe_aux (w.d z (0, p.g z)) (w.d z τ) (w z) (p.V z) +
    mul_nonneg (mul_nonneg h.V_nonneg hj) (sq_nonneg ‖w z‖)

theorem product_le (hj : j ∈ Icc (0 : ℝ) 1) (hw : Control w p.M z) :
    -(2 * ⟪p.A w j z, p.B w z⟫) ≤
      2 * (p.M + 1) ^ 2 * (N w z + gradNorm w z ^ 2) := by
  calc
    _ ≤ ‖p.B w z - p.A w j z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
      linarith only [sq_nonneg ‖p.A w j z‖, sq_nonneg ‖p.B w z‖]
    _ ≤ ((p.M + 1) * (‖w z‖ + gradNorm w z)) ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      have id :
          p.B w z - p.A w j z = w.d z τ - lapX w z - j • w z := by
        rw [B_eval, A, add_smul]; abel
      rw [id]
      apply (norm_sub_le ..).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hj.1]
      have hG : 0 ≤ gradNorm w z := norm_nonneg _
      linarith only [hw.parabolic, mul_le_mul_of_nonneg_right hj.2 (norm_nonneg (w z)), hG]
    _ ≤ _ := by
      rw [N_eval]
      linear_combination sq_nonneg ((p.M + 1) * (‖w z‖ - gradNorm w z))

theorem bulk_nonpos (hj : j ∈ Icc (0 : ℝ) 1) (h : p.Active z)
    (hw : Control w p.M z) :
    p.bulk w j z ≤ 0 := by
  have hM : (p.M + 1) ^ 2 ≤ p.a ∧ 3 * (p.M + 1) ^ 2 ≤ p.a := by
    constructor <;> linarith only [p.ha, p.a_pos]
  have hw0 : 0 ≤ N w z := by rw [N_eval]; exact sq_nonneg _
  rw [bulk]
  linear_combination
    p.product_le w j hj hw +
    mul_le_mul_of_nonneg_right (h.gain_large hj.2) hw0 +
    2 * mul_le_mul_of_nonneg_left (G_both w h.hz).2 (sq_nonneg (p.M + 1)) +
    2 * mul_le_mul_of_nonneg_right hM.2 (G_nonneg w z) +
    2 * mul_le_mul_of_nonneg_right hM.1 hw0

/-- Local upper bound. -/
theorem energy_rate (hj : j ∈ Icc (0 : ℝ) 1) (hz : On z)
    (hw : p.δ ≤ ‖z.2‖ → Control w p.M z)
    {C : ℝ} (c : 0 ≤ C) (hc : ∀ u, defect u ≤ C) :
    (p.energy w j).d z τ - div (p.flux w j) z ≤ C * ((11 * p.M ^ 2) * p.R ^ 2) := by
  rw [balance _ _ _ hz]
  rcases lt_or_ge (p.φ z) 1 with h | h
  · rw [weight_eval, profile_zero h.le, defect_low h, zero_mul, zero_mul, add_zero]
    positivity
  have ha : p.Active z := ⟨hz, h⟩
  have he := hw ha.exterior
  apply add_le_of_nonpos_of_le
  · exact mul_nonpos_of_nonneg_of_nonpos p.weight_nonneg (p.bulk_nonpos w j hj ha he)
  · exact mul_le_mul_of_nonneg (hc _) (p.fringe_le w j hj.1 ha he)
      (defect_nonneg _) (by positivity)

theorem active_of_weight (hz : On z) (hw : p.weight z ≠ 0) : p.Active z :=
  ⟨hz, le_of_not_gt (fun h => hw (profile_zero h.le))⟩

theorem flux_zero (hz : On z) (hx : p.R < ‖z.2‖) (i : Fin 3) : p.flux w j i z = 0 := by
  have hw : p.weight z = 0 := by
    by_contra hn
    exact hx.not_ge (p.active_of_weight hz hn).small
  simp only [flux, Field.sub_eval, Field.mul_eval, energy_eval, hw, zero_mul, mul_zero, sub_self]

end Parameters

/-! ## Integrating local balance -/

namespace Field
variable (f : Field ℝ) {s : Set R3} {t : ℝ}

theorem integrable (hs : IsCompact s) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun x => f (t, x)) s :=
  (f.slice_smooth ht).continuous.continuousOn.integrableOn_compact hs

theorem d_integrable (hs : IsCompact s) (ht : t ∈ Icc (0 : ℝ) 1) (v : Z) :
    IntegrableOn (fun x => f.d (t, x) v) s :=
  (f.dir (K v)).integrable hs ht

theorem deriv_integral (hs : IsCompact s) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => ∫ x in s, f (t, x)) (∫ x in s, f.d (t, x) τ) t := by
  have h : JointC ∞ s (fun x t => f (t, x)) t :=
    fun x _ => (f.smooth (z := (t, x)) ht).comp (x, t) (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (h.of_le (by simp)).integral_hasDerivAt volume hs fun x _ => f.time_deriv ht x

theorem integral_axis (hs : IsCompact s) (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∉ s, f (t, x) = 0) (i : Fin 3) :
    ∫ x in s, f.d (t, x) (axis i) = 0 := by
  have h : Function.support (f.slice t) ⊆ s :=
    fun x hx => by_contra fun hn => hx (hf x hn)
  have hc : HasCompactSupport (f.slice t) :=
    HasCompactSupport.of_support_subset_isCompact hs h
  simp_rw [← f.slice_pd ht _ i]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_partialDeriv_zero ((f.slice_smooth ht).of_le (by simp)) hc i
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport fun hx' =>
      hx (closure_minimal h hs.isClosed (tsupport_partialDeriv_subset i hx'))

end Field

theorem growth_bound (E : Field ℝ) (F : Fin 3 → Field ℝ)
    {s : Set R3} (hs : IsCompact s)
    (hF : ∀ z, On z → z.2 ∉ s → ∀ i, F i z = 0)
    {C : ℝ} (h : ∀ z, On z → E.d z τ - div F z ≤ C)
    ⦃a b : ℝ⦄ (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    (∫ x in s, E (b, x)) - (∫ x in s, E (a, x)) ≤ volume.real s * C * (b - a) := by
  have hd : DifferentiableOn ℝ (fun t => ∫ x in s, E (t, x)) (Icc 0 1) :=
    fun _ ht => (E.deriv_integral hs ht).differentiableAt.differentiableWithinAt
  refine (convex_Icc (𝕜 := ℝ) 0 1).image_sub_le_mul_sub_of_deriv_le
    hd.continuousOn (hd.mono interior_subset) ?_ _ ha _ hb hab
  intro t ht'
  have ht := interior_subset ht'
  have hfi (i : Fin 3) := ((F i).d_integrable hs ht (axis i)).integrable
  have hdiv : IntegrableOn (fun x => div F (t, x)) s :=
    (integrable_finsetSum _ (fun i _ => hfi i) :)
  have h0 : (∫ x in s, div F (t, x)) = 0 := by
    unfold div
    rw [integral_finsetSum _ (fun i _ => hfi i)]
    exact Finset.sum_eq_zero fun i _ =>
      (F i).integral_axis hs ht (fun x hx => hF (t, x) ht hx i) i
  have he := (E.d_integrable hs ht τ).integrable
  have hc : IntegrableOn (fun _ => C) s := continuousOn_const.integrableOn_compact hs
  have hle := integral_mono (he.sub hdiv) hc (fun x => h (t, x) ht)
  rw [integral_sub' he hdiv, h0, sub_zero, setIntegral_const] at hle
  rw [(E.deriv_integral hs ht).deriv]
  exact hle

/-! ## Jump estimate -/

theorem atZero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
theorem atOne : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
theorem atHalf : (1 : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num

namespace Parameters
variable (p : Parameters) (w : Field R3)

theorem terminal
    (he : ∀ x : R3, ‖x‖ ∈ Icc p.δ p.R → ‖w (1, x)‖ < Real.exp (-(p.R ^ 2)))
    (x : R3) :
    -(4 * p.R ^ 2) ≤ p.energy w 1 (1, x) := by
  rw [energy_eval, H_eval, N_eval, mul_sub]
  have hg := mul_nonneg (p.weight_nonneg (z := (1, x))) (G_nonneg w (1, x))
  apply neg_le_sub_iff_le_add.mpr
  by_cases hw : p.weight (1, x) = 0
  · rw [hw, zero_mul, zero_mul]
    positivity
  have ha := p.active_of_weight (z := (1, x)) atOne hw
  have hi := he x ⟨ha.exterior, ha.small⟩
  have hN : p.weight (1, x) * ‖w (1, x)‖ ^ 2 ≤ 1 := calc
    _ ≤ Real.exp (2 * p.R ^ 2) * Real.exp (-(p.R ^ 2)) ^ 2 :=
        mul_le_mul ha.weight_le (pow_le_pow_left₀ (norm_nonneg _) hi.le 2)
          (sq_nonneg _) (Real.exp_pos _).le
    _ = 1 := by rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have hv : p.V (1, x) + 1 ≤ 4 * p.R ^ 2 := by
    linarith only [ha.V_small, one_le_pow₀ p.hR (n := 2)]
  apply le_add_of_nonneg_of_le hg
  rw [mul_left_comm]
  exact (mul_le_mul hv hN (mul_nonneg p.weight_nonneg (sq_nonneg _))
    (by positivity)).trans_eq (mul_one _)

def jump : Field ℝ := p.energy w 0 - p.energy w 1

theorem jump_eval (z : Z) :
    p.jump w z = p.weight z * ‖w z‖ ^ 2 := by
  simp only [jump, Field.sub_eval, energy_eval, H_eval, N_eval]
  ring

/-- Bounding total jump by switching from j = 0 to j = 1 at time 1/2. -/
theorem jump_upper
    (h : ∀ z, On z → p.δ ≤ ‖z.2‖ → Control w p.M z)
    (he : ∀ x : R3, ‖x‖ ∈ Icc p.δ p.R → ‖w (1, x)‖ < Real.exp (-(p.R ^ 2)))
    {C : ℝ} (c : 0 ≤ C) (hc : ∀ u, defect u ≤ C) :
    (∫ x in closedBall (0 : R3) p.R, p.jump w (1 / 2, x)) ≤
      volume.real (closedBall (0 : R3) p.R) * ((4 + C * (11 * p.M ^ 2)) * p.R ^ 2) := by
  have hs := isCompact_closedBall (0 : R3) p.R
  have hstep (j : ℝ) (hj : j ∈ Icc (0 : ℝ) 1) :=
    growth_bound (p.energy w j) (p.flux w j) hs
      (fun z hz hx => p.flux_zero w j hz (by simpa using hx))
      (fun z hz => p.energy_rate w j hj hz (h z hz) c hc)
  have last := integral_mono
    ((continuousOn_const (c := -(4 * p.R ^ 2))).integrableOn_compact hs).integrable
    ((p.energy w 1).integrable hs atOne).integrable (p.terminal w he)
  rw [setIntegral_const, smul_eq_mul] at last
  have first : (∫ x in closedBall (0 : R3) p.R, p.energy w 0 (0, x)) = 0 := by
    simp [energy_eval, weight_start]
  simp only [jump, Field.sub_eval]
  rw [integral_sub ((p.energy w 0).integrable hs atHalf)
    ((p.energy w 1).integrable hs atHalf)]
  linear_combination
    hstep _ atZero atZero atHalf atHalf.1 +
    hstep _ atOne atHalf atOne atHalf.2 +
    last + first

/-- Thus an inequality for any ball where the jump has a positive lower bound K. -/
theorem jump_test
    (h : ∀ z, On z → p.δ ≤ ‖z.2‖ → Control w p.M z)
    (he : ∀ x : R3, ‖x‖ ∈ Icc p.δ p.R → ‖w (1, x)‖ < Real.exp (-(p.R ^ 2)))
    {C : ℝ} (c : 0 ≤ C) (hc : ∀ u, defect u ≤ C)
    (y : R3) {r K : ℝ} (hr : 0 ≤ r) (hk : 0 < K)
    (hb : ∀ x ∈ closedBall y r, K ≤ p.jump w (1 / 2, x)) :
    r ^ 3 * K ≤ (4 + C * (11 * p.M ^ 2)) * p.R ^ 5 := by
  have sub : closedBall y r ⊆ closedBall 0 p.R := by
    intro x hx
    have hpos := hk.trans_le (hb x hx)
    rw [jump_eval] at hpos
    simpa using (p.active_of_weight (z := (1 / 2, x)) atHalf
      (left_ne_zero_of_mul hpos.ne')).small
  have hi := (p.jump w).integrable (isCompact_closedBall (0 : R3) p.R) atHalf
  have hj (x : R3) : 0 ≤ p.jump w (1 / 2, x) := by
    rw [jump_eval]; exact mul_nonneg p.weight_nonneg (sq_nonneg _)
  have low := setIntegral_mono_on
    (continuousOn_const.integrableOn_compact (isCompact_closedBall y r))
    (hi.mono_set sub) measurableSet_closedBall hb
  have high := low.trans ((setIntegral_mono_set hi (Eventually.of_forall hj)
    (Eventually.of_forall sub)).trans (p.jump_upper w h he c hc))
  rw [setIntegral_const, smul_eq_mul, Measure.addHaar_real_closedBall _ _ hr,
    Measure.addHaar_real_closedBall _ _ p.R_pos.le,
    show Module.finrank ℝ R3 = 3 by simp [R3, Analysis.VectorCalculus.V]] at high
  have hv : 0 < volume.real (ball (0 : R3) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' (by finiteness)
  apply le_of_mul_le_mul_left _ hv
  linear_combination high

/-! ## Initial bubble -/

theorem ramp_pos {κ : ℝ} (hk : 0 < κ) : 0 < ramp κ (1 / 2) :=
  div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) hk

/-- Jump lower bound exponential in R, on a ball of radius r about y. -/
theorem bubble
    (h : ∀ z, On z → p.δ ≤ ‖z.2‖ → Control w p.M z)
    {y : R3} (hy : ‖y‖ ∈ Icc (2 * p.δ) p.M)
    (he : ⟪p.e, y⟫ = ‖y‖)
    (hi : p.δ ≤ ‖w (1 / 2, y)‖)
    {r : ℝ} (hr : 0 ≤ r) (hδ : r ≤ p.δ / 2) (hrδ : p.M * r ≤ p.δ / 2)
    (hR : 4 + p.a * (p.M + r) ^ 2 ≤ (ramp p.κ (1 / 2) * (p.δ / 2)) * p.R) :
    ∀ x ∈ closedBall y r,
      Real.exp (ramp p.κ (1 / 2) * (p.δ / 2) * p.R) * (p.δ / 2) ^ 2 ≤ p.jump w (1 / 2, x) := by
  have near {x : R3} (hx : x ∈ closedBall y r) : ‖y - x‖ ≤ r := by
    rwa [← dist_eq_norm, dist_comm]
  have ext {x : R3} (hx : x ∈ closedBall y r) : p.δ ≤ ‖x‖ := by
    linarith only [norm_sub_norm_le y x, near hx, hr, hδ, hy.1]
  intro x hx
  have hs : p.δ / 2 ≤ p.s (1 / 2, x) := by
    have hyx := real_inner_le_norm p.e (y - x)
    rw [inner_sub_right, he, p.he, one_mul] at hyx
    rw [s_eval]
    linarith only [hyx, near hx, hδ, hy.1]
  have hφ : 4 + ramp p.κ (1 / 2) * (p.δ / 2) * p.R ≤ 2 * p.φ (1 / 2, x) := by
    have hn : ‖x‖ ≤ p.M + r := by
      linarith only [norm_sub_norm_le x y, norm_sub_rev x y, near hx, hy.2]
    have hb : p.b (1 / 2, x) = p.R * ramp p.κ (1 / 2) := rfl
    rw [φ_eval, hb]
    linear_combination hR +
      2 * mul_le_mul_of_nonneg_left hs (mul_nonneg p.R_pos.le (ramp_pos p.κ_pos).le) +
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) p.a_pos.le
  have high : 2 ≤ p.φ (1 / 2, x) := by
    linarith only [hφ, hR, mul_nonneg p.a_pos.le (sq_nonneg (p.M + r))]
  have lip : ‖w (1 / 2, y) - w (1 / 2, x)‖ ≤ p.M * ‖y - x‖ :=
    (convex_closedBall y r).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (w.slice_smooth atHalf).differentiable (by simp) x)
      (fun x hx => (h (_, x) atHalf (ext hx)).grad) hx (mem_closedBall_self hr)
  have hw : p.δ / 2 ≤ ‖w (1 / 2, x)‖ := by
    linarith only [hi, (norm_sub_norm_le _ _).trans lip,
      mul_le_mul_of_nonneg_left (near hx) p.hM.le, hrδ]
  rw [jump_eval, weight_eval, profile_high high]
  exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hφ]))
    (pow_le_pow_left₀ (half_pos p.hδ).le hw 2) (sq_nonneg _) (Real.exp_pos _).le

end Parameters

/-! ## Parameters and conclusion -/

theorem chooseLarge {q B : ℝ} (hq : 0 < q) (hB : 0 < B) (A D : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ A ≤ q * R ∧ D * R ^ 5 < B * Real.exp (q * R) := by
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_id.const_mul_atTop hq).eventually (eventually_ge_atTop A),
    ((tendsto_exp_mul_div_rpow_atTop 5 q hq).const_mul_atTop hB).eventually
      (eventually_gt_atTop D)] with R h1 h2 h3
  refine ⟨h1, h2, (lt_div_iff₀ (by positivity)).mp ?_⟩
  simpa [mul_div_assoc] using h3

public theorem backward (M δ : ℝ) (hM : 0 < M) (hδ : 0 < δ) :
    ∃ R > (0 : ℝ), ∃ c > (0 : ℝ), ∀ w : ℝ → R3 → R3,
      (∀ z : ℝ × R3, z.1 ∈ Icc (0 : ℝ) 1 → ContDiffAt ℝ ∞ (Function.uncurry w) z) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x : R3, δ ≤ ‖x‖ →
        ParabolicAt M (w t) x (deriv (fun s => w s x) t)) →
      (∃ y : R3, ‖y‖ ∈ Icc (2 * δ) M ∧ δ ≤ ‖w (1 / 2) y‖) →
        ∃ x : R3, ‖x‖ ∈ Icc δ R ∧ c ≤ ‖w 1 x‖ := by
  let r := min (δ / 2) ((δ / 2) / M)
  have hr : 0 < r := by unfold r; positivity
  have hrδ := (le_div_iff₀' hM).mp (show r ≤ (δ / 2) / M from min_le_right ..)
  obtain ⟨C, c, hc⟩ := defect_bound
  let a := 10 * (M + 1) ^ 2
  let κ := 100 * a
  have hq : 0 < ramp κ (1 / 2) * (δ / 2) :=
    mul_pos (Parameters.ramp_pos (by unfold κ a; positivity)) (half_pos hδ)
  obtain ⟨R, hR, hA, hD⟩ := chooseLarge hq
    (show 0 < r ^ 3 * (δ / 2) ^ 2 by positivity)
    (4 + a * (M + r) ^ 2) (4 + C * (11 * M ^ 2))
  refine ⟨R, zero_lt_one.trans_le hR, Real.exp (-(R ^ 2)), Real.exp_pos _, ?_⟩
  rintro w smooth hw ⟨y, hy, hi⟩
  let f : Field R3 := ⟨Function.uncurry w, fun {_} => smooth _⟩
  have h : ∀ z, On z → δ ≤ ‖z.2‖ → Control f M z := by
    rintro ⟨t, x⟩ hz hx
    have ht : deriv (fun s => w s x) t = f.d (t, x) τ :=
      (f.time_deriv hz x).deriv
    have := hw t hz x hx
    rw [ht] at this
    rw [Control, ← slice_lap f hz]
    exact this
  let e := ‖y‖⁻¹ • y
  have hn : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy.1
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hd : ⟪e, y⟫ = ‖y‖ := by
    rw [real_inner_smul_self_left, inv_mul_cancel_left₀ hn.ne']
  let p : Parameters := ⟨M, δ, R, e, a, κ, hM, hδ, hR, he, le_rfl, le_rfl⟩
  have hb := p.bubble f h hy hd hi hr.le (min_le_left ..) hrδ hA
  by_contra! bad
  rw [mul_right_comm (r ^ 3), mul_assoc] at hD
  exact hD.not_ge (p.jump_test f h bad c hc y hr.le
    (mul_pos (Real.exp_pos _) (pow_pos (half_pos hδ) 2)) hb)

end TerminalTrace.Carleman

end

end OAI.MathematicalPhysics.NavierStokes
