module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Schwarz.FarSchwarzScalar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ShellRadial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQShellFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Schwarzschild comparison solution ([V] Q4.5)

With the coefficients, build the Schwarzschild ansatz
(`state`, pointwise as a function of parameters; `field`, on the shell).
We need it as a solution of the evolution system (`Sat`), not that it
satisfies all constraints. It's constant in the angular variable in
our lifted frame, so to check the system we just match the transport
derivatives to the algebraic right sides (`rhsN`, `rhsL`).
The metric will be identified in `Isotropic`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Schwarz

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Extensions

open Set _root_.Filter Topology

open DN hiding B chi f F ss

def mkX (ll ss rho : ℝ) : DN.A
  | .sLL => ll
  | .sL _ => 0
  | .ss i => if i = .xy then 0 else ss
  | .d i j => if i = 2 ∧ j = 0 then rho else 0

def mkZ (F invR chi rho : ℝ) : DN.B
  | .F => F
  | .b _ => 0
  | .E i j => if i.castSucc = j then invR else 0
  | .chi i => if i = .xy then 0 else chi
  | .P _ => 0
  | .d i j => if i = 1 ∧ j = 0 then rho else 0

def state (p : Param) : State :=
  (mkX (ll p) (ss p) (rho p), mkZ (F p) (invR p) (chi p) (rho p))

def field (M : ℝ) (x : Shell) : State := state (M, x.1)

/-! ## Regularity and linearity of the constructors -/

private def mkXL : (ℝ × ℝ × ℝ) →L[ℝ] DN.A :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t => mkX t.1 t.2.1 t.2.2
    map_add' := by intro x y; funext i; cases i <;> simp [mkX, ite_add_ite]
    map_smul' := by intro r x; funext i; cases i <;> simp [mkX]
  }

private def mkZL : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] DN.B :=
  LinearMap.toContinuousLinearMap {
    toFun := fun t => mkZ t.1 t.2.1 t.2.2.1 t.2.2.2
    map_add' := by intro x y; funext i; cases i <;> simp [mkZ, ite_add_ite]
    map_smul' := by intro r x; funext i; cases i <;> simp [mkZ]
  }

theorem Ok.reg_state {p : Param} (h : Ok p) : CAt ⊤ state p :=
  (mkXL.contDiff.comp_contDiffAt p (h.reg_ll.prodMk (h.reg_ss.prodMk h.reg_rho))).prodMk
    (mkZL.contDiff.comp_contDiffAt p
      (h.reg_F.prodMk (h.reg_invR.prodMk (h.reg_chi.prodMk h.reg_rho))))

/-! ## Components and calculation of algebraic right sides -/

variable (p : Param)

lemma horiz_E (i j) : E (state p) i j = if i.castSucc = j then invR p else 0 := rfl
lemma shift_b : b (state p) = 0 := rfl

lemma det_eq : det (state p) = (invR p) ^ 2 := by simp [det, horiz_E, sq]

lemma Ok.f_state {p} (h : Ok p) : DN.f (state p) = f p := Real.exp_log h.f_pos

private lemma p_zero : P (state p) = 0 := rfl
private lemma sL_zero : sL (state p) = 0 := rfl
private lemma sLL_eq : sLL (state p) = ll p := rfl

private lemma ss_eq (i j) :
    DN.ss (state p) i j = if i = j then ss p else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma chi_eq (i j) :
    DN.chi (state p) i j = if i = j then chi p else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma q_zero (y) : q y (state p) = 0 := by
  funext i
  simp [q, sL_zero]

private lemma weyl_eq (i) :
    weyl (state p) i = if i = 2 then (rho p : ℂ) else 0 := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

open scoped ComplexConjugate

private lemma conn_eq (t w v i) :
    conn (state p) t w v i =
      if i = 1 then 3 / 2 * cplx w * rho p
      else if i = 3 then 3 * conj (cplx v) * rho p
      else 0 := by
  simp only [conn, weyl_eq]
  match i with
  | 0 | 1 | 2 | 3 => norm_num
  | _ + 4 => simp (disch := omega) only [ite_eq_right, mul_zero, add_zero]

private lemma connN_zero (i) : connN (state p) i = 0 := by
  rw [connN, conn_eq, p_zero, show cplx 0 = 0 by rfl]
  simp

private lemma connL_zero (y i) : connL y (state p) i = 0 := by
  rw [connL, conn_eq, q_zero, show cplx 0 = 0 by rfl]
  simp

private lemma connE_pair (y i) :
    (connE y (state p) 0 i + Complex.I * connE y (state p) 1 i) / 2 =
      (if i = 3 then -(3 * y * ss p * rho p) else 0 : ℝ) ∧
    -connE y (state p) 0 i + Complex.I * connE y (state p) 1 i =
      (if i = 1 then (-3 * chi p * rho p : ℝ) else 0 : ℝ) := by
  simp only [connE, conn_eq]
  split_ifs
  · omega
  all_goals
    constructor <;> apply Complex.ext <;>
      simp only [cplx, chi_eq, mu, ss_eq, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] <;>
      ring

private lemma rhsN_eq (y : ℝ) :
    rhsN y (state p) = mkX (rho p) (y * (ss p) ^ 2) (3 * y * ss p * rho p) := by
  funext i
  cases i <;> rw [rhsN, mkX]
  case sLL => simp [weyl_eq, sL_zero]
  case sL => simp [weyl_eq, sL_zero, p_zero, part]
  case ss ij =>
    cases ij <;> simp [weyl_eq, stf, ss_eq, Pair.fst, Pair.snd, sq]
  case d i a =>
    rw [connN_zero, (connE_pair ..).1]
    simp only [show (i.val + 1 = 3) ↔ i = 2 by omega, part]
    by_cases hi : i = 2 <;> by_cases ha : a = 0 <;> simp [hi, ha]

private lemma rhsL_eq (y : ℝ) :
    - rhsL y (state p) =
      mkZ (y * ll p) (invR p * chi p) ((chi p) ^ 2 + ll p * (1 + y * chi p)) (3 * chi p * rho p) := by
  funext i
  cases i <;> rw [Pi.neg_apply, rhsL, mkZ]
  case F => simp [k, sLL_eq]
  case b => simp [q_zero, p_zero, cLN, weyl_eq]
  case P => simp [weyl_eq, part, sL_zero, q_zero, p_zero]
  case E i j =>
    have z i : cLE y (state p) i = 0 := by simp [cLE, weyl_eq, sL_zero, q_zero]
    fin_cases i <;> simp [chi_eq, horiz_E, z, mul_comm]
  case chi ij =>
    cases ij <;>
      simp only [k, sLL_eq, chi_eq, weyl_eq, stf, Pair.fst, Pair.snd, Fin.sum_univ_two,
        Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat, reduceCtorEq,
        Complex.zero_re, Complex.zero_im] <;>
      ring
  case d i a =>
    rw [connL_zero, zero_sub, (connE_pair ..).2]
    simp only [show (i.val = 1) ↔ i = 1 by omega]
    by_cases hi : i = 1 <;> by_cases ha : a = 0 <;> simp [hi, ha, part]

/-! ## Comparison solution -/

variable {M : ℝ} {x : Shell}

lemma reg_field (h : Ok (M, x.1)) : CAt ⊤ (field M) x :=
  have h' : CAt ⊤ (fun z : Shell => (M, z.1)) x :=
    contDiffAt_const.prodMk contDiffAt_fst
  h.reg_state.comp (f := fun z => (M, z.1)) x h'

/-- The Schwarzschild field solves the DN evolution system. -/
lemma field_sat (h : Ok (M, x.1)) : Sat (field M) x := by
  have hf := (reg_field h).differentiableAt (by simp)
  have hX : (du (field M) x).1 = DN.f (field M x) • rhsN x.1.2 (field M x) := by
    apply (hasDerivAt_u hf).fst_val.unique
    rw [field, rhsN_eq, h.f_state]
    change HasDerivAt _ (_ • mkXL (_, _, _)) _
    rw [← map_smul]
    exact mkXL.hasFDerivAt.comp_hasDerivAt x.1.1 (h.u_ll.prodMk (h.u_ss.prodMk h.u_rho))
  have hZ : (dy (field M) x).2 = -rhsL x.1.2 (field M x) := by
    apply (hasDerivAt_y hf).snd_val.unique
    rw [field, rhsL_eq]
    exact mkZL.hasFDerivAt.comp_hasDerivAt x.1.2
      (h.y_F.prodMk (h.y_invR.prodMk (h.y_chi.prodMk h.y_rho)))
  have hd (i) : dang i (field M) x = 0 :=
    (hasDerivAt_roll_zero i hf).unique (hasDerivAt_const 0 (field M x))
  simp only [Sat, Char.PDEAt, Char.Coeff.uEq, Char.Coeff.yEq, hX, hZ,
    neg_one_smul, neg_neg, hd, Char.Coeff.rhs, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact ⟨rfl, rfl⟩

theorem scale_state {D : ℝ} (h : D ≠ 0) (p : Param) :
    scale D (state (change D p)) = state p := by
  simp only [scale, state, ll_change h, ss_change h, rho_change h,
    F_change h, invR_change h, chi_change h]
  congr 1
  · funext i
    cases i <;> simp +contextual [mkX, ix.p, mul_ite, h, zpow_ofNat]
  · funext i
    cases i <;> simp +contextual [mkZ, iz.p, mul_ite, h]

/-- Length rescaling corresponds simply to scaling the (twice) mass parameter. -/
theorem rescale_field {D : ℝ} (h : D ≠ 0) (M : ℝ) :
    rescale D (field M) = field (M / D) := by
  funext x
  have e : change D (M / D, x.1) = (M, (zoomShell D x).1) := by
    exact Prod.ext (mul_div_cancel₀ M h) rfl
  simp only [rescale, field, ← e, scale_state h]

theorem radial_field (M : ℝ) : Radial (field M) := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Schwarz
