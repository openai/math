module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.ModelAPI
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillator calculus and sign tests

Proof of the properties collected in `J.ModelAPI`. We mean by ADS
the reflecting-boundary paper. See its "Interaction conditions on a glider",
especially "The ground-state mean".

Organization:

* Elementary calculus of the oscillator quantities (also the change of clock).
* Evaluation on the constant model of the circular logarithmic example.
* Stability of signs and nonvanishing of the mean through spiking
  (`signs_open`). The bounded-convergence hypothesis `Link` used for this
  part also lets us later handle those conditions in the openness result.
* C⁶ openness, in particular the separation property. Here we use
  continuous convergence (joint limit along the sequence of models and
  in the site variable) to express local arguments; then assemble by
  compactness.

The model is finite regularity throughout; we don't need the model to
belong to the glider family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Model

set_option autoImplicit false

noncomputable section

section

open Filter Set
open scoped Topology ComplexConjugate

local notation "T" => (2 * Real.pi)

theorem T_pos : 0 < T := Real.two_pi_pos

/-! ## Calculus -/

section Scalar
variable {u v : ℝ → ℝ}

theorem seven (h : ∀ x, HasDerivAt u (v x) x) (hv : ContDiff ℝ 6 v) : ContDiff ℝ 7 u := by
  apply (contDiff_succ_iff_deriv (n := 6)).mpr
  refine ⟨fun x => (h x).differentiableAt, fun e => ?_, ?_⟩
  · cases e
  · rwa [show deriv u = v from funext fun x => (h x).deriv]

theorem periodic_deriv (h : Function.Periodic u T) : Function.Periodic (deriv u) T := by
  intro x
  rw [← deriv_comp_add_const, funext h]

def prim (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 0..x, u t

namespace Reg

theorem const (a : ℝ) : Reg (fun _ => a) := ⟨contDiff_const, fun _ => rfl, fun _ => rfl⟩

theorem sub (h : Reg u) (g : Reg v) : Reg (fun x => u x - v x) :=
  ⟨h.smooth.sub g.smooth, fun x => congrArg₂ (· - ·) (h.even x) (g.even x),
    h.periodic.sub g.periodic⟩

theorem mul (h : Reg u) (g : Reg v) : Reg (fun x => u x * v x) :=
  ⟨h.smooth.mul g.smooth, fun x => congrArg₂ (· * ·) (h.even x) (g.even x),
    h.periodic.mul g.periodic⟩

theorem div (h : Reg u) (g : Reg v) (hv : ∀ x, v x ≠ 0) : Reg (fun x => u x / v x) :=
  ⟨h.smooth.div g.smooth hv, fun x => congrArg₂ (· / ·) (h.even x) (g.even x),
    h.periodic.div g.periodic⟩

theorem square (h : Reg u) : Reg (fun x => u x ^ 2) := by
  simpa only [sq] using h.mul h

theorem diff (h : Reg u) : Differentiable ℝ u := h.smooth.differentiable (by decide)

theorem C5 (h : Reg u) : ContDiff ℝ 5 u := h.smooth.of_le (by decide)

theorem C5_deriv (h : Reg u) : ContDiff ℝ 5 (deriv u) :=
  ((contDiff_succ_iff_deriv (n := 5)).mp h.smooth).2.2

theorem first (h : Reg u) (x : ℝ) : HasDerivAt u (deriv u x) x := (h.diff x).hasDerivAt

theorem second (h : Reg u) (x : ℝ) : HasDerivAt (deriv u) (deriv (deriv u) x) x :=
  (h.C5_deriv.differentiable (by decide) x).hasDerivAt

theorem deriv_odd (h : Reg u) : Function.Odd (deriv u) := by
  intro x
  have g := deriv_comp_neg u x
  rw [funext h.even] at g
  rw [g, neg_neg]

open intervalIntegral

theorem ftc (h : Reg u) (x : ℝ) : HasDerivAt (prim u) (u x) x :=
  let c := h.smooth.continuous
  integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem prim_smooth (h : Reg u) : ContDiff ℝ 7 (prim u) :=
  seven h.ftc h.smooth

theorem prim_odd (h : Reg u) : Function.Odd (prim u) := by
  intro x
  unfold prim
  have g := integral_comp_neg (a := 0) (b := x) u
  rw [funext h.even, neg_zero] at g
  rw [g, ← integral_symm]

theorem quasi (h : Reg u) {r : ℝ} (hr : r = prim u T) (x : ℝ) (m : ℤ) :
    prim u (x + m * T) = prim u x + m * r := by
  have step (y : ℝ) : prim u (y + T) = prim u y + r := by
    rw [hr, add_comm (prim u y)]
    have g := integral_comp_add_right (a := 0) (b := y) u T
    rw [funext h.periodic, zero_add] at g
    unfold prim
    rw [g]
    exact (integral_add_adjacent_intervals
      (h.smooth.continuous.intervalIntegrable _ _)
      (h.smooth.continuous.intervalIntegrable _ _)).symm
  induction m using Int.induction_on with
  | zero => simp only [Int.cast_zero, zero_mul, add_zero]
  | succ j ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, step, ih,
      add_mul, one_mul, add_assoc]
  | pred j ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_mul, one_mul, ← add_sub_assoc,
      ← add_sub_assoc, eq_sub_iff_add_eq, ← step, sub_add_cancel, ih]

end Reg

end Scalar

namespace Valid

variable {p : Model} (hp : p.Valid)
include hp

theorem A_ne (s : ℝ) : p.A s ≠ 0 := (hp.A_pos s).ne'
theorem ρ_ne (s : ℝ) : p.ρ s ≠ 0 := (hp.ρ_pos s).ne'

theorem A2_ne (s : ℝ) : p.A s ^ 2 ≠ 0 := pow_ne_zero 2 (hp.A_ne s)
theorem ρ2_ne (s : ℝ) : p.ρ s ^ 2 ≠ 0 := pow_ne_zero 2 (hp.ρ_ne s)

theorem f_reg : Reg p.f := hp.B_reg.div hp.A_reg.square hp.A2_ne

theorem d_reg : Reg p.d := hp.ξ_reg.div hp.ρ_reg hp.ρ_ne

theorem d_deriv (s : ℝ) : deriv p.d s = p.D s / p.ρ s ^ 2 := by
  unfold d D
  rw [mul_comm (p.ρ s)]
  exact ((hp.ξ_reg.first s).div (hp.ρ_reg.first s) (hp.ρ_ne s)).deriv

theorem D_has (s : ℝ) : HasDerivAt p.D (p.ρ s * p.f s - p.d s / p.ρ s ^ 2) s := by
  have h := ((hp.ρ_reg.first s).mul (hp.ξ_reg.second s)).sub
    ((hp.ξ_reg.first s).mul (hp.ρ_reg.second s))
  rw [eq_sub_of_add_eq (hp.center s), eq_sub_of_add_eq (hp.width s)] at h
  convert! h using 1
  unfold d
  ring

theorem D_smooth : ContDiff ℝ 7 p.D :=
  seven hp.D_has
    ((hp.ρ_reg.mul hp.f_reg).sub (hp.d_reg.div hp.ρ_reg.square hp.ρ2_ne)).smooth

theorem D_odd : Function.Odd p.D := by
  intro s
  simp only [D, hp.ρ_reg.even s, hp.ξ_reg.even s, hp.ρ_reg.deriv_odd s, hp.ξ_reg.deriv_odd s]
  rw [mul_neg, mul_neg, neg_sub_neg, neg_sub]

theorem D_periodic : Function.Periodic p.D T :=
  (hp.ρ_reg.periodic.mul (periodic_deriv hp.ξ_reg.periodic)).sub
    (hp.ξ_reg.periodic.mul (periodic_deriv hp.ρ_reg.periodic))

theorem ψ_data : Reg (fun s => 1 / p.ρ s ^ 2) :=
  (Reg.const _).div hp.ρ_reg.square hp.ρ2_ne

theorem W_data : Reg (fun s => 1 / p.A s ^ 2 - p.f s * p.ξ s) :=
  ((Reg.const _).div hp.A_reg.square hp.A2_ne).sub (hp.f_reg.mul hp.ξ_reg)

theorem S_data : Reg (fun s => p.B s / p.A s) :=
  hp.B_reg.div hp.A_reg hp.A_ne

theorem ψ_smooth : ContDiff ℝ 7 p.ψ := hp.ψ_data.prim_smooth
theorem W_smooth : ContDiff ℝ 7 p.W := hp.W_data.prim_smooth
theorem S_smooth : ContDiff ℝ 7 p.S := hp.S_data.prim_smooth

theorem ψ_odd : Function.Odd p.ψ := hp.ψ_data.prim_odd
theorem W_odd : Function.Odd p.W := hp.W_data.prim_odd
theorem S_odd : Function.Odd p.S := hp.S_data.prim_odd

theorem ψ_quasi (s : ℝ) (m : ℤ) : p.ψ (s + m * T) = p.ψ s + m * (p.Φ * T) :=
  hp.ψ_data.quasi (div_mul_cancel₀ _ T_pos.ne') s m

theorem W_quasi (s : ℝ) (m : ℤ) : p.W (s + m * T) = p.W s + m * (p.c * (4 * Real.pi)) :=
  hp.W_data.quasi (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero)) s m

theorem S_quasi (s : ℝ) (m : ℤ) : p.S (s + m * T) = p.S s + m * (-p.Ω * T) :=
  hp.S_data.quasi (by rw [Ω, neg_neg]; exact div_mul_cancel₀ _ T_pos.ne') s m

theorem ψ_deriv (s : ℝ) : deriv p.ψ s = 1 / p.ρ s ^ 2 :=
  (hp.ψ_data.ftc s).deriv

theorem Φ_pos : 0 < p.Φ := by
  have hm : StrictMono p.ψ := strictMono_of_deriv_pos (by
    intro x
    rw [hp.ψ_deriv x]
    exact one_div_pos.mpr (pow_pos (hp.ρ_pos x) _))
  exact div_pos ((hp.ψ_odd.map_zero).symm.trans_lt (hm T_pos)) T_pos

theorem θ_smooth : ContDiff ℝ 7 p.θ :=
  hp.ψ_smooth.div contDiff_const (fun _ => hp.Φ_pos.ne')

theorem θ_deriv (s : ℝ) : deriv p.θ s = 1 / p.ρ s ^ 2 / p.Φ :=
  ((hp.ψ_data.ftc s).div_const p.Φ).deriv

theorem θ_odd : Function.Odd p.θ := by
  intro s
  simp only [θ, hp.ψ_odd s, neg_div]

theorem θ_quasi (s : ℝ) (m : ℤ) : p.θ (s + m * T) = p.θ s + m * T := by
  simp only [θ, hp.ψ_quasi]
  rw [add_div, mul_comm p.Φ, ← mul_assoc, mul_div_cancel_right₀ _ hp.Φ_pos.ne']

theorem θ_deriv_pos (s : ℝ) : 0 < deriv p.θ s := by
  rw [hp.θ_deriv]
  exact div_pos (one_div_pos.mpr (pow_pos (hp.ρ_pos s) _)) hp.Φ_pos

theorem θ_strictMono : StrictMono p.θ :=
  strictMono_of_deriv_pos hp.θ_deriv_pos

theorem θ_surjective : Function.Surjective p.θ := by
  intro x
  have h (n : ℤ) : p.θ (n * T) = n * T := by
    simpa only [hp.θ_odd.map_zero, zero_add] using hp.θ_quasi 0 n
  have l := (le_div_iff₀ T_pos).mp (Int.floor_le (x / T))
  have u := (div_le_iff₀ T_pos).mp (Int.le_ceil (x / T))
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (l.trans u)
    hp.θ_smooth.continuous.continuousOn ⟨(h _).trans_le l, u.trans_eq (h _).symm⟩
  exact ⟨z, hz⟩

def clockHomeo : ℝ ≃ₜ ℝ :=
  (hp.θ_strictMono.orderIsoOfSurjective _ hp.θ_surjective).toHomeomorph

theorem θ_has (s : ℝ) : HasDerivAt hp.clockHomeo (deriv p.θ s) s :=
  (hp.θ_smooth.differentiable (by decide) s).hasDerivAt

theorem θ_iθ (s : ℝ) : p.θ (p.iθ s) = s := hp.clockHomeo.apply_symm_apply s
theorem iθ_θ (s : ℝ) : p.iθ (p.θ s) = s := hp.clockHomeo.symm_apply_apply s

theorem iθ_odd : Function.Odd p.iθ := by
  intro s
  apply hp.θ_strictMono.injective
  rw [hp.θ_iθ, hp.θ_odd (p.iθ s), hp.θ_iθ]

theorem iθ_quasi (s : ℝ) (m : ℤ) : p.iθ (s + m * T) = p.iθ s + m * T := by
  apply hp.θ_strictMono.injective
  rw [hp.θ_iθ, hp.θ_quasi, hp.θ_iθ]

theorem iθ_smooth : ContDiff ℝ 7 p.iθ :=
  hp.clockHomeo.contDiff_symm_deriv (fun x => (hp.θ_deriv_pos x).ne') hp.θ_has hp.θ_smooth

theorem iθ_deriv (s : ℝ) : deriv p.iθ s = p.ρ (p.iθ s) ^ 2 * p.Φ := by
  have h : HasDerivAt p.iθ (deriv p.θ (p.iθ s))⁻¹ s :=
    hp.clockHomeo.toOpenPartialHomeomorph.hasDerivAt_symm (mem_univ s)
      (hp.θ_deriv_pos _).ne' (hp.θ_has _)
  rw [h.deriv, hp.θ_deriv, div_div, one_div, inv_inv]

theorem ground_smooth : ContDiff ℝ 5 p.ground := by
  have coe {f : ℝ → ℝ} (h : ContDiff ℝ 5 f) : ContDiff ℝ 5 (fun x => (f x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp h
  have a := hp.A_reg.C5
  have b := hp.ρ_reg.C5
  have x := hp.ξ_reg.C5
  have one : ContDiff ℝ 5 (fun _ : ℝ => (1 : ℝ)) := contDiff_const
  have two : ContDiff ℝ 5 (fun _ : ℝ => (2 : ℝ)) := contDiff_const
  have i : ContDiff ℝ 5 (fun _ : ℝ => Complex.I) := contDiff_const
  have rat := hp.ρ_reg.C5_deriv.div b hp.ρ_ne
  have u : ContDiff ℝ 5 (fun _ : ℝ => p.κ / (-p.c)) := contDiff_const
  have L := (x.div (b.pow 2) hp.ρ2_ne).add (one.div a hp.A_ne)
  have N := hp.ξ_reg.C5_deriv.sub (x.mul rat)
  have r := ((u.mul (hp.d_reg.C5.pow 2)).div two (fun _ => two_ne_zero)).neg
  have le : (5 : WithTop ℕ∞) ≤ 7 := by decide
  have j := (((u.div two (fun _ => two_ne_zero)).mul
    ((N.mul x).add (hp.W_smooth.of_le le))).neg.sub (hp.S_smooth.of_le le)).sub
      ((hp.ψ_smooth.of_le le).div two (fun _ => two_ne_zero))
  have pos (s : ℝ) := mul_pos (hp.A_pos s) (hp.ρ_pos s)
  have g := (coe (r.exp.div ((a.mul b).sqrt (fun s => (pos s).ne')) (fun s =>
    (Real.sqrt_pos.mpr (pos s)).ne'))).mul ((coe j).mul i).cexp
  have real := (one.div (b.pow 2) hp.ρ2_ne).add (hp.B_reg.C5.div a hp.A_ne)
  have imag := (hp.A_reg.C5_deriv.div a hp.A_ne).sub rat
  exact g.mul (((coe real).add ((coe imag).mul i)).sub
    ((coe u).mul (((coe L).add ((coe N).mul i)).pow 2)))

theorem ground_periodic (hc : p.c ≠ 0) : Function.Periodic p.ground T := by
  intro s
  have w := hp.W_quasi s 1
  have h := hp.S_quasi s 1
  have v := hp.ψ_quasi s 1
  simp only [Int.cast_one, one_mul] at w h v
  have phase (z : ℝ) :
      -(p.κ / (-p.c) / 2 * (z + p.W (s + T))) - p.S (s + T) - p.ψ (s + T) / 2 =
      -(p.κ / (-p.c) / 2 * (z + p.W s)) - p.S s - p.ψ s / 2 := by
    rw [w, h, v, κ]
    field_simp
    ring
  simp only [ground, phase,
    hp.A_reg.periodic s, hp.B_reg.periodic s, hp.ρ_reg.periodic s, hp.ξ_reg.periodic s,
    hp.d_reg.periodic s,
    periodic_deriv hp.A_reg.periodic s,
    periodic_deriv hp.ρ_reg.periodic s,
    periodic_deriv hp.ξ_reg.periodic s]

theorem ground_rev (s : ℝ) : p.ground (-s) = star (p.ground s) := by
  change _ = conj _
  simp only [ground, hp.W_odd s, hp.S_odd s, hp.ψ_odd s,
    hp.A_reg.even s, hp.B_reg.even s, hp.ρ_reg.even s, hp.ξ_reg.even s, hp.d_reg.even s,
    hp.A_reg.deriv_odd s, hp.ρ_reg.deriv_odd s, hp.ξ_reg.deriv_odd s,
    map_mul, map_add, map_sub, map_pow, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  -- Collect negations.
  simp only [neg_div, mul_neg, neg_mul, ← neg_add,
    show ∀ a b : ℝ, -a - -b = -(a-b) from fun _ _ => by ring,
    Complex.ofReal_neg]

theorem calculus_proof : p.Calculus where
  Φ_pos := hp.Φ_pos
  k := ((hp.B_reg.square).div hp.A_reg.square hp.A2_ne).sub hp.C_reg
  f := hp.f_reg
  d := hp.d_reg
  E := (hp.ρ_reg.div hp.A_reg hp.A_ne).square
  d_deriv := hp.d_deriv
  D_deriv s := (hp.D_has s).deriv
  D_smooth := hp.D_smooth
  D_odd := hp.D_odd
  D_periodic := hp.D_periodic
  ψ_smooth := hp.ψ_smooth
  ψ_deriv := hp.ψ_deriv
  ψ_odd := hp.ψ_odd
  ψ_quasi := hp.ψ_quasi
  W_smooth := hp.W_smooth
  W_deriv s := (hp.W_data.ftc s).deriv
  W_odd := hp.W_odd
  W_quasi := hp.W_quasi
  S_smooth := hp.S_smooth
  S_deriv s := (hp.S_data.ftc s).deriv
  S_odd := hp.S_odd
  S_quasi := hp.S_quasi
  θ_smooth := hp.θ_smooth
  θ_deriv := hp.θ_deriv
  θ_odd := hp.θ_odd
  θ_quasi := hp.θ_quasi
  iθ_smooth := hp.iθ_smooth
  iθ_deriv := hp.iθ_deriv
  iθ_odd := hp.iθ_odd
  iθ_quasi := hp.iθ_quasi
  θ_strictMono := hp.θ_strictMono
  θ_bijective := ⟨hp.θ_strictMono.injective, hp.θ_surjective⟩
  θ_iθ := hp.θ_iθ
  iθ_θ := hp.iθ_θ
  ground_smooth := hp.ground_smooth
  ground_periodic := hp.ground_periodic
  ground_rev := hp.ground_rev

end Valid

/-! ## The logarithmic example -/

namespace Logarithm

local notation "r" => Real.sqrt 2

theorem pos : 0 < Real.sqrt r := by positivity

theorem root_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem r_sq : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem k_eq (s : ℝ) : logarithm.k s = 2 := by norm_num [k, logarithm]
theorem f_eq (s : ℝ) : logarithm.f s = 2 := by norm_num [f, logarithm]

theorem valid : logarithm.Valid where
  A_reg := .const _
  B_reg := .const _
  C_reg := .const _
  ρ_reg := .const _
  ξ_reg := .const _
  A_pos _ := zero_lt_one
  ρ_pos _ := inv_pos.mpr pos
  ξ_pos _ := zero_lt_one
  vacuum s := by norm_num [logarithm]
  width s := by
    rw [k_eq]
    simp only [logarithm, deriv_const', zero_add, inv_pow, one_div, inv_inv]
    rw [← div_eq_mul_inv, div_eq_iff pos.ne', ← pow_succ, show 3+1=2*2 from rfl,
      pow_mul, root_sq, r_sq]
  center s := by rw [k_eq, f_eq]; simp [logarithm]

theorem W_eq (s : ℝ) : logarithm.W s = -s := by
  simp only [W, f_eq]
  norm_num [logarithm]

theorem S_eq (s : ℝ) : logarithm.S s = s * 2 := by
  simp [S, logarithm]

theorem ψ_eq (s : ℝ) : logarithm.ψ s = s * r := by
  simp only [ψ, logarithm, inv_pow, one_div, inv_inv, root_sq]
  simp

theorem Φ_eq : logarithm.Φ = r := by rw [Φ, ψ_eq, mul_div_cancel_left₀ _ T_pos.ne']
theorem Ω_eq : logarithm.Ω = -2 := by rw [Ω, S_eq, mul_div_cancel_left₀ _ T_pos.ne']

theorem c_eq : logarithm.c = -(1/2) := by
  rw [c, W_eq, div_eq_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  ring

theorem u_eq : logarithm.κ / (-logarithm.c) = 4 + r := by
  rw [κ, Ω_eq, Φ_eq, c_eq]
  ring

def amplitude : ℝ :=
  Real.exp (-((4+r)*r/2)) / Real.sqrt ((Real.sqrt r)⁻¹)

theorem ground_val (s : ℝ) :
    logarithm.ground s = ((amplitude * (-(14 + 10*r)) : ℝ) : ℂ) := by
  simp only [ground, u_eq, W_eq, S_eq, ψ_eq, d]
  simp only [logarithm, deriv_const, one_div, inv_pow, inv_inv, root_sq,
    zero_div, one_mul, zero_mul, sub_zero, zero_add]
  rw [show -((4+r)/2 * -s) - s * 2 - s * r / 2 = 0 by ring]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_zero, div_one,
    inv_one]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  rw [show r + 2 - (4+r) * (r + 1)^2 = -(14 + 10*r) by
    linear_combination -(6 + r)*r_sq]
  rfl

theorem signs : logarithm.SignTest where
  c_neg := by rw [c_eq]; norm_num
  κ_pos := by rw [κ, Ω_eq, Φ_eq, neg_neg]; positivity
  Φ_gt := by rw [Φ_eq, Real.lt_sqrt (by norm_num)]; norm_num
  Φ_lt := by rw [Φ_eq, Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  gMean_ne := by
    simp only [gMean, ground_val, Complex.ofReal_re, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ T_pos.ne']
    have h : 0 < amplitude := by unfold amplitude; positivity
    exact mul_ne_zero h.ne' (neg_ne_zero.mpr (by positivity))

end Logarithm

/-! ## Stability of signs through spiking

Following ADS, "The ground-state mean". The mean is computed without
using derivatives across the circuit of the recovered components,
or bounds for the spiked curvature. We track **bounded a.e.
convergence** of the quantities involved. Primitive values converge
even at the inputs on crossings.

In particular this avoids a uniform perturbation theory in the
second derivatives at spikes.
-/

open MeasureTheory

section

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

/-- Bounded convergence on the circuit. -/
structure BC (u : ℕ → ℝ → E) (f : ℝ → E) : Prop where
  bounded : ∃ s, IsCompact s ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc 0 T, u n x ∈ s
  ae : ∀ᵐ x : ℝ, x ∈ Icc 0 T → Tendsto (fun n => u n x) atTop (𝓝 (f x))

namespace BC

variable {u v : ℕ → ℝ → E} {f g : ℝ → E}

theorem pair (h : BC u f) (k : BC v g) :
    BC (fun n x => (u n x, v n x)) (fun x => (f x, g x)) where
  bounded := by
    obtain ⟨_, hs, hs'⟩ := h.bounded
    obtain ⟨_, ht, ht'⟩ := k.bounded
    exact ⟨_, hs.prod ht, (hs'.and ht').mono fun _ e x hx => ⟨e.1 x hx, e.2 x hx⟩⟩
  ae := (h.ae.and k.ae).mono fun _ e hx => (e.1 hx).prodMk_nhds (e.2 hx)

theorem map (h : BC u f) {p : E → F} (hp : Continuous p) :
    BC (fun n x => p (u n x)) (fun x => p (f x)) where
  bounded := by
    obtain ⟨_, hs, hs'⟩ := h.bounded
    exact ⟨_, hs.image hp, hs'.mono fun _ e x hx => ⟨_, e x hx, rfl⟩⟩
  ae := h.ae.mono fun _ e hx => (hp.tendsto _).comp (e hx)

theorem constant {c : ℕ → E} {e : E} (h : Tendsto c atTop (𝓝 e)) :
    BC (fun n _ => c n) (fun _ => e) where
  bounded := ⟨_, h.isCompact_insert_range, Eventually.of_forall fun n _ _ =>
    mem_insert_of_mem _ (mem_range_self n)⟩
  ae := Eventually.of_forall fun _ _ => h

theorem const (e : E) : BC (fun _ _ => e) (fun _ => e) :=
  constant tendsto_const_nhds

theorem neg [Neg E] [ContinuousNeg E] (h : BC u f) :
    BC (fun n x => -u n x) (fun x => -f x) :=
  h.map continuous_neg

theorem add [Add E] [ContinuousAdd E] (h : BC u f) (k : BC v g) :
    BC (fun n x => u n x + v n x) (fun x => f x + g x) :=
  (h.pair k).map continuous_add

theorem sub [Sub E] [ContinuousSub E] (h : BC u f) (k : BC v g) :
    BC (fun n x => u n x - v n x) (fun x => f x - g x) :=
  (h.pair k).map continuous_sub

theorem mul [Mul E] [ContinuousMul E] (h : BC u f) (k : BC v g) :
    BC (fun n x => u n x * v n x) (fun x => f x * g x) :=
  (h.pair k).map continuous_mul

theorem square [Monoid E] [ContinuousMul E] (h : BC u f) :
    BC (fun n x => u n x ^ 2) (fun x => f x ^ 2) := by
  simpa only [sq] using h.mul h

end BC
end

namespace BC
variable {u v : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem divide (h : BC u f)
    (k : BC (fun n x => (v n x)⁻¹) (fun x => (g x)⁻¹)) :
    BC (fun n x => u n x / v n x) (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using h.mul k

theorem div_const (h : BC u f) (r : ℝ) :
    BC (fun n x => u n x / r) (fun x => f x / r) :=
  h.divide (.const _)

theorem bound_test (ha : ∀ᵐ x : ℝ, x ∈ Icc 0 T → Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    {M : ℝ} (hb : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 T, |u n x| ≤ M) : BC u f :=
  ⟨⟨_, isCompact_Icc, hb.mono fun _ e x hx => abs_le.mp (e x hx)⟩, ha⟩

theorem norm_bound (h : BC u f) :
    ∃ M ≥ 0, ∀ᶠ n in atTop, ∀ x ∈ Icc 0 T, ‖u n x‖ ≤ M := by
  obtain ⟨_, hs, h⟩ := h.bounded
  obtain ⟨M, hm⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  exact ⟨_, le_max_left 0 M, h.mono fun _ e x hx => (hm _ (e x hx)).trans (le_max_right _ _)⟩

theorem seg {x : ℝ} (hx : x ∈ Icc 0 T) : uIoc 0 x ⊆ Icc 0 T := by
  rw [uIoc_of_le hx.1]
  exact fun _ hy => ⟨hy.1.le, hy.2.trans hx.2⟩

theorem integrate (h : BC u f) (hc : ∀ n, Continuous (u n))
    {x : ℝ} (hx : x ∈ Icc 0 T) :
    Tendsto (fun n => prim (u n) x) atTop (𝓝 (prim f x)) := by
  obtain ⟨M, _, hb⟩ := h.norm_bound
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun n => (hc n).aestronglyMeasurable
  · exact hb.mono fun _ e => Eventually.of_forall fun _ hy => e _ (seg hx hy)
  · exact intervalIntegrable_const
  · exact h.ae.mono fun _ e hy => e (seg hx hy)

theorem primitive (h : BC u f) (hc : ∀ n, Continuous (u n)) :
    BC (fun n => prim (u n)) (prim f) := by
  obtain ⟨M, hm, hb⟩ := h.norm_bound
  refine bound_test (M := M * T) (Eventually.of_forall fun _ hx => h.integrate hc hx)
    (hb.mono fun n e x hx => ?_)
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun _ hy => e _ (seg hx hy))).trans ?_
  rw [sub_zero, abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_left hx.2 hm

end BC

/-- Convergence input for stability of signs. -/
structure Link (p : Model) (q : ℕ → Model) : Prop where
  A : BC (fun n => (q n).A) (p.A)
  B : BC (fun n => (q n).B) (p.B)
  ρ : BC (fun n => (q n).ρ) (p.ρ)
  ξ : BC (fun n => (q n).ξ) (p.ξ)
  derivA : BC (fun n => deriv (q n).A) (deriv p.A)
  derivρ : BC (fun n => deriv (q n).ρ) (deriv p.ρ)
  derivξ : BC (fun n => deriv (q n).ξ) (deriv p.ξ)
  invA : BC (fun n => fun x => ((q n).A x)⁻¹) (fun x => (p.A x)⁻¹)
  invρ : BC (fun n => fun x => ((q n).ρ x)⁻¹) (fun x => (p.ρ x)⁻¹)

theorem Link.signs {p : Model} {q : ℕ → Model}
    (h : Link p q) (hs : p.SignTest) (hq : ∀ n, (q n).Valid) :
    ∀ᶠ n in atTop, (q n).SignTest := by
  have a : BC (fun n x => ((q n).A x ^ 2)⁻¹) (fun x => (p.A x ^ 2)⁻¹) := by
    simpa only [inv_pow] using h.invA.square
  have b : BC (fun n x => ((q n).ρ x ^ 2)⁻¹) (fun x => (p.ρ x ^ 2)⁻¹) := by
    simpa only [inv_pow] using h.invρ.square
  have one := BC.const (1:ℝ)
  have ψ := one.divide b
  have W := (one.divide a).sub ((h.B.divide a).mul h.ξ)
  have S := h.B.divide h.invA
  have hT : T ∈ Icc 0 T := ⟨T_pos.le, le_rfl⟩
  have cψ (n : ℕ) := (hq n).ψ_data.smooth.continuous
  have bψ : BC (fun n => (q n).ψ) p.ψ := ψ.primitive cψ
  have cW (n : ℕ) := (hq n).W_data.smooth.continuous
  have bW : BC (fun n => (q n).W) p.W := W.primitive cW
  have cS (n : ℕ) := (hq n).S_data.smooth.continuous
  have bS : BC (fun n => (q n).S) p.S := S.primitive cS
  have tΦ : Tendsto (fun n => (q n).Φ) atTop (𝓝 p.Φ) :=
    (ψ.integrate cψ hT).div_const _
  have tc : Tendsto (fun n => (q n).c) atTop (𝓝 p.c) :=
    (W.integrate cW hT).div_const _
  have tΩ : Tendsto (fun n => (q n).Ω) atTop (𝓝 p.Ω) :=
    ((S.integrate cS hT).div_const _).neg
  have tκ : Tendsto (fun n => (q n).κ) atTop (𝓝 p.κ) :=
    tΩ.neg.add (tΦ.div_const 2)
  have bg : BC (fun n => (q n).ground) p.ground := by
    have d := h.ξ.divide h.invρ
    have invsq : BC (fun n x => (Real.sqrt ((q n).A x * (q n).ρ x))⁻¹)
        (fun x => (Real.sqrt (p.A x * p.ρ x))⁻¹) := by
      simpa only [← Real.sqrt_inv, mul_inv] using (h.invA.mul h.invρ).map Real.continuous_sqrt
    have coe {f : ℕ → ℝ → ℝ} {g} (k : BC f g) := k.map Complex.continuous_ofReal
    have i := BC.const Complex.I
    have rat := h.derivρ.divide h.invρ
    have u := BC.constant (tκ.div tc.neg (neg_ne_zero.mpr hs.c_neg.ne))
    have L := (h.ξ.divide b).add (one.divide h.invA)
    have N := h.derivξ.sub (h.ξ.mul rat)
    have r := ((u.mul d.square).div_const 2).neg
    have j := (((u.div_const 2).mul ((N.mul h.ξ).add bW)).neg.sub bS).sub (bψ.div_const 2)
    have g := (coe ((r.map Real.continuous_exp).divide invsq)).mul
      (((coe j).mul i).map Complex.continuous_exp)
    have real := ψ.add S
    have imag := (h.derivA.divide h.invA).sub rat
    exact g.mul (((coe real).add ((coe imag).mul i)).sub
      ((coe u).mul ((coe L).add ((coe N).mul i)).square))
  have tg : Tendsto (fun n => (q n).gMean) atTop (𝓝 p.gMean) :=
    ((bg.map Complex.continuous_re).integrate
      (fun n => Complex.continuous_re.comp (hq n).ground_smooth.continuous) hT).div_const _
  filter_upwards [tc.eventually (gt_mem_nhds hs.c_neg),
    tκ.eventually (lt_mem_nhds hs.κ_pos), tΦ.eventually (lt_mem_nhds hs.Φ_gt),
    tΦ.eventually (gt_mem_nhds hs.Φ_lt), tg.eventually_ne hs.gMean_ne]
    with n h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩

/-- Metric error estimate transfers convergence. -/
theorem transfer {ι : Type} {l : Filter ι} {ε u v : ι → ℝ} {x : ℝ}
    (ht : Tendsto ε l (𝓝 0)) (hu : Tendsto u l (𝓝 x))
    (hc : ∀ᶠ i in l, |u i - v i| ≤ ε i) :
    Tendsto v l (𝓝 x) := by
  have h : Tendsto (fun i => u i - v i) l (𝓝 0) := squeeze_zero_norm' hc ht
  simpa only [sub_sub_cancel, sub_zero] using hu.sub h

theorem link_spikes {p : Model} {q : ℕ → Model} {ε : ℕ → ℝ} {M : ℝ}
    (hp : p.Valid) (ht : Tendsto ε atTop (𝓝 0))
    (hb : ∀ n, (q n).Bound M) (hc : ∀ n, p.CloseOff (q n) (ε n)) :
    Link p q := by
  let good (n : ℕ) (x : ℝ) := ε n ≤ x ∧ x ≤ Real.pi - ε n ∨
    Real.pi + ε n ≤ x ∧ x ≤ T - ε n
  have ha : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∀ᶠ n in atTop, good n x := by
    have hne (y : ℝ) : ∀ᵐ x : ℝ, x ≠ y := by
      simp [ae_iff]
    have low {r} (hr : 0 < r) : ∀ᶠ n in atTop, ε n ≤ r :=
      ht.eventually (ge_mem_nhds hr)
    filter_upwards [hne 0, hne Real.pi, hne T] with x h0 hπ hT hx
    rcases lt_or_gt_of_ne hπ with hl | hr
    · filter_upwards [low (hx.1.lt_of_ne h0.symm), low (sub_pos.mpr hl)]
        with n hn hn' using .inl ⟨hn, le_sub_comm.mp hn'⟩
    · filter_upwards [low (sub_pos.mpr hr), low (sub_pos.mpr (hx.2.lt_of_ne hT))]
        with n hn hn' using .inr ⟨by rwa [add_comm, ← le_sub_iff_add_le], le_sub_comm.mp hn'⟩
  constructor
  all_goals
    refine BC.bound_test (M := M) ?_ (Eventually.of_forall fun n x _ => ?_)
    case refine_2 =>
      rcases hb n x with ⟨_, _, _, _, _, _, _, _, _⟩
      assumption
    refine ha.mono fun x h hx => ?_
    first
    | refine Tendsto.inv₀ ?_ (hp.A_ne x)
    | refine Tendsto.inv₀ ?_ (hp.ρ_ne x)
    | skip
    apply transfer ht tendsto_const_nhds
    refine (h hx).mono fun n hn => ?_
    rcases hc n x hn with ⟨_, _, _, _, _, _, _⟩
    assumption

theorem signs_open {p : Model} (hp : p.Valid) (hs : p.SignTest) (M : ℝ) :
    ∃ ε > 0, ∀ q : Model, q.Valid → q.Bound M → p.CloseOff q ε → q.SignTest := by
  by_contra! hn
  obtain ⟨ε, -, hpos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose q hq hb hc hbad using fun n => hn (ε n) (hpos n)
  obtain ⟨n, h⟩ := ((link_spikes hp ht hb hc).signs hs hq).exists
  exact hbad n h

/-! ## Openness of the full interaction condition

The shape tests require no separately-supplied quantitative gaps.
In particular a near collision is handled locally near a collision
of the real model. On the diagonal, one of the first two tests has
nonzero derivative. At a reflection collision it is the third test
that is locally injective, even for nearby profiles.
-/

theorem on_compact {X : Type} [TopologicalSpace X] {s : Set X} {p : ℕ → X → Prop}
    (hs : IsCompact s)
    (h : ∀ x ∈ s, ∀ᶠ z in atTop ×ˢ 𝓝 x, p z.1 z.2) :
    ∀ᶠ n in atTop, ∀ x ∈ s, p n x := by
  have aux x (hx : x ∈ s) : ∃ u ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ u, p n y :=
    let ⟨_, hp, _, hq, g⟩ := eventually_prod_iff.mp (h x hx)
    ⟨_, hq, hp.mono fun _ e _ hy => g e hy⟩
  choose u hu g using aux
  obtain ⟨t, ht⟩ := hs.elim_nhds_subcover' u hu
  have h' : ∀ᶠ n in atTop, ∀ x ∈ t, ∀ y ∈ u x.1 x.2, p n y :=
    (t.eventually_all).mpr fun x _ => g x.1 x.2
  exact h'.mono fun _ k y hy =>
    let ⟨x, hx, hy⟩ := mem_iUnion₂.mp (ht hy)
    k x hx y hy

/-- Continuous convergence. -/
def Tracks (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, Tendsto (fun z => u z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))

namespace Tracks

variable {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}

theorem of_error {ε : ℕ → ℝ} (ht : Tendsto ε atTop (𝓝 0))
    (hf : Continuous f) (hc : ∀ n x, |f x - u n x| ≤ ε n) :
    Tracks u f := fun x =>
  transfer (ht.comp tendsto_fst) ((hf.tendsto x).comp tendsto_snd)
    (Eventually.of_forall fun z => hc z.1 z.2)

theorem along {ι : Type} {l : Filter ι} {n : ι → ℕ} {s : ι → ℝ} {x : ℝ}
    (h : Tracks u f) (hn : Tendsto n l atTop) (hs : Tendsto s l (𝓝 x)) :
    Tendsto (fun i => u (n i) (s i)) l (𝓝 (f x)) :=
  (h x).comp (hn.prodMk hs)

theorem pointwise (h : Tracks u f) (x : ℝ) :
    Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
  h.along tendsto_id tendsto_const_nhds

theorem bc (h : Tracks u f) (hf : Continuous f) : BC u f := by
  have hs : IsCompact (Icc 0 T) := isCompact_Icc
  obtain ⟨M, hm⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  refine BC.bound_test (Eventually.of_forall fun _ _ => h.pointwise _)
    (M := M+1) (on_compact hs ?_)
  exact fun x hx => (h x).abs.eventually
    (ge_mem_nhds ((hm _ hx).trans_lt (lt_add_one _)))

end Tracks

structure TracksDer (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  diff (n : ℕ) : Differentiable ℝ (u n)
  diff_lim : Differentiable ℝ f
  val : Tracks u f
  der : Tracks (fun n => deriv (u n)) (deriv f)

namespace TracksDer

variable {u v : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}

theorem sub (h : TracksDer u f) (k : TracksDer v g) :
    TracksDer (fun n x => u n x - v n x) (fun x => f x - g x) where
  diff n := (h.diff n).sub (k.diff n)
  diff_lim := h.diff_lim.sub k.diff_lim
  val x := (h.val x).sub (k.val x)
  der x := by
    simp only [deriv_fun_sub (h.diff _ _) (k.diff _ _),
      deriv_fun_sub (h.diff_lim _) (k.diff_lim _)]
    exact (h.der x).sub (k.der x)

theorem mul (h : TracksDer u f) (k : TracksDer v g) :
    TracksDer (fun n x => u n x * v n x) (fun x => f x * g x) where
  diff n := (h.diff n).mul (k.diff n)
  diff_lim := h.diff_lim.mul k.diff_lim
  val x := (h.val x).mul (k.val x)
  der x := by
    simp only [deriv_fun_mul (h.diff _ _) (k.diff _ _),
      deriv_fun_mul (h.diff_lim _) (k.diff_lim _)]
    exact ((h.der x).mul (k.val x)).add ((h.val x).mul (k.der x))

theorem square (h : TracksDer u f) :
    TracksDer (fun n x => u n x ^ 2) (fun x => f x ^ 2) := by
  simpa only [sq] using h.mul h

theorem div (h : TracksDer u f) (k : TracksDer v g)
    (hv : ∀ n x, v n x ≠ 0) (hg : ∀ x, g x ≠ 0) :
    TracksDer (fun n x => u n x / v n x) (fun x => f x / g x) where
  diff n := (h.diff n).div (k.diff n) (hv n)
  diff_lim := h.diff_lim.div k.diff_lim hg
  val x := (h.val x).div (k.val x) (hg x)
  der x := by
    simp only [deriv_fun_div (h.diff _ _) (k.diff _ _) (hv _ _),
      deriv_fun_div (h.diff_lim _) (k.diff_lim _) (hg _)]
    exact (((h.der x).mul (k.val x)).sub ((h.val x).mul (k.der x))).div
      ((k.val x).pow 2) (pow_ne_zero 2 (hg x))

theorem bc (h : TracksDer u f) : BC u f :=
  h.val.bc h.diff_lim.continuous

theorem bc_inv (h : TracksDer u f) (hf : ∀ x, f x ≠ 0) :
    BC (fun n x => (u n x)⁻¹) (fun x => (f x)⁻¹) :=
  Tracks.bc (fun x => (h.val x).inv₀ (hf x)) (h.diff_lim.continuous.inv₀ hf)

/-- Local injectivity persists. -/
theorem inj {ι : Type} {l : Filter ι} {n : ι → ℕ} {s t : ι → ℝ} {x : ℝ}
    (h : TracksDer u f) (hx : deriv f x ≠ 0)
    (hn : Tendsto n l atTop) (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 x)) :
    ∀ᶠ i in l, u (n i) (s i) = u (n i) (t i) → s i = t i := by
  obtain ⟨_, hp, _, hq, hd⟩ := eventually_prod_iff.mp ((h.der x).eventually_ne hx)
  obtain ⟨a, b, hab, hk⟩ := mem_nhds_iff_exists_Ioo_subset.mp hq
  have hab' := Ioo_mem_nhds hab.1 hab.2
  filter_upwards [hn.eventually hp, hs.eventually hab', ht.eventually hab'] with i hi hs ht he
  have aux {y z : ℝ} (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b)
      (e : u (n i) y = u (n i) z) : z ≤ y := by
    by_contra! hyz
    obtain ⟨_, hw, g⟩ := exists_deriv_eq_zero hyz (h.diff (n i)).continuous.continuousOn e
    exact hd hi (hk ⟨hy.1.trans hw.1, hw.2.trans hz.2⟩) g
  exact (aux ht hs he.symm).antisymm (aux hs ht he)

end TracksDer

theorem trackReg {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {ε : ℕ → ℝ}
    (ht : Tendsto ε atTop (𝓝 0)) (hf : Reg f) (hu : ∀ n, Reg (u n))
    (hc : ∀ n x j, j ≤ 6 →
      |iteratedDeriv j f x - iteratedDeriv j (u n) x| ≤ ε n) :
    TracksDer u f where
  diff n := (hu n).diff
  diff_lim := hf.diff
  val := Tracks.of_error ht hf.diff.continuous fun n x => by
    simpa only [iteratedDeriv_zero] using hc n x 0 (by decide)
  der := Tracks.of_error ht hf.C5_deriv.continuous fun n x => by
    simpa only [iteratedDeriv_one] using hc n x 1 (by decide)

/-- The part of C⁶ convergence needed for openness. Only first derivatives of
the primary data: the differential equation supplies extra regularity of D. -/
structure Approach (p : Model) (q : ℕ → Model) : Prop where
  good : p.JCond
  valid (n : ℕ) : (q n).Valid
  A : TracksDer (fun n => (q n).A) p.A
  B : TracksDer (fun n => (q n).B) p.B
  ρ : TracksDer (fun n => (q n).ρ) p.ρ
  ξ : TracksDer (fun n => (q n).ξ) p.ξ

namespace Approach

variable {p : Model} {q : ℕ → Model} (h : Approach p q)
include h

theorem valid_lim : p.Valid := h.good.toValid

theorem link : Link p q where
  A := h.A.bc
  B := h.B.bc
  ρ := h.ρ.bc
  ξ := h.ξ.bc
  derivA := h.A.der.bc h.good.A_reg.C5_deriv.continuous
  derivρ := h.ρ.der.bc h.good.ρ_reg.C5_deriv.continuous
  derivξ := h.ξ.der.bc h.good.ξ_reg.C5_deriv.continuous
  invA := h.A.bc_inv h.valid_lim.A_ne
  invρ := h.ρ.bc_inv h.valid_lim.ρ_ne

theorem d_track : TracksDer (fun n => (q n).d) p.d :=
  h.ξ.div h.ρ (fun n => (h.valid n).ρ_ne) h.valid_lim.ρ_ne

theorem f_track : TracksDer (fun n => (q n).f) p.f :=
  h.B.div h.A.square (fun n => (h.valid n).A2_ne) h.valid_lim.A2_ne

theorem E_track : TracksDer (fun n => (q n).E) p.E :=
  (h.ρ.div h.A (fun n => (h.valid n).A_ne) h.valid_lim.A_ne).square

theorem deriv_D_track : TracksDer (fun n => deriv (q n).D) (deriv p.D) := by
  have id {r : Model} (hr : r.Valid) := funext hr.calculus_proof.D_deriv
  simp only [id h.valid_lim, id (h.valid _)]
  exact (h.ρ.mul h.f_track).sub
    (h.d_track.div h.ρ.square (fun n => (h.valid n).ρ2_ne) h.valid_lim.ρ2_ne)

theorem D_track : TracksDer (fun n => (q n).D) p.D where
  diff n _ := ((h.valid n).D_has _).differentiableAt
  diff_lim _ := (h.valid_lim.D_has _).differentiableAt
  val x := ((h.ρ.val x).mul (h.ξ.der x)).sub ((h.ξ.val x).mul (h.ρ.der x))
  der := h.deriv_D_track.val

end Approach

namespace SameAngle

variable {x y z : ℝ}

theorem symm (h : SameAngle x y) : SameAngle y x := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by rw [Int.cast_neg]; ring⟩

theorem trans (h : SameAngle x y) (g : SameAngle y z) : SameAngle x z := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, rfl⟩ := g
  exact ⟨j+k, by rw [Int.cast_add, add_mul, add_assoc]⟩

theorem neg (h : SameAngle x y) : SameAngle (-x) (-y) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨-k, by rw [Int.cast_neg]; ring⟩

theorem eq {u : ℝ → ℝ} (h : SameAngle x y) (hp : Function.Periodic u T) : u x = u y := by
  obtain ⟨k, rfl⟩ := h
  exact hp.int_mul k y

theorem normalize (x : ℝ) : ∃ y ∈ Icc 0 T, SameAngle x y := by
  obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico T_pos x 0).exists
  rw [zero_add, zsmul_eq_mul] at hm
  exact ⟨_, Ico_subset_Icc_self hm, m, (sub_add_cancel _ _).symm⟩

end SameAngle

namespace Approach

variable {p : Model} {q : ℕ → Model} (h : Approach p q)
include h

theorem critical_local (x : ℝ) :
    ∀ᶠ z in atTop ×ˢ 𝓝 x, deriv (q z.1).D z.2 = 0 →
      deriv (deriv (q z.1).D) z.2 ≠ 0 ∧ (q z.1).D z.2 ≠ 0 := by
  by_cases hx : deriv p.D x = 0
  · filter_upwards [(h.deriv_D_track.der x).eventually_ne (h.good.morse x hx),
      (h.D_track.val x).eventually_ne (h.good.crit_ne x hx)]
      with _ h1 h2 using fun _ => ⟨h1, h2⟩
  · filter_upwards [(h.D_track.der x).eventually_ne hx] with _ g e using (g e).elim

theorem critical :
    ∀ᶠ n in atTop, ∀ x, deriv (q n).D x = 0 →
      deriv (deriv (q n).D) x ≠ 0 ∧ (q n).D x ≠ 0 := by
  let P n x := deriv (q n).D x = 0 → deriv (deriv (q n).D) x ≠ 0 ∧ (q n).D x ≠ 0
  have e : ∀ᶠ n in atTop, ∀ x ∈ Icc 0 T, P n x :=
    on_compact isCompact_Icc fun x _ => h.critical_local x
  filter_upwards [e] with n hn x
  obtain ⟨y, hy, g⟩ := SameAngle.normalize x
  have hp := (h.valid n).D_periodic
  rw [g.eq hp, g.eq (periodic_deriv hp), g.eq (periodic_deriv (periodic_deriv hp))]
  exact hn y hy

end Approach

theorem TracksDer.angle {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {ι : Type} {l : Filter ι} {n : ι → ℕ} {s t : ι → ℝ} {x y : ℝ}
    (h : TracksDer u f) (hp : ∀ j, Function.Periodic (u j) T)
    (hg : SameAngle x y) (hx : deriv f x ≠ 0)
    (hn : Tendsto n l atTop) (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 y)) :
    ∀ᶠ i in l, u (n i) (s i) = u (n i) (t i) → SameAngle (s i) (t i) := by
  obtain ⟨k, rfl⟩ := hg
  filter_upwards [h.inj hx hn hs (ht.add tendsto_const_nhds)] with i hi huv
  exact ⟨k, hi (huv.trans ((hp _).int_mul k _).symm)⟩

theorem TracksDer.compat {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {ι : Type} {l : Filter ι} {n : ι → ℕ} {s t : ι → ℝ} {x y : ℝ}
    (h : TracksDer u f)
    (hn : Tendsto n l atTop) (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 y)) :
    ∀ᶠ i in l, u (n i) (s i) = u (n i) (t i) → f x = f y := by
  by_cases e : f x = f y
  · exact Eventually.of_forall fun _ _ => e
  filter_upwards [((h.val.along hn hs).sub (h.val.along hn ht)).eventually_ne (sub_ne_zero.mpr e)]
    with _ hne he using (hne (sub_eq_zero.mpr he)).elim

namespace Approach

def Separate (p : Model) (s t : ℝ) : Prop :=
  ¬ SameAngle s t → p.d s = p.d t → p.D s = p.D t → p.E s = p.E t →
    SameAngle s (-t) ∧ p.D s = 0 ∧ deriv p.E s ≠ 0

variable {p : Model} {q : ℕ → Model} (h : Approach p q)
include h

theorem local_separation {ι : Type} {l : Filter ι} {n : ι → ℕ}
    {s t : ι → ℝ} {x y : ℝ}
    (hn : Tendsto n l atTop) (hs : Tendsto s l (𝓝 x)) (ht : Tendsto t l (𝓝 y)) :
    ∀ᶠ i in l, Separate (q (n i)) (s i) (t i) := by
  by_cases hg : SameAngle x y
  · by_cases hD : deriv p.D x = 0
    · have hd : deriv p.d x ≠ 0 := by
        rw [h.valid_lim.d_deriv]
        exact div_ne_zero (h.good.crit_ne x hD) (h.valid_lim.ρ2_ne x)
      filter_upwards [h.d_track.angle (fun j => (h.valid j).d_reg.periodic) hg hd hn hs ht]
        with _ hi he hv using (he (hi hv)).elim
    · filter_upwards [h.D_track.angle (fun j => (h.valid j).D_periodic) hg hD hn hs ht]
        with _ hi he _ hv using (he (hi hv)).elim
  by_cases he : p.d x = p.d y ∧ p.D x = p.D y ∧ p.E x = p.E y
  · obtain ⟨ha, -, hb⟩ := h.good.triple x y hg he.1 he.2.1 he.2.2
    have e j := (h.valid j).calculus_proof.E
    filter_upwards [h.E_track.angle (fun j => (e j).periodic) ha hb hn hs ht.neg,
      (h.E_track.der.along hn hs).eventually_ne hb]
      with i hi hne _ _ hD hE
    have ha' := hi (hE.trans ((e _).even (t i)).symm)
    refine ⟨ha', ?_, hne⟩
    have z := ha'.eq (h.valid (n i)).D_periodic
    rw [(h.valid _).D_odd (t i), ← hD] at z
    exact neg_eq_self.mp z.symm
  · filter_upwards [h.d_track.compat hn hs ht, h.D_track.compat hn hs ht,
      h.E_track.compat hn hs ht] with i h1 h2 h3 _ hd hD hE
    exact (he ⟨h1 hd, h2 hD, h3 hE⟩).elim

theorem separation : ∀ᶠ n in atTop, ∀ s t, Separate (q n) s t := by
  have e : ∀ᶠ n in atTop, ∀ z ∈ Icc 0 T ×ˢ Icc 0 T, Separate (q n) z.1 z.2 := by
    refine on_compact (isCompact_Icc.prod isCompact_Icc) ?_
    intro z _
    have hz : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
    exact h.local_separation tendsto_fst ((continuous_fst.tendsto z).comp hz)
      ((continuous_snd.tendsto z).comp hz)
  filter_upwards [e] with n hn s t
  obtain ⟨x, hx, sx⟩ := SameAngle.normalize s
  obtain ⟨y, hy, ty⟩ := SameAngle.normalize t
  have d := (h.valid n).d_reg.periodic
  have D := (h.valid n).D_periodic
  have E := (h.valid n).calculus_proof.E.periodic
  unfold Separate
  rw [sx.eq d, ty.eq d, sx.eq D, ty.eq D, sx.eq E, ty.eq E, sx.eq (periodic_deriv E)]
  intro hne hd hD hE
  obtain ⟨ha, h'⟩ := hn (x,y) ⟨hx, hy⟩ (fun e => hne ((sx.trans e).trans ty.symm)) hd hD hE
  exact ⟨(sx.trans ha).trans ty.symm.neg, h'⟩

theorem stable : ∀ᶠ n in atTop, (q n).JCond := by
  have hs : p.SignTest :=
    ⟨h.good.c_neg, h.good.κ_pos, h.good.Φ_gt, h.good.Φ_lt, h.good.gMean_ne⟩
  obtain ⟨s, t, hst⟩ := h.good.A_var
  filter_upwards [h.link.signs hs h.valid, h.critical, h.separation,
    ((h.A.val.pointwise s).sub (h.A.val.pointwise t)).eventually_ne (sub_ne_zero.mpr hst)]
    with n hs' hcrit hsep hne
  exact { h.valid n, hs' with
    A_var := ⟨s, t, sub_ne_zero.mp hne⟩
    morse := fun x hx => (hcrit x hx).1
    crit_ne := fun x hx => (hcrit x hx).2
    triple := hsep }

end Approach

theorem jcond_open {p : Model} (hp : p.JCond) :
    ∃ ε > 0, ∀ q : Model, q.Valid → p.C6Close q ε → q.JCond := by
  by_contra! hn
  obtain ⟨ε, -, hpos, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose q hq hc hbad using fun n => hn (ε n) (hpos n)
  have h : Approach p q := {
    good := hp, valid := hq
    A := trackReg ht hp.A_reg (fun n => (hq n).A_reg)
      (fun n x j hj => (hc n x j hj).1)
    B := trackReg ht hp.B_reg (fun n => (hq n).B_reg)
      (fun n x j hj => (hc n x j hj).2.1)
    ρ := trackReg ht hp.ρ_reg (fun n => (hq n).ρ_reg)
      (fun n x j hj => (hc n x j hj).2.2.2.1)
    ξ := trackReg ht hp.ξ_reg (fun n => (hq n).ξ_reg)
      (fun n x j hj => (hc n x j hj).2.2.2.2) }
  obtain ⟨n, g⟩ := h.stable.exists
  exact hbad n g

/-- The real-model theory of oscillator data. -/
public theorem theory : ModelTheory where
  calculus hp := hp.calculus_proof
  jcond_open := jcond_open
  signs_open := signs_open
  log_valid := Logarithm.valid
  log_signs := Logarithm.signs

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Model.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Model
