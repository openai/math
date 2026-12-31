module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.System
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Ratio

/-!
# Parameters and shape equations
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

open Euler Real

def beta (a : Wedge) := a 0 + a 1

def frac (a : Wedge) := a 0 / beta a

def param (a : Wedge) := (10 - 6 * frac a) * a.ratio .B / 7

def n (q : Model ℝ) := 1 - q.m

/-- Conditions on model parameters. -/
structure Fit (a : Wedge) (q : Model ℝ) : Prop where
  pos : a.Pos
  m : q.m = frac a
  r : q.r = a.ratio .B
  s : q.s = q.m * q.r
  μ : q.μ = a 2 / a.total
  k : q.k = n q * q.s * q.r / q.μ
  c : 2 * q.c = (1 + q.s) / (n q + q.m / (1 + q.r) ^ 2)
  d : q.d = q.c * beta a / (a.total * q.r ^ 3)
  cμ : q.cμ = q.c * q.μ
  cs : q.cs = q.c * q.s

section
variable {a : Wedge} (h : a.Pos)
include h

lemma beta_pos : 0 < beta a := add_pos (h _) (h _)

lemma frac_pos : 0 < frac a := div_pos (h _) (beta_pos h)

lemma frac_le (hle : a 0 ≤ a 1) : frac a ≤ 1 / 2 := by
  have hb := beta_pos h
  unfold frac
  rw [div_le_iff₀ hb, beta]
  est [hle]

lemma one_sub_frac : 1 - frac a = a 1 / beta a := by
  rw [frac, one_sub_div (beta_pos h).ne', beta, add_sub_cancel_left]

private def M₃ (a : Wedge) := a 2 / beta a

private def g (r : ℝ) := (2 + r) / (1 + r) ^ 2

private def num (m r : ℝ) := 1 + m * r - r ^ 3 * (1 - m + m / (1 + r) ^ 2)

omit h in
private lemma g_pos {r : ℝ} (hr : 0 < r) : 0 < g r :=
  div_pos (add_pos zero_lt_two hr) (pow_pos (add_pos zero_lt_one hr) _)

omit h in
private lemma g_mul {r : ℝ} (hr : 0 < r) : g r * r = 1 - 1 / (1 + r) ^ 2 := by
  rw [g]
  vector [add_pos zero_lt_one hr]

private lemma residual {r : ℝ} (hr : 0 < r) :
    a.residual .B r / beta a =
      num (frac a) r - M₃ a * r ^ 3 * (1 + g r) := by
  rw [Wedge.residual, sub_div, add_div, mul_div_right_comm, mul_div_right_comm (a.mass ..),
    mul_div_right_comm (a.mass .B), ← one_sub_frac h, num]
  change _ + frac a * _ - M₃ a * _ = _
  vector [g_mul hr]

private lemma num_ratio :
    num (frac a) (a.ratio .B) = M₃ a * a.ratio .B ^ 3 * (1 + g (a.ratio .B)) := by
  rw [← sub_eq_zero, ← residual h (h.ratio_pos _), h.ratio_eqn, zero_div]

omit h in
private lemma cutoff_sign {m : ℝ} (hm : 0 < m) (hle : m ≤ 1 / 2) :
    let r := 7 / (10 - 6 * m)
    num m r ≤ (1 - m) * r ^ 3 * (1 + g r) := by
  let t := 1 - 2 * m
  have t0 : 0 ≤ t := by unfold t; est [hle]
  have t1 : t ≤ 1 := by unfold t; est [hm]
  let D := 3 * t + 7
  have D0 : 0 < D := by unfold D; est [t0]
  rw [show 10 - 6 * m = D by unfold D t; vector]
  intro r
  let poly := 26411 - 13377 * t - 8820 * t ^ 2 - 567 * t ^ 3 + 81 * t ^ 4
  have p0 : 0 ≤ poly := by
    unfold poly
    est [t1, pow_le_one₀ t0 t1 (n := 2), pow_le_one₀ t0 t1 (n := 3), pow_nonneg t0 4]
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2 * D ^ 3 * (D + 7) ^ 2 from by positivity)
  apply le_trans (b := -(t * poly)) _ (neg_nonpos.mpr (mul_nonneg t0 p0))
  apply le_of_eq
  rw [num, g]
  -- Clear r, D factors.
  have r0 : 0 < r := div_pos (by norm_num) D0
  have dr : D * r = 7 := mul_div_cancel₀ _ D0.ne'
  unfold poly
  vector [dr, add_pos zero_lt_one r0, show t = 1 - 2 * m from rfl, show D = 3 * t + 7 from rfl]

lemma param_mem (h₁ : a 0 ≤ a 1) (h₂ : a 1 ≤ a 2) : param a ∈ Set.Ioc 0 1 := by
  have D : 0 < 10 - 6 * frac a := by est [frac_le h h₁]
  have seven : (0 : ℝ) < 7 := by norm_num
  let r := 7 / (10 - 6 * frac a)
  have r0 : 0 < r := div_pos seven D
  have rp := h.ratio_pos .B
  have le : 1 - frac a ≤ M₃ a := by
    rw [one_sub_frac h]
    exact div_le_div_of_nonneg_right h₂ (beta_pos h).le
  have sign : a.residual .B r ≤ 0 := by
    rw [← zero_mul (beta a), ← div_le_iff₀ (beta_pos h), residual h r0, sub_nonpos]
    apply (cutoff_sign (frac_pos h) (frac_le h h₁)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (pow_nonneg r0.le _))
      (add_pos zero_lt_one (g_pos r0)).le
  refine ⟨div_pos (mul_pos D rp) seven, ?_⟩
  rw [param, div_le_one seven, mul_comm, ← le_div_iff₀ D,
    ← (h.strictAntiOn_residual_div .B).le_iff_ge r0 rp, h.ratio_eqn, zero_div]
  exact div_nonpos_of_nonpos_of_nonneg sign r0.le

/-- Parameter algebra used in `model`. -/
private lemma z_eq :
    let m := frac a
    let r := a.ratio .B
    let t := ((1 + r)⁻¹) ^ 2
    (1 + m * r * (1 + 2 * r) * t - (1 - m) * r ^ 3) * (1 + (2 + r) * t)⁻¹ = M₃ a * r ^ 3 := by
  intro m r
  dsimp only
  rw [inv_pow, ← div_eq_mul_inv (2 + r), ← g, ← div_eq_mul_inv,
    div_eq_iff (add_pos zero_lt_one (g_pos (h.ratio_pos _))).ne']
  have e : num m r = _ := num_ratio h
  rw [← e, num]
  vector [show 0 < 1 + r from add_pos zero_lt_one (h.ratio_pos _)]

lemma model_fit : Fit a (model (frac a) (param a)) := by
  unfold model
  let m := frac a
  let n' := 1 - m
  let r := a.ratio .B
  have nr : (dbl (dbl (dbl (param a))) - param a) *
      Ops.inv 0 (dbl (dbl 1 + (n' + dbl n'))) = r := by
    have np := one_sub_frac h
    have dp : 0 < 10 - 6 * frac a := by est [np, div_pos (h 1) (beta_pos h)]
    simp only [Ops.inv_real, dbl, n', m, param]
    unfold r
    vector [dp]
  dsimp only
  rw [nr]
  let s := m * r
  let t := (1 + r)⁻¹ * (1 + r)⁻¹
  let r3 := r * (r * r)
  let z := (1 + s * (1 + (r + r)) * t - n' * r3) * (1 + (1 + 1 + r) * t)⁻¹
  let c := ((1 + s) * (n' + m * t)⁻¹) / 2
  let im := (z + r3)⁻¹
  have r0 : 0 < r := h.ratio_pos .B
  have re : r3 = r ^ 3 := by unfold r3; vector
  have te : t = ((1 + r)⁻¹) ^ 2 := (sq _).symm
  have ze : z = a 2 / beta a * r ^ 3 := by
    unfold z
    rw [te, re, ← two_mul, one_add_one_eq_two]
    exact z_eq h
  have ie : im = beta a / (a.total * r ^ 3) := by
    unfold im
    rw [ze, re, show a.total = beta a + a 2 from rfl]
    vector [beta_pos h]
  refine ⟨h, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · change z * im = _
    rw [ze, ie]
    vector [beta_pos h, r0]
  · exact (div_eq_mul_inv (n' * s * r) (z * im)).symm
  · change 2 * c = (1 + s) / (n' + m / (1 + r) ^ 2)
    unfold c
    rw [mul_div_cancel₀ _ two_ne_zero, te, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
  · change c * im = c * beta a / (a.total * r ^ 3)
    rw [ie, mul_div_assoc]

end

/-- Scaling factors for outer and inner gap coordinates into physical
mass-orthogonal units. The latter includes r since the inner gap is r g. -/
def ax (a : Wedge) := √(a.muOut .B)

def ay (a : Wedge) (q : Model ℝ) := q.r * √(a.mu .B)

/-- Parabolic ejection speed of gap A in Euler shape, at unit gap A. -/
def speed (a : Wedge) (q : Model ℝ) := √(a.total / q.c)

variable {a : Wedge} {q : Model ℝ}

namespace Fit
variable (h : Fit a q)
include h

lemma m_eq : q.m = a 0 / beta a := h.m
lemma n_eq : n q = a 1 / beta a := by rw [n, h.m, one_sub_frac h.pos]

lemma m_pos : 0 < q.m := h.m.symm ▸ frac_pos h.pos
lemma n_pos : 0 < n q := h.n_eq.symm ▸ div_pos (h.pos _) (beta_pos h.pos)
lemma r_pos : 0 < q.r := h.r.symm ▸ h.pos.ratio_pos _
lemma rp : 0 < 1 + q.r := add_pos zero_lt_one h.r_pos
lemma s_pos : 0 < q.s := h.s.symm ▸ mul_pos h.m_pos h.r_pos
lemma μ_pos : 0 < q.μ := h.μ.symm ▸ div_pos (h.pos _) h.pos.total_pos
lemma k_pos : 0 < q.k := h.k.symm ▸ div_pos (mul_pos (mul_pos h.n_pos h.s_pos) h.r_pos) h.μ_pos

private lemma cp : 0 < n q + q.m / (1 + q.r) ^ 2 :=
  add_pos h.n_pos (div_pos h.m_pos (pow_pos h.rp _))

lemma c_pos : 0 < q.c :=
  pos_of_mul_pos_right (h.c.symm ▸ div_pos (add_pos zero_lt_one h.s_pos) h.cp) zero_le_two

lemma ax_pos : 0 < ax a := h.pos.sqrt_muOut_pos _
lemma speed_pos : 0 < speed a q := sqrt_pos_of_pos (div_pos h.pos.total_pos h.c_pos)

lemma k_mul : q.k * q.μ = n q * q.s * q.r :=
  (eq_div_iff h.μ_pos.ne').mp h.k

lemma speed_sq : speed a q ^ 2 * q.c = a.total := by
  rw [speed, sq_sqrt (div_pos h.pos.total_pos h.c_pos).le, div_mul_cancel₀ _ h.c_pos.ne']

lemma ax_sq : ax a ^ 2 = beta a * q.μ := by
  rw [ax, sq_sqrt (h.pos.muOut_pos _).le, h.μ, Wedge.muOut]
  change a 2 * (a 1 + a 0) / _ = _
  rw [mul_comm, add_comm, mul_div_assoc]; rfl

lemma ay_sq : ay a q ^ 2 = ax a ^ 2 * q.k := by
  rw [ay, mul_pow, sq_sqrt (h.pos.mu_pos _).le, Wedge.mu, ax_sq h,
    mul_assoc, mul_comm q.μ, h.k_mul, h.s, h.m_eq, h.n_eq]
  change q.r ^ 2 * (a 1 * a 0 / (a 1 + a 0)) = _
  rw [show a 1 + a 0 = beta a from add_comm ..]
  vector [beta_pos h.pos]

/-- Euler shape in these units: direction of the gap-A-scaled
position (ax·(1+s), ay) in outer and inner Jacobi coordinates. -/
lemma euler_dir :
    ∃ w > 0, ax a * (1 + q.s) = w * cos (a.theta .B) ∧ ay a q = w * sin (a.theta .B) := by
  let δ := a.gap .A (a.theta .A)
  have hd : 0 < δ := h.pos.gap_theta_pos _
  refine ⟨δ⁻¹, inv_pos.mpr hd, ?_, ?_⟩
  · have e : (a 1 + a 0 * (1 + a.ratio .B)) / (a 1 + a 0) = 1 + q.s := by
      rw [add_comm (a 1) (a 0), ← beta, h.s, h.m_eq, h.r]
      vector [show beta a = a 0 + a 1 from rfl, beta_pos h.pos]
    rw [h.pos.cos_theta, show a.mass Wall.B.other = a 0 from rfl, e]
    change _ = δ⁻¹ * (δ * (1 + q.s) * ax a)
    vector [hd]
  · rw [ay, h.r, h.pos.sin_theta, ← h.pos.ratio_gap .B]
    change _ = δ⁻¹ * (a.ratio .B * δ * _)
    vector [hd]

end Fit
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo

open Euler
open scoped ContDiff ComplexConjugate

def proj (i j : Fin 7) : State ℝ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj j))

/-- Square root of gap ratio over r. -/
def ξ := proj 0 1

/-- Regularized inner velocity. -/
def p := proj 2 3

/-- Outer velocity. -/
def W := proj 4 5

lemma ξ_def (x) : ξ x = ⟨x 0, x 1⟩ := rfl
lemma p_def (x) : p x = ⟨x 2, x 3⟩ := rfl
lemma W_def (x) : W x = ⟨x 4, x 5⟩ := rfl

def pack (z y v : ℂ) (h : ℝ) : State ℝ :=
  ![z.re, z.im, y.re, y.im, v.re, v.im, h]

lemma pack_η (x : State ℝ) : pack (ξ x) (p x) (W x) (x 6) = x := by
  funext i; fin_cases i <;> rfl

lemma state_ext {x y : State ℝ} (a : ξ x = ξ y) (b : p x = p y)
    (c : W x = W y) (d : x 6 = y 6) : x = y :=
  calc
    _ = pack (ξ x) (p x) (W x) (x 6) := (pack_η x).symm
    _ = y := by rw [a, b, c, d, pack_η]

section
variable (q : Model ℝ) (x : State ℝ)

/- Here w is the normalized gap ratio, l the regularization factor,
U = ξp, A = lW − sU gives logarithmic rate of gap A, Z the outer
gap and C the total gap (both divided by gap A), Vin the scaled inner
velocity. T and F are accelerations (tide and outer). See
`Reconstruction` for conversion into physical units. -/
def w := ξ x ^ 2
def l := ((ξ x).re * (ξ x).re + (ξ x).im * (ξ x).im)
def U : ℂ :=
  ⟨(ξ x).re * (p x).re - (ξ x).im * (p x).im,
   (ξ x).re * (p x).im + (ξ x).im * (p x).re⟩
def A : ℂ :=
  ⟨l x * (W x).re - q.s * (U x).re, l x * (W x).im - q.s * (U x).im⟩

def Z := 1 + q.s * w x
def C := 1 + q.r * w x
def Vin := p x / conj (ξ x)

def T := (↑(q.c * q.μ / q.r) : ℂ) * (1 - C q x / ↑(‖C q x‖ ^ 3))
def F := -(q.c : ℂ) * ((n q : ℂ) + q.m * (C q x / ↑(‖C q x‖ ^ 3)))

def K := constraints q x 0
def E := constraints q x 1
def feedback := q.io * (q.k * K q x + 3 * E q x) / 4

/-- Multiplication rate from velocity scaling and frame rotation. -/
def rate := (↑(A q x).re : ℂ) / 2 - Complex.I * (A q x).im

structure Clean : Prop where
  u : 0 < x 0
  K : K q x = 0
  E : E q x = 0

lemma l_norm : l x = ‖ξ x‖ ^ 2 := Complex.normSq_eq_norm_sq _
lemma norm_w : ‖w x‖ = l x := by rw [w, norm_pow, l_norm]
lemma K_eq : K q x = ‖p x‖ ^ 2 - 2 * q.d - l x * x 6 := by
  rw [← Complex.normSq_eq_norm_sq, two_mul]; rfl

lemma U_eq : U x = ξ x * p x := by unfold U; vector

lemma A_eq : A q x = (l x : ℂ) * W x - q.s * U x := by unfold A; vector

lemma ξ_rhs : ξ (rhs q x) = (p x - A q x * ξ x) / 2 := by
  -- The two components are half real and imaginary parts respectively.
  change (⟨((p x).re - ((A q x).re * (ξ x).re - (A q x).im * (ξ x).im)) / 2,
    ((p x).im - ((A q x).re * (ξ x).im + (A q x).im * (ξ x).re)) / 2⟩ : ℂ) = _
  vector

end

variable {x : State ℝ}

lemma ξ_ne (hx : 0 < x 0) : ξ x ≠ 0 :=
  fun he => hx.ne' (show x 0 = 0 from congrArg Complex.re he)

lemma l_pos (hx : 0 < x 0) : 0 < l x :=
  l_norm x ▸ pow_pos (norm_pos_iff.mpr (ξ_ne hx)) _

lemma l_Vin (hx : 0 < x 0) : (l x : ℂ) * Vin x = U x := by
  rw [l, Vin, U_eq]; vector [ξ_ne hx]

variable {a : Wedge} {q : Model ℝ}
namespace Fit
variable (h : Fit a q)
include h

lemma C_ne (hx : 0 < x 0) : C q x ≠ 0 := by
  intro he
  unfold C w at he
  have hu : 0 < (ξ x).re := hx
  have hn : 0 < 1 + q.r * (ξ x).re ^ 2 :=
    add_pos zero_lt_one (mul_pos h.r_pos (pow_pos hu _))
  apply hn.ne'
  vector [he, hu, h.r_pos]

-- Tide reduction. Elementary divided difference matching the code.
private def D (q : Model ℝ) (x : State ℝ) :=
  (1 - C q x / ↑(‖C q x‖ ^ 3)) / (q.r : ℂ)

private lemma shape_eq (hx : 0 < x 0) :
    shapeTide q x = ![‖C q x‖⁻¹, (D q x).re, (D q x).im] := by
  unfold shapeTide tide
  extract_lets u v l f g t it j it2
  have Cuv : C q x = 1 + q.r * (⟨u, v⟩ : ℂ) := by
    unfold C w u v sqr dbl
    rw [ξ_def]
    vector
  have g2 : 1 + q.r * g = ‖C q x‖ ^ 2 := by
    rw [Cuv, ← Complex.normSq_eq_norm_sq]
    unfold g f u v l sqr dbl
    vector
  have ht : t = ‖C q x‖ := by
    unfold t
    rw [g2, Ops.sqrt_real, Real.sqrt_sq (norm_nonneg _)]
  have formula : D q x = ⟨it * (j * g + it2 * f), 0 - it2 * (it * v)⟩ := by
    have tp : 0 < t := ht.symm ▸ norm_pos_iff.mpr (h.C_ne hx)
    have gf : g = f + u := rfl
    unfold D
    rw [← ht, Cuv]
    rw [← ht] at g2
    dsimp only [it2, sqr, it, j, Ops.inv_real]
    vector [h.r_pos, g2, gf, tp, add_pos zero_lt_one tp]
  rw [← ht, formula]
  rfl

omit h in
private def Tx (q : Model ℝ) (x : State ℝ) : ℂ :=
  ⟨q.cμ * shapeTide q x 1, q.cμ * shapeTide q x 2⟩

private def Fx (q : Model ℝ) (x : State ℝ) : ℂ :=
  ⟨q.cs * shapeTide q x 1 - q.c, q.cs * shapeTide q x 2⟩

private lemma T_eq (hx : 0 < x 0) : T q x = Tx q x := by
  rw [Tx, h.shape_eq hx, h.cμ]
  change T q x = ⟨_ * (D q x).re, _ * (D q x).im⟩
  unfold T D
  vector [h.r_pos]

private lemma F_eq (hx : 0 < x 0) : F q x = Fx q x := by
  rw [Fx, h.shape_eq hx, h.cs, h.s]
  change F q x = ⟨_ * (D q x).re - _, _ * (D q x).im⟩
  unfold F n D
  vector [h.r_pos]

lemma E_eq (hx : 0 < x 0) :
    E q x = q.k * x 6 + ‖W x‖ ^ 2 - 2 * q.c * (n q + q.m / ‖C q x‖) := by
  change q.k * x 6 + (W x).re * (W x).re + (W x).im * (W x).im -
    dbl (q.c * (n q + q.m * shapeTide q x 0)) = _
  have ct : shapeTide q x 0 = ‖C q x‖⁻¹ := by rw [h.shape_eq hx]; rfl
  rw [ct, ← Complex.normSq_eq_norm_sq, dbl]
  vector

lemma p_rhs (hx : 0 < x 0) :
    p (rhs q x) = (ξ x * ↑(x 6) - Complex.I * (A q x).im * p x) / 2 +
      l x * conj (ξ x) * T q x := by
  rw [h.T_eq hx]
  change (⟨((ξ x).re * x 6 + (A q x).im * (p x).im) / 2 +
      l x * ((ξ x).re * (Tx q x).re + (ξ x).im * (Tx q x).im),
    ((ξ x).im * x 6 - (A q x).im * (p x).re) / 2 +
      l x * ((ξ x).re * (Tx q x).im - (ξ x).im * (Tx q x).re)⟩ : ℂ) = _
  vector

lemma W_rhs (hx : 0 < x 0) :
    W (rhs q x) = rate q x * W x + l x * F q x - feedback q x := by
  rw [h.F_eq hx]
  change (⟨(A q x).re * (W x).re / 2 + (A q x).im * (W x).im + l x * (Fx q x).re -
      q.io * (q.k * K q x + (E q x + E q x + E q x)) / 2 / 2,
    (A q x).re * (W x).im / 2 - (A q x).im * (W x).re + l x * (Fx q x).im⟩ : ℂ) = _
  rw [rate, feedback]
  vector

lemma h_rhs (hx : 0 < x 0) :
    rhs q x 6 = (A q x).re * x 6 + 2 * (conj (U x) * T q x).re + K q x / 2 := by
  rw [h.T_eq hx]
  change (A q x).re * x 6 + dbl ((U x).re * (Tx q x).re + (U x).im * (Tx q x).im) +
    K q x / 2 = _
  rw [dbl]
  vector

end Fit

/-! ### The Euler equilibrium -/

section
variable (q : Model ℝ)

lemma ξ_eq : ξ (equilibrium q) = 1 := rfl
lemma p_eq : p (equilibrium q) = 1 := rfl
lemma W_eq : W (equilibrium q) = ↑(1 + q.s) := rfl
lemma w_eq : w (equilibrium q) = 1 := by rw [w, ξ_eq, one_pow]
lemma Z_eq : Z q (equilibrium q) = ↑(1 + q.s) := by rw [Z, w_eq]; vector
lemma Vin_eq : Vin (equilibrium q) = 1 := by rw [Vin, ξ_eq, p_eq]; vector
lemma l_eq : l (equilibrium q) = 1 := by rw [l_norm, ξ_eq, norm_one, one_pow]
lemma U_eq_one : U (equilibrium q) = 1 := by rw [U_eq, ξ_eq, p_eq, mul_one]
lemma A_eq_one : A q (equilibrium q) = 1 := by rw [A_eq, l_eq, W_eq, U_eq_one]; vector

lemma equilibrium_pos : 0 < equilibrium q 0 := zero_lt_one
end

/-! ### Symmetry at the real section and regularity -/

section
variable (x : State ℝ)

lemma ξ_reflect : ξ (reflect x) = conj (ξ x) := by
  change (⟨(ξ x).re, 0 - (ξ x).im⟩ : ℂ) = _
  vector
lemma p_reflect : p (reflect x) = -conj (p x) := by
  change (⟨0 - (p x).re, (p x).im⟩ : ℂ) = _
  vector
lemma W_reflect : W (reflect x) = -conj (W x) := by
  change (⟨0 - (W x).re, (W x).im⟩ : ℂ) = _
  vector

lemma w_reflect : w (reflect x) = conj (w x) := by rw [w, w, ξ_reflect, map_pow]
lemma Z_reflect : Z q (reflect x) = conj (Z q x) := by rw [Z, Z, w_reflect]; vector
lemma Vin_reflect : Vin (reflect x) = -conj (Vin x) := by
  rw [Vin, Vin, p_reflect, ξ_reflect, neg_div, map_div₀]

lemma cd_l : ContDiffAt ℝ ω l x := by unfold l; cd
lemma cd_w : ContDiffAt ℝ ω w x := by unfold w; cd
lemma cd_Z : ContDiffAt ℝ ω (Z q) x := by unfold Z; cd [cd_w x]

lemma cd_U : ContDiffAt ℝ ω U x := by
  rw [funext U_eq]
  cd

lemma cd_A (q : Model ℝ) : ContDiffAt ℝ ω (A q) x := by
  rw [funext (A_eq q)]
  cd [cd_l x, cd_U x]

lemma cd_K (q : Model ℝ) : ContDiffAt ℝ ω (K q) x := by
  rw [funext (K_eq q)]
  cd [cd_l x]

lemma cd_Vin (hx : 0 < x 0) : ContDiffAt ℝ ω Vin x := by
  unfold Vin
  cd
  exact (map_ne_zero _).mpr (ξ_ne hx)

end

lemma cd_pack : ContDiff ℝ ω
    (fun z : ℂ × ℂ × ℂ × ℝ => pack z.1 z.2.1 z.2.2.1 z.2.2.2) := by unfold pack; cd

lemma eventually_pos (hx : 0 < x 0) : ∀ᶠ y in nhds x, 0 < y 0 :=
  (continuous_apply 0).continuousAt.eventually (lt_mem_nhds hx)

namespace Fit
variable (h : Fit a q)
include h

lemma reflect_clean (hx : Clean q x) : Clean q (reflect x) := by
  have hp : 0 < reflect x 0 := hx.u
  have hi : reflect x 6 = x 6 := rfl
  refine ⟨hp, ?_, ?_⟩
  · rw [← hx.K, K_eq, K_eq, p_reflect, norm_neg, RCLike.norm_conj,
      l_norm, ξ_reflect, RCLike.norm_conj, l_norm, hi]
  · have cr : C q (reflect x) = conj (C q x) := by rw [C, C, w_reflect]; vector
    rw [← hx.E, h.E_eq hp, h.E_eq hx.u, W_reflect, norm_neg, RCLike.norm_conj,
      cr, RCLike.norm_conj, hi]

omit h in
lemma cd_C : ContDiffAt ℝ ω (C q) x := by unfold C; cd [cd_w x]

lemma cd_E (hx : 0 < x 0) : ContDiffAt ℝ ω (E q) x := by
  refine ContDiffAt.congr_of_eventuallyEq (f :=
    fun x => q.k * x 6 + ‖W x‖ ^ 2 - 2 * q.c * (n q + q.m / ‖C q x‖)) ?_
    ((eventually_pos hx).mono fun y hy => h.E_eq hy)
  cd [cd_C (q := q) (x := x)]
  · exact h.C_ne hx
  · exact norm_ne_zero_iff.mpr (h.C_ne hx)

lemma cd_rhs (hx : 0 < x 0) : ContDiffAt ℝ ω (rhs q) x := by
  have c := cd_C (q := q) (x := x)
  have cn := h.C_ne hx
  have d : (↑(‖C q x‖ ^ 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr cn))
  have f : ContDiffAt ℝ ω (F q) x := by unfold F; cd [c] <;> assumption
  have t : ContDiffAt ℝ ω (T q) x := by unfold T; cd [c] <;> assumption
  have back : ContDiffAt ℝ ω (feedback q) x := by
    unfold feedback; cd [cd_K x q, h.cd_E hx]
  refine ContDiffAt.congr_of_eventuallyEq (f := fun y =>
    pack ((p y - A q y * ξ y) / 2)
      ((ξ y * ↑(y 6) - Complex.I * (A q y).im * p y) / 2 +
        l y * conj (ξ y) * T q y)
      (rate q y * W y + l y * F q y - feedback q y)
      ((A q y).re * y 6 + 2 * (conj (U y) * T q y).re + K q y / 2)) ?_ ?_
  · unfold rate
    cd [cd_pack, cd_l x, cd_A x q, cd_U x, f, t, back, cd_K x q]
  · exact (eventually_pos hx).mono fun y hy =>
      state_ext (ξ_rhs q y) (h.p_rhs hy) (h.W_rhs hy) (h.h_rhs hy)

end Fit
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.Geo
