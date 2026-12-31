module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Quartic ansatz for pure tilt

Rotate back by angle `s`. Then the natural inputs are
`x = T cos s`, `y = T sin s`, with tilt `T`. Differentiation in `s`
preserves degree in these variables! Here we describe the quartic jets
and verify the equations, and record semantics via ultrapower error bounds.
Application to the pitch-area rank test comes later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ADS.Ext.T.Newton
open scoped RealArith

open Filter Topology Ultra

namespace Quartic

/-! ## Lazy rational coefficients

Cf. the rational certificate format in RealArith; here we want to
compose large expressions, so the coefficient arithmetic is explicit. -/

set_option genSizeOf false in
structure Q where
  p : ℕ
  n : ℕ
  d : ℕ

namespace Q

def den (a : Q) := a.d + 1

def val (a : Q) : ℝ := ((a.p : ℝ) - a.n) / a.den

def frac (p d : ℕ) : Q := ⟨p, 0, d - 1⟩

instance (n : ℕ) : OfNat Q n := ⟨⟨n, 0, 0⟩⟩

instance : Neg Q := ⟨fun a => ⟨a.n, a.p, a.d⟩⟩

instance : Add Q := ⟨fun a b =>
  ⟨a.p * b.den + b.p * a.den, a.n * b.den + b.n * a.den, a.den * b.den - 1⟩⟩

instance : Mul Q := ⟨fun a b =>
  ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p, a.den * b.den - 1⟩⟩

/-- Cross product test. -/
def check (a b : Q) : Bool :=
  Nat.beq (a.p * b.den + b.n * a.den) (a.n * b.den + b.p * a.den)

end Q

local infix:70 " //ₛ " => Q.frac

/-! ## Quartic jets

Unrolled arithmetic for the 15 coefficients (field `aij` is the
coefficient of `x^i y^j`). No canonicalization needed. -/

set_option genSizeOf false in
structure Jet where
  a00 : Q := 0
  a10 : Q := 0
  a01 : Q := 0
  a20 : Q := 0
  a11 : Q := 0
  a02 : Q := 0
  a30 : Q := 0
  a21 : Q := 0
  a12 : Q := 0
  a03 : Q := 0
  a40 : Q := 0
  a31 : Q := 0
  a22 : Q := 0
  a13 : Q := 0
  a04 : Q := 0

namespace Jet

def C (q : Q) : Jet := { a00 := q }

def X : Jet := { a10 := 1 }

def Y : Jet := { a01 := 1 }

instance (n : ℕ) : OfNat Jet n := ⟨C (OfNat.ofNat n)⟩

def zip (f : Q → Q → Q) (a b : Jet) : Jet :=
  ⟨f a.a00 b.a00,
    f a.a10 b.a10,
    f a.a01 b.a01,
    f a.a20 b.a20,
    f a.a11 b.a11,
    f a.a02 b.a02,
    f a.a30 b.a30,
    f a.a21 b.a21,
    f a.a12 b.a12,
    f a.a03 b.a03,
    f a.a40 b.a40,
    f a.a31 b.a31,
    f a.a22 b.a22,
    f a.a13 b.a13,
    f a.a04 b.a04⟩

instance : Neg Jet := ⟨fun a => zip (fun t _ => -t) a 0⟩
instance : Add Jet := ⟨zip (· + ·)⟩
instance : Sub Jet := ⟨fun a b => a + -b⟩

def mul (a b : Jet) : Jet :=
  ⟨a.a00 * b.a00,
    a.a00 * b.a10 + a.a10 * b.a00,
    a.a00 * b.a01 + a.a01 * b.a00,
    a.a00 * b.a20 + a.a10 * b.a10 + a.a20 * b.a00,
    a.a00 * b.a11 + a.a10 * b.a01 + a.a01 * b.a10 + a.a11 * b.a00,
    a.a00 * b.a02 + a.a01 * b.a01 + a.a02 * b.a00,
    a.a00 * b.a30 + a.a10 * b.a20 + a.a20 * b.a10 + a.a30 * b.a00,
    a.a00 * b.a21 + a.a10 * b.a11 + a.a01 * b.a20 + a.a20 * b.a01 +
      a.a11 * b.a10 + a.a21 * b.a00,
    a.a00 * b.a12 + a.a10 * b.a02 + a.a01 * b.a11 + a.a11 * b.a01 +
      a.a02 * b.a10 + a.a12 * b.a00,
    a.a00 * b.a03 + a.a01 * b.a02 + a.a02 * b.a01 + a.a03 * b.a00,
    a.a00 * b.a40 + a.a10 * b.a30 + a.a20 * b.a20 + a.a30 * b.a10 +
      a.a40 * b.a00,
    a.a00 * b.a31 + a.a10 * b.a21 + a.a01 * b.a30 + a.a20 * b.a11 +
      a.a11 * b.a20 + a.a30 * b.a01 + a.a21 * b.a10 + a.a31 * b.a00,
    a.a00 * b.a22 + a.a10 * b.a12 + a.a01 * b.a21 + a.a20 * b.a02 +
      a.a11 * b.a11 + a.a02 * b.a20 + a.a21 * b.a01 + a.a12 * b.a10 +
      a.a22 * b.a00,
    a.a00 * b.a13 + a.a10 * b.a03 + a.a01 * b.a12 + a.a11 * b.a02 +
      a.a02 * b.a11 + a.a12 * b.a01 + a.a03 * b.a10 + a.a13 * b.a00,
    a.a00 * b.a04 + a.a01 * b.a03 + a.a02 * b.a02 + a.a03 * b.a01 +
      a.a04 * b.a00⟩

instance : Mul Jet := ⟨mul⟩

/-- Rotation derivative. -/
def d (a : Jet) : Jet :=
  ⟨0,
    a.a01,
    -(a.a10),
    a.a11,
    -(2 * a.a20) + 2 * a.a02,
    -(a.a11),
    a.a21,
    -(3 * a.a30) + 2 * a.a12,
    -(2 * a.a21) + 3 * a.a03,
    -(a.a12),
    a.a31,
    -(4 * a.a40) + 2 * a.a22,
    -(3 * a.a31) + 3 * a.a13,
    -(2 * a.a22) + 4 * a.a04,
    -(a.a13)⟩

def check (a b : Jet) : Bool :=
  Q.check a.a00 b.a00 &&
  Q.check a.a10 b.a10 &&
  Q.check a.a01 b.a01 &&
  Q.check a.a20 b.a20 &&
  Q.check a.a11 b.a11 &&
  Q.check a.a02 b.a02 &&
  Q.check a.a30 b.a30 &&
  Q.check a.a21 b.a21 &&
  Q.check a.a12 b.a12 &&
  Q.check a.a03 b.a03 &&
  Q.check a.a40 b.a40 &&
  Q.check a.a31 b.a31 &&
  Q.check a.a22 b.a22 &&
  Q.check a.a13 b.a13 &&
  Q.check a.a04 b.a04

end Jet

/-- Radial quartic with constant term 1. -/
def radial (a b : Q) : Jet :=
  { a00 := 1, a20 := a, a02 := a, a40 := b, a22 := 2 * b, a04 := b }

/-! ## The ansatz

At unit angular period parameter. First the orbit and the widths. To generate such
coefficients, substitute into the equations, imposing reversal (e.g. `zy` odd
in `y`). With the circle data at zero tilt this is a linear system at each
positive degree in turn.
-/

def zx : Jet :=
  ⟨1, 3, 0,
    -3, 0, -5,
    -(135 //ₛ 7), 0, -(22 //ₛ 7), 0,
    10065 //ₛ 784, 0, -(193 //ₛ 49), 0, 59793 //ₛ 784⟩

def zy : Jet :=
  ⟨0, 0, -5,
    0, 11 //ₛ 2, 0,
    0, 158 //ₛ 7, 0, 295 //ₛ 7,
    0, -(11611 //ₛ 784), 0, -(90533 //ₛ 784), 0⟩

def u : Jet :=
  ⟨1, -(8 //ₛ 7), 0,
    113 //ₛ 98, 0, -(845 //ₛ 98),
    -(2476 //ₛ 343), 0, 30736 //ₛ 343, 0,
    1553029 //ₛ 76832, 0, -(13819587 //ₛ 38416), 0, 13523877 //ₛ 76832⟩

def v : Jet :=
  ⟨1, 4, 0,
    -(13 //ₛ 2), 0, 13 //ₛ 2,
    50 //ₛ 7, 0, -(332 //ₛ 7), 0,
    3503 //ₛ 784, 0, 89787 //ₛ 392, 0, -(39057 //ₛ 784)⟩

def wx : Jet := zx.d - zy
def wy : Jet := zy.d + zx

def m : Jet := wx*wx + wy*wy

-- Witnesses for reciprocals of position squared, speed squared, and width U.

def zi : Jet :=
  ⟨1, -6, 0,
    33, 0, -15,
    -(864 //ₛ 7), 0, 1899 //ₛ 7, 0,
    150207 //ₛ 392, 0, -(476913 //ₛ 196), 0, 183807 //ₛ 392⟩

def mi : Jet :=
  ⟨1, 4, 0,
    7, 0, 17,
    -(32 //ₛ 7), 0, -(170 //ₛ 7), 0,
    -(2780 //ₛ 49), 0, -(78 //ₛ 49), 0, -(2388 //ₛ 49)⟩

def ui : Jet :=
  ⟨1, 8 //ₛ 7, 0,
    15 //ₛ 98, 0, 845 //ₛ 98,
    2084 //ₛ 343, 0, -(23976 //ₛ 343), 0,
    -(399229 //ₛ 76832), 0, 6485211 //ₛ 38416, 0, -(7811677 //ₛ 76832)⟩

def gx : Jet := zx*zi - Jet.X
def gy : Jet := zy*zi + Jet.Y

def r : Jet := -(wx*gx + wy*gy)*mi
def b : Jet := 2*(wy*gx - wx*gy)*mi
def q : Jet := 2*(gx*gx + gy*gy)*mi

/-! Primitive jets and desired means (pitch, area variation, period variation). -/

def pf : Jet :=
  ⟨0, 0, -(12 //ₛ 7),
    0, 30 //ₛ 49, 0,
    0, 7956 //ₛ 343, 0, -(2430 //ₛ 343),
    0, -(461367 //ₛ 9604), 0, 785751 //ₛ 9604, 0⟩

def pe : Jet :=
  ⟨0, 0, 4,
    0, -(13 //ₛ 2), 0,
    0, 50 //ₛ 7, 0, -(232 //ₛ 21),
    0, -(5611 //ₛ 784), 0, 48171 //ₛ 784, 0⟩

def pl : Jet :=
  ⟨0, 0, 8,
    0, -7, 0,
    0, 68 //ₛ 7, 0, 192 //ₛ 7,
    0, -(30043 //ₛ 196), 0, -(39621 //ₛ 196), 0⟩

def mf : Jet := radial (6 //ₛ 7) (-(14331 //ₛ 5488))
def me : Jet := radial 0 (93 //ₛ 8)
def ml : Jet := radial 12 (51 //ₛ 4)

/-! The equations, checked on all coefficients (`check` means equality over ℚ). -/

set_option genSizeOf false in
structure Certificate : Prop where
  pos_inv : Jet.check ((zx*zx + zy*zy)*zi) 1
  speed_inv : Jet.check (m*mi) 1
  width_inv : Jet.check (u*ui) 1
  orbit_x : Jet.check (wx.d - wy) (-gx)
  orbit_y : Jet.check (wy.d + wx) (-gy)
  width_u : Jet.check u.d.d (2*r*u.d - q*u + 2*(m*m)*(ui*ui*ui))
  width_v : Jet.check v.d.d (2*r*v.d - q*v + b)
  pitch : Jet.check (pf.d + mf) (m*(ui*ui))
  area : Jet.check (pe.d + me) v
  period : Jet.check (pl.d + ml) ((b*v-1)*mi)

theorem cert : Certificate :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Real semantics -/

namespace Q

variable (a b : Q)

lemma den_ne : (a.den : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr (Nat.succ_pos _)).ne'

lemma sound {a b : Q} : check a b ↔ a.val = b.val := by
  rw [val, val, div_eq_div_iff a.den_ne b.den_ne]
  rw [check, Nat.beq_eq, ← Nat.cast_inj (R := ℝ)]
  push_cast
  constructor <;> intro h <;> rarith [h]

lemma val_num (n : ℕ) : val (OfNat.ofNat n) = n := by
  change val ⟨n, 0, 0⟩ = _
  simp [val, den]

lemma val_zero : val 0 = 0 := (val_num 0).trans Nat.cast_zero
lemma val_one : val 1 = 1 := (val_num 1).trans Nat.cast_one

lemma val_frac (n d : ℕ) (hd : 0 < d) :
    (frac n d).val = (n : ℝ)/d := by
  simp [frac, val, den, Nat.sub_add_cancel hd]

lemma val_neg : (-a).val = -a.val := by
  change ((a.n : ℝ)-a.p) / a.den = -_
  unfold val
  rarith

private lemma den_mul : a.den*b.den-1+1 = a.den*b.den :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

lemma val_add : (a+b).val = a.val + b.val := by
  rw [val, val, val, div_add_div _ _ a.den_ne b.den_ne]
  change (((a.p*b.den+b.p*a.den : ℕ) : ℝ) - ((a.n*b.den+b.n*a.den : ℕ) : ℝ)) /
    ((a.den*b.den-1+1 : ℕ) : ℝ) = _
  rw [den_mul]
  push_cast
  rarith

lemma val_mul : (a*b).val = a.val * b.val := by
  rw [val, val, val, div_mul_div_comm]
  change (((a.p*b.p+a.n*b.n : ℕ) : ℝ) - ((a.p*b.n+a.n*b.p : ℕ) : ℝ)) /
    ((a.den*b.den-1+1 : ℕ) : ℝ) = _
  rw [den_mul]
  push_cast
  rarith

end Q

namespace Jet

def init (a : Jet) : ℝ := a.a00.val

def lin (a : Jet) (c s : ℝ) : ℝ := c*a.a10.val + s*a.a01.val

def two (a : Jet) (c s : ℝ) : ℝ :=
  c^2*a.a20.val + c*s*a.a11.val + s^2*a.a02.val

def three (a : Jet) (c s : ℝ) : ℝ :=
  c^3*a.a30.val + c^2*s*a.a21.val + c*s^2*a.a12.val + s^3*a.a03.val

def four (a : Jet) (c s : ℝ) : ℝ :=
  c^4*a.a40.val + c^3*s*a.a31.val + c^2*s^2*a.a22.val + c*s^3*a.a13.val + s^4*a.a04.val

/-- Evaluate at `(x, y) = (T c, T s)`. -/
def eval (a : Jet) (T c s : ℝ) : ℝ :=
  a.init + T*(a.lin c s + T*(a.two c s + T*(a.three c s + T*a.four c s)))

def run (a : Jet) (T θ : ℝ) : ℝ :=
  a.eval T (Real.cos θ) (Real.sin θ)

variable (a b : Jet) (T c s θ : ℝ)

lemma sound {a b : Jet} (h : a.check b) :
    a.eval T c s = b.eval T c s := by
  simp only [check, Bool.and_eq_true, Q.sound] at h
  simp only [eval, init, lin, two, three, four, h]

lemma eval_neg : (-a).eval T c s = -a.eval T c s := by
  change eval (zip _ a _) .. = _
  simp only [eval, init, lin, two, three, four, zip, Q.val_neg]
  rarith

lemma eval_add : (a+b).eval T c s = a.eval T c s + b.eval T c s := by
  change eval (zip _ a b) .. = _
  simp only [eval, init, lin, two, three, four, zip, Q.val_add]
  rarith

lemma eval_sub : (a-b).eval T c s = a.eval T c s - b.eval T c s :=
  (eval_add ..).trans (by rw [eval_neg, sub_eq_add_neg])

/-- Multiplication tail, starting at degree five. -/
private def tail : ℝ :=
  a.lin c s * b.four c s +
  a.two c s * (b.three c s + T*b.four c s) +
  a.three c s * (b.two c s + T*(b.three c s + T*b.four c s)) +
  a.four c s * (b.lin c s + T*(b.two c s + T*(b.three c s + T*b.four c s)))

private lemma eval_mul :
    (a*b).eval T c s = a.eval T c s * b.eval T c s - T^5 * tail a b T c s := by
  trans a.init * b.eval T c s +
    T * (a.lin c s * (b.init + T*(b.lin c s + T*(b.two c s + T*b.three c s))) +
    T * (a.two c s * (b.init + T*(b.lin c s + T*b.two c s)) +
    T * (a.three c s * (b.init + T*b.lin c s) +
    T * (a.four c s * b.init))))
  · change eval (mul a b) .. = _
    simp only [eval, init, lin, two, three, four, mul, Q.val_add, Q.val_mul]
    rarith
  · unfold eval tail
    rarith

lemma eval_num (n : ℕ) : eval (OfNat.ofNat n) T c s = n := by
  change eval (C _) .. = _
  simp [C, eval, init, lin, two, three, four, Q.val_num, Q.val_zero]

lemma eval_X : X.eval T c s = T*c := by
  simp [X, eval, init, lin, two, three, four, Q.val_zero, Q.val_one]

lemma eval_Y : Y.eval T c s = T*s := by
  simp [Y, eval, init, lin, two, three, four, Q.val_zero, Q.val_one]

lemma deriv : HasDerivAt (a.run T) (a.d.run T θ) θ := by
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  unfold run eval lin two three four
  apply HasDerivAt.congr_deriv
  · apply HasDerivAt.const_add
    exact .const_mul T (.fun_add
      (.fun_add (hc.mul_const _) (hs.mul_const _)) (.const_mul T (.fun_add
      (.fun_add (.fun_add ((hc.fun_pow 2).mul_const _) ((hc.fun_mul hs).mul_const _))
        ((hs.fun_pow 2).mul_const _)) (.const_mul T (.fun_add
      (.fun_add (.fun_add (.fun_add ((hc.fun_pow 3).mul_const _)
        (((hc.fun_pow 2).fun_mul hs).mul_const _))
        ((hc.fun_mul (hs.fun_pow 2)).mul_const _))
        ((hs.fun_pow 3).mul_const _)) (.const_mul T
      (.fun_add (.fun_add (.fun_add (.fun_add ((hc.fun_pow 4).mul_const _)
        (((hc.fun_pow 3).fun_mul hs).mul_const _))
        (((hc.fun_pow 2).fun_mul (hs.fun_pow 2)).mul_const _))
        ((hc.fun_mul (hs.fun_pow 3)).mul_const _))
        ((hs.fun_pow 4).mul_const _))))))))
  · simp only [init, d, Q.val_zero, Q.val_num 2, Q.val_num 3, Q.val_num 4,
      Q.val_neg, Q.val_add, Q.val_mul,
      Nat.cast_ofNat, Nat.reduceSub]
    rarith

lemma run_cont : Continuous (a.run T) :=
  continuous_iff_continuousAt.mpr fun θ => (a.deriv T θ).continuousAt

lemma run_add : (a+b).run T θ = a.run T θ + b.run T θ := eval_add ..

lemma run_sub : (a-b).run T θ = a.run T θ - b.run T θ := eval_sub ..

lemma run_radial (a b : Q) :
    (radial a b).run T θ = 1 + a.val*T^2 + b.val*T^4 := by
  simp only [run, eval, init, lin, two, three, four, radial, Q.val_zero, Q.val_one,
    Q.val_mul, Q.val_num 2, Nat.cast_ofNat]
  trans 1 + a.val*T^2*(Real.sin θ^2 + Real.cos θ^2) +
    b.val*T^4*(Real.sin θ^2 + Real.cos θ^2)^2
  · rarith
  · rw [Real.sin_sq_add_cos_sq, one_pow, mul_one, mul_one]

def zeroEnds (a : Jet) : Bool :=
  a.a00.check 0 && a.a10.check 0 && a.a20.check 0 && a.a30.check 0 && a.a40.check 0

lemma ends (h : a.zeroEnds) (hθ : Real.sin θ = 0) : a.run T θ = 0 := by
  simp only [zeroEnds, Bool.and_eq_true, Q.sound, Q.val_zero] at h
  simp [run, eval, init, lin, two, three, four, h, hθ]

end Jet

lemma mf_run (T θ : ℝ) : mf.run T θ = 1 + 6/7*T^2 - 14331/5488*T^4 := by
  rw [mf, Jet.run_radial, Q.val_neg, Q.val_frac _ _ (by decide), Q.val_frac _ _ (by decide)]
  push_cast
  rarith

lemma me_run (T θ : ℝ) : me.run T θ = 1 + 93/8*T^4 := by
  rw [me, Jet.run_radial, Q.val_zero, Q.val_frac _ _ (by decide)]
  push_cast
  rarith

lemma ml_run (T θ : ℝ) : ml.run T θ = 1 + 12*T^2 + 51/4*T^4 := by
  rw [ml, Jet.run_radial, Q.val_num 12, Q.val_frac _ _ (by decide)]
  push_cast
  rfl

end Quartic

/-! ## Asymptotic semantics

Some scalar conveniences first (prefix `q` for this family of helpers). -/

section
variable {x y z : Hy ℝ} {a b : ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.qfin (h : Near (𝓝 a) x) : x ≲ 1 := by
  obtain ⟨C, _, hx⟩ := h.bounded
  exact bound_one_iff.mpr ⟨C, hx.mono fun h' => (Real.norm_eq_abs _ ▸ h'.le)⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.qsmall (h : Near (𝓝 0) x) : x ≺ 1 :=
  near_zero_iff.mp h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StrictBound.qzero (h : x ≺ 1) : Near (𝓝 0) x :=
  near_zero_iff.mpr h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.qto {α : Type*} [TopologicalSpace α]
    {x : Hy α} {a b : α} (h : Near (𝓝 a) x) (e : a = b) : Near (𝓝 b) x :=
  e ▸ h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.qto (h : x ≲ z) (he : Ev (x = y)) : y ≲ z :=
  h.congr he (.of_forall rfl)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.qml (hx : x ≲ 1) (hy : y ≲ z) : x*y ≲ z :=
  (hx.mul hy).congr (.of_forall rfl) (.of_forall (one_mul _))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.qmr (hx : x ≲ z) (hy : y ≲ 1) : x*y ≲ z :=
  (hx.mul hy).congr (.of_forall rfl) (.of_forall (mul_one _))

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.qshift (hx : Near (𝓝 a) x) (hy : y-x ≺ 1) : Near (𝓝 a) y :=
  ((hy.qzero.add hx).qto (zero_add _)).congr (.of_forall (sub_add_cancel ..))

end

namespace Quartic

/-- An infinitesimal tilt and a bounded angle. -/
structure Frame where
  t : Hy ℝ
  θ : Hy ℝ
  angle : ℝ
  tiny : Near (𝓝 0) t
  shadow : Near (𝓝 angle) θ

/-- Agreement modulo terms bounded by the fifth power. -/
def Read (F : Frame) (a : Jet) (x : Hy ℝ) : Prop :=
  x - a.run F.t F.θ ≲ F.t^5

namespace Frame

open Real (cos sin)
variable (F : Frame) (a b : Jet)

lemma err : F.t^5 ≺ 1 :=
  ((F.tiny.pow 5).qto (zero_pow (by decide : 5 ≠ 0))).qsmall

lemma read : Read F a (a.run F.t F.θ) :=
  Bound.zero.qto (.of_forall (sub_self _).symm)

lemma c : Near (𝓝 (cos F.angle)) (cos F.θ) :=
  F.shadow.map_nhds (Real.hasDerivAt_cos _).continuousAt

lemma s : Near (𝓝 (sin F.angle)) (sin F.θ) :=
  F.shadow.map_nhds (Real.hasDerivAt_sin _).continuousAt

lemma lin : Near (𝓝 (a.lin (cos F.angle) (sin F.angle)))
    (a.lin (cos F.θ) (sin F.θ)) :=
  (F.c.mul (.const _)).add (F.s.mul (.const _))

private lemma two : Near (𝓝 (a.two (cos F.angle) (sin F.angle)))
    (a.two (cos F.θ) (sin F.θ)) :=
  .add (.add ((F.c.pow 2).mul (.const _)) ((F.c.mul F.s).mul (.const _)))
    ((F.s.pow 2).mul (.const _))

private lemma three : Near (𝓝 (a.three (cos F.angle) (sin F.angle)))
    (a.three (cos F.θ) (sin F.θ)) :=
  .add (.add (.add ((F.c.pow 3).mul (.const _))
    (((F.c.pow 2).mul F.s).mul (.const _)))
    ((F.c.mul (F.s.pow 2)).mul (.const _)))
    ((F.s.pow 3).mul (.const _))

private lemma four : Near (𝓝 (a.four (cos F.angle) (sin F.angle)))
    (a.four (cos F.θ) (sin F.θ)) :=
  .add (.add (.add (.add ((F.c.pow 4).mul (.const _))
    (((F.c.pow 3).mul F.s).mul (.const _)))
    (((F.c.pow 2).mul (F.s.pow 2)).mul (.const _)))
    ((F.c.mul (F.s.pow 3)).mul (.const _)))
    ((F.s.pow 4).mul (.const _))

private def slope (F : Frame) (a : Jet) : Hy ℝ :=
  a.lin (cos F.θ) (sin F.θ) +
    F.t*(a.two (cos F.θ) (sin F.θ) +
      F.t*(a.three (cos F.θ) (sin F.θ) + F.t*a.four (cos F.θ) (sin F.θ)))

private lemma near_slope : Near (𝓝 (a.lin (cos F.angle) (sin F.angle))) (F.slope a) :=
  ((F.lin a).add (F.tiny.mul
    ((F.two a).add (F.tiny.mul ((F.three a).add (F.tiny.mul (F.four a))))))).qto
    (by rw [zero_mul, add_zero])

lemma near : Near (𝓝 a.init) (a.run F.t F.θ) :=
  ((Near.const a.init).add (F.tiny.mul (F.near_slope a))).qto (by rw [zero_mul, add_zero])

private lemma tail : Jet.tail a b F.t (cos F.θ) (sin F.θ) ≲ 1 := by
  have h₁ := (F.three b).add (F.tiny.mul (F.four b))
  have h₂ := (F.two b).add (F.tiny.mul h₁)
  exact ((((F.lin a).mul (F.four b)).add ((F.two a).mul h₁) |>.add
    ((F.three a).mul h₂)).add ((F.four a).mul (F.near_slope b))).qfin

end Frame

namespace Read

variable {F : Frame} {a b : Jet} {x y : Hy ℝ}

lemma error (h : Read F a x) : x - a.run F.t F.θ ≲ F.t^5 := h

lemma near (h : Read F a x) : Near (𝓝 a.init) x :=
  (F.near a).qshift (h.error.trans_strict F.err)

lemma slope (h : Read F a x) (ht : Ev (F.t ≠ 0)) :
    Near (𝓝 (a.lin (Real.cos F.angle) (Real.sin F.angle))) ((x - a.init) / F.t) := by
  apply (F.near_slope a).qshift
  apply Bound.trans_strict _ (((F.tiny.pow 4).qto (zero_pow (by decide : 4 ≠ 0))).qsmall)
  refine (h.error.mul (.refl F.t⁻¹)).congr (ht.mono ?_) (ht.mono ?_)
  · intro i hi
    change (x - (a.init + F.t * F.slope a)) * _ = _
    rarith [(mul_inv_cancel₀ hi) * F.slope a]
  · intro i hi
    rarith [(mul_inv_cancel₀ hi) * (F.t ^ 4)]

lemma congr (h : Read F a x) (he : Ev (x = y)) : Read F a y :=
  h.error.qto (he.mono fun e => by rw [e])

lemma shift (h : Read F a x) (he : y-x ≲ F.t^5) : Read F a y :=
  (he.add h.error).qto (.of_forall (sub_add_sub_cancel ..))

lemma change (h : Read F a x) (he : a.check b) : Read F b x :=
  h.error.qto (.of_forall (congrArg (x - ·) (Jet.sound _ _ _ he)))

lemma back (h : Read F a x) (he : b.check a) : Read F b x :=
  h.error.qto (.of_forall (congrArg (x - ·) (Jet.sound _ _ _ he).symm))

lemma diff (hx : Read F a x) (hy : Read F a y) : x-y ≲ F.t^5 :=
  (hx.error.sub hy.error).qto (.of_forall (sub_sub_sub_cancel_right ..))

lemma X : Read F Jet.X (F.t * Real.cos F.θ) :=
  (F.read _).congr (.of_forall (Jet.eval_X ..))

lemma Y : Read F Jet.Y (F.t * Real.sin F.θ) :=
  (F.read _).congr (.of_forall (Jet.eval_Y ..))

lemma zero : Read F 0 0 :=
  (F.read _).congr (.of_forall ((Jet.eval_num _ _ _ 0).trans Nat.cast_zero))

lemma one : Read F 1 1 :=
  (F.read _).congr (.of_forall ((Jet.eval_num _ _ _ 1).trans Nat.cast_one))

lemma two : Read F 2 2 :=
  (F.read _).congr (.of_forall ((Jet.eval_num _ _ _ 2).trans (Nat.cast_ofNat ..)))

lemma add (hx : Read F a x) (hy : Read F b y) : Read F (a+b) (x+y) := by
  refine (hx.error.add hy.error).qto (.of_forall ?_)
  intro i
  rw [Jet.run_add]
  rarith

lemma sub (hx : Read F a x) (hy : Read F b y) : Read F (a-b) (x-y) := by
  refine (hx.error.sub hy.error).qto (.of_forall ?_)
  intro i
  rw [Jet.run_sub]
  rarith

lemma neg (hx : Read F a x) : Read F (-a) (-x) := by
  refine hx.error.neg.qto (.of_forall ?_)
  intro i
  unfold Jet.run
  rw [Jet.eval_neg]
  rarith

lemma mul (hx : Read F a x) (hy : Read F b y) : Read F (a*b) (x*y) := by
  have h := (hx.error.qmr hy.near.qfin).add ((F.near a).qfin.qml hy.error)
  refine (h.add (Bound.rfl.qmr (F.tail a b))).qto (.of_forall ?_)
  intro i
  unfold Jet.run
  rw [Jet.eval_mul]
  rarith

lemma inv (hx : Read F a x) (hc : Jet.check (a*b) 1) : Read F b x⁻¹ := by
  have hp := (hx.mul (F.read b)).change hc
  have hn : Near (𝓝 1) (x * b.run F.t F.θ) := hp.near.qto Q.val_one
  have he := (hx.near.mul (F.near b)).unique hn
  have ha : a.init ≠ 0 := left_ne_zero_of_mul (he.symm ▸ one_ne_zero)
  refine (((hx.near.inv ha).qfin).qml (one.diff hp)).qto ?_
  exact (hx.near.ev_ne (.const 0) ha).mono fun e => by
    rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ e, one_mul]

end Read

end Quartic
end ADS.Ext.T.Newton

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
