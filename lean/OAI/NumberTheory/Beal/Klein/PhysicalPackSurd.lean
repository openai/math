module

public import OAI.NumberTheory.Beal.Klein.PhysicalPackPositive
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Coefficients involving √108

To apply the unsigned packing test, normalize expressions over our quadratic
field to two differences of unsigned polynomials, divided by one common
denominator. Use direct recursors for kernel reduction.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Pack

@[expose] public section

/-- A difference of unsigned polynomials (optimizing out known zeros). -/
inductive Signed
| z
| pos (p : P)
| neg (p : P)
| diff (p q : P)

namespace Signed

def left : Signed → P := Signed.rec .zero id (fun _ => .zero) (fun a _ => a)

def right : Signed → P := Signed.rec .zero (fun _ => .zero) id (fun _ a => a)

def eval (x : ℕ → ℝ) (a : Signed) := a.left.eval x - a.right.eval x

def opposite : Signed → Signed := Signed.rec z neg pos (fun a b => diff b a)

def add : Signed → Signed → Signed :=
  Signed.rec id
    (fun a => Signed.rec
      (pos a)
      (fun c => pos (a.add c))
      (fun d => diff a d)
      (fun c d => diff (a.add c) d))
    (fun b => Signed.rec
      (neg b)
      (fun c => diff c b)
      (fun d => neg (b.add d))
      (fun c d => diff c (b.add d)))
    (fun a b => Signed.rec
      (diff a b)
      (fun c => diff (a.add c) b)
      (fun d => diff a (b.add d))
      (fun c d => diff (a.add c) (b.add d)))

def mul : Signed → Signed → Signed :=
  Signed.rec (fun _ => z)
    (fun a => Signed.rec z
      (fun c => pos (a.mul c))
      (fun d => neg (a.mul d))
      (fun c d => diff (a.mul c) (a.mul d)))
    (fun b => Signed.rec z
      (fun c => neg (b.mul c))
      (fun d => pos (b.mul d))
      (fun c d => diff (b.mul d) (b.mul c)))
    (fun a b => Signed.rec z
      (fun c => diff (a.mul c) (b.mul c))
      (fun d => diff (b.mul d) (a.mul d))
      (fun c d => diff ((a.mul c).add (b.mul d)) ((a.mul d).add (b.mul c))))

def num (n : ℕ) : Signed := if n = 0 then .z else .pos (.num n)

end Signed
end

namespace Signed
variable (x : ℕ → ℝ)

private theorem eval_z : z.eval x = 0 := by
  simp [eval, left, right]

private theorem eval_num (n : ℕ) : (num n).eval x = n := by
  by_cases h : n = 0
  · simp [num, h, eval_z]
  · simp [num, h, eval, left, right, P.eval]

private theorem eval_opposite (a : Signed) :
    a.opposite.eval x = - a.eval x := by
  cases a <;> simp [eval, left, right, opposite]

private theorem eval_add (a b : Signed) :
    (a.add b).eval x = a.eval x + b.eval x := by
  cases a <;> cases b <;> simp [eval, left, right, add, P.eval] <;> ring

private theorem eval_mul (a b : Signed) :
    (a.mul b).eval x = a.eval x * b.eval x := by
  cases a <;> cases b <;> simp [eval, left, right, mul, P.eval] <;> ring
end Signed

@[expose] public section

def root : ℝ := Real.sqrt 108

/-- Normalized expression `(a + b * √108)/(d+1)`. -/
structure Frac where
  d : ℕ
  a : Signed
  b : Signed

namespace Frac

def eval (x : ℕ → ℝ) (u : Frac) :=
  (u.a.eval x + u.b.eval x * root) / ((u.d+1 : ℕ) : ℝ)

def num (n : ℕ) : Frac := ⟨0, .num n, .z⟩

def neg (u : Frac) : Frac := ⟨u.d, u.a.opposite, u.b.opposite⟩

def add (u v : Frac) : Frac :=
  bif u.d == v.d then ⟨u.d, u.a.add v.a, u.b.add v.b⟩
  else
    let d := Nat.lcm (u.d+1) (v.d+1)
    let m := Signed.num (d/(u.d+1))
    let n := Signed.num (d/(v.d+1))
    ⟨d-1, (m.mul u.a).add (n.mul v.a), (m.mul u.b).add (n.mul v.b)⟩

def mul (u v : Frac) : Frac :=
  ⟨(u.d+1)*(v.d+1)-1, (u.a.mul v.a).add ((u.b.mul v.b).mul (.num 108)),
    (u.b.mul v.a).add (u.a.mul v.b)⟩

def pow (u : Frac) : ℕ → Frac :=
  Nat.rec (.num 1) (fun _ v => v.mul u)

end Frac
end

private theorem root_sq : root ^ 2 = 108 := Real.sq_sqrt (by norm_num)

attribute [local simp] Signed.eval_z Signed.eval_num Signed.eval_opposite
  Signed.eval_add Signed.eval_mul

namespace Frac

variable (x : ℕ → ℝ) (u v : Frac)

private theorem eval_num (n : ℕ) : (num n).eval x = n := by simp [num, eval]

private theorem eval_neg : u.neg.eval x = -u.eval x := by
  simp [neg, eval]
  ring

private theorem eval_add : (u.add v).eval x = u.eval x + v.eval x := by
  unfold add
  cases h : (u.d == v.d)
  case true =>
    simp [eval, eq_of_beq h]
    ring
  have hp : 0 < Nat.lcm (u.d+1) (v.d+1) := Nat.lcm_pos (by omega) (by omega)
  simp only [Bool.cond_false, eval, Signed.eval_add, Signed.eval_mul, Signed.eval_num,
    Nat.sub_add_cancel hp]
  rw [Nat.cast_div_charZero (Nat.dvd_lcm_left ..), Nat.cast_div_charZero (Nat.dvd_lcm_right ..)]
  field_simp
  ring

private theorem eval_mul : (u.mul v).eval x = u.eval x * v.eval x := by
  have hp : 0 < (u.d+1)*(v.d+1) := by positivity
  simp only [eval, mul, Signed.eval_add, Signed.eval_mul, Signed.eval_num, Nat.sub_add_cancel hp,
    Nat.cast_mul, div_mul_div_comm]
  congr 1
  push_cast
  linear_combination -(u.b.eval x) * v.b.eval x * root_sq

private theorem eval_pow (n : ℕ) : (u.pow n).eval x = u.eval x ^ n := by
  unfold pow
  induction n <;> simp [eval_num, eval_mul, pow_succ, *]

end Frac

@[expose] public section

/-- Expression syntax. -/
inductive E
| var (i : ℕ)
| num (n : ℕ)
| radical
| neg (u : E)
| add (u v : E)
| sub (u v : E)
| mul (u v : E)
| pow (u : E) (n : ℕ)
| divN (u : E) (d : ℕ) -- divisor d+1
| divR (u : E)

namespace E

def lit (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 1 else n

def eval (x : ℕ → ℝ) : E → ℝ :=
  E.rec x lit root
    (fun _ a => -a)
    (fun _ _ a b => a + b)
    (fun _ _ a b => a - b)
    (fun _ _ a b => a * b)
    (fun _ n a => a ^ n)
    (fun _ d a => a / lit (d+1))
    (fun _ a => a / root)

def frac : E → Frac :=
  E.rec
    (fun i => ⟨0, .pos (.var i), .z⟩)
    Frac.num
    ⟨0, .z, .num 1⟩
    (fun _ => Frac.neg)
    (fun _ _ => Frac.add)
    (fun _ _ a b => a.add b.neg)
    (fun _ _ => Frac.mul)
    (fun _ n a => a.pow n)
    (fun _ d a => a.mul ⟨d, .num 1, .z⟩)
    (fun _ a => a.mul ⟨107, .z, .num 1⟩)

def check (plan : Plan) (mode : Option ℕ) (u v : E) : Bool :=
  let f := (u.sub v).frac
  P.check plan mode f.a.left f.a.right &&
    P.check plan mode f.b.left f.b.right

end E
end

namespace E

private lemma lit_eq (n : ℕ) : lit n = n := by unfold lit; split_ifs <;> simp_all

private theorem frac_ok (x : ℕ → ℝ) (u : E) :
    u.frac.eval x = u.eval x := by
  unfold frac eval
  induction u <;> simp only [Frac.eval_add, Frac.eval_neg, Frac.eval_num, lit_eq,
    Frac.eval_mul, Frac.eval_pow, sub_eq_add_neg, *]
  case var => simp [Frac.eval, Signed.eval, Signed.left, Signed.right, P.eval]
  case radical => simp [Frac.eval]
  case divN => simp [Frac.eval, div_eq_mul_inv]
  case divR =>
    have hr : root / 108 = root⁻¹ := by
      have hp : 0 < root := by unfold root; positivity
      field_simp
      linear_combination root_sq
    simp only [Frac.eval, Signed.eval_num, Signed.eval_z]
    push_cast
    rw [one_mul, zero_add, hr, ← div_eq_mul_inv]

/-- Equality by packing. -/
public theorem equal (plan : Plan) (x : ℕ → ℝ) (u v : E)
    (h : check plan none u v = true) : u.eval x = v.eval x := by
  simp only [check, Bool.and_eq_true] at h
  apply sub_eq_zero.mp
  change (u.sub v).eval x = 0
  rw [← frac_ok, Frac.eval]
  simp only [Signed.eval, P.equal x h.1, P.equal x h.2]
  simp

/-- Inequality by packing. -/
public theorem le (plan : Plan) (fuel : ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (u v : E)
    (h : check plan (some fuel) u v = true) : u.eval x ≤ v.eval x := by
  simp only [check, Bool.and_eq_true] at h
  apply sub_nonpos.mp
  change (u.sub v).eval x ≤ 0
  rw [← frac_ok, Frac.eval]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact add_nonpos (sub_nonpos.mpr (P.le hx h.1))
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (P.le hx h.2)) (Real.sqrt_nonneg _))

end E
end OAI.NumberTheory.Beal.Klein.Pack
