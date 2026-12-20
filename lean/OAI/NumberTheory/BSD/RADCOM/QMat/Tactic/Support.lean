module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Lemmas used in proofs built by `qmat`. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.QMatTac.Prf

/-! ### Rational coefficients -/

def rat (p n d : Nat) : ℝ := ((p : ℝ) - n) / (d + 1)

theorem rat_nat (p : Nat) : rat p 0 0 = (p : ℝ) := by simp [rat]
theorem rat_zero : rat 0 0 0 = 0 := by simp [rat]
theorem rat_one : rat 1 0 0 = 1 := by simp [rat]

-- Tests using Nat.beq, to receive the proof `true=true`
theorem rat_add (p n d q m e r t f : Nat)
    (h : Nat.beq (((p * (e+1) + q * (d+1)) * (f+1)) + t * (d+1) * (e+1))
      (((n * (e+1) + m * (d+1)) * (f+1)) + r * (d+1) * (e+1)) = true) :
    rat p n d + rat q m e = rat r t f := by
  have g := congrArg (Nat.cast : ℕ → ℝ) (Nat.eq_of_beq_eq_true h)
  push_cast at g
  unfold rat
  field_simp
  linarith

theorem rat_cancel (p n d : Nat) : rat p n d + rat n p d = 0 := by
  simp [rat, ← add_div]

theorem rat_neg (p n d : Nat) : -rat p n d = rat n p d := by simp [rat, ← neg_div]

theorem rat_mul (p n d q m e r t f : Nat)
    (h : Nat.beq ((p*q+n*m)*(f+1) + t*(d+1)*(e+1))
      ((p*m+n*q)*(f+1) + r*(d+1)*(e+1)) = true) :
    rat p n d * rat q m e = rat r t f := by
  have g := congrArg (Nat.cast : ℕ → ℝ) (Nat.eq_of_beq_eq_true h)
  push_cast at g
  unfold rat
  field_simp
  linarith

/-! ### Polynomials

`cons` denotes a coefficient times a monomial plus a tail.
We work over an arbitrary space for the additive operations. -/

structure Space where
  R : Type
  [g : AddCommGroup R]
  [mod : Module ℝ R]

attribute [instance] Space.g Space.mod

def real : Space := { R := ℝ }

variable (S : Space)

def z : S.R := 0
def plus (x y : S.R) := x + y
def cons (c : ℝ) (x p : S.R) := c • x + p

theorem viaZero : (0:S.R) = z S := rfl

theorem addZ (p : S.R) : plus S p (z S) = p := add_zero _

theorem zAdd (p : S.R) : plus S (z S) p = p := zero_add _

-- Sorted merge
theorem addGt (c : ℝ) (x p q r : S.R) (h : plus S p q = r) :
    plus S (cons S c x p) q = cons S c x r := by
  subst r; exact add_assoc _ _ _

theorem addLt (c : ℝ) (x p q r : S.R) (h : plus S p q = r) :
    plus S p (cons S c x q) = cons S c x r := by
  subst r; exact add_left_comm _ _ _

theorem addEq (c d e : ℝ) (x p q r : S.R) (hc : c + d = e) (h : plus S p q = r) :
    plus S (cons S c x p) (cons S d x q) = cons S e x r := by
  subst e r
  unfold plus cons
  rw [add_smul]
  exact add_add_add_comm ..

theorem addCancel (c d : ℝ) (x p q r : S.R) (hc : c + d = 0) (h : plus S p q = r) :
    plus S (cons S c x p) (cons S d x q) = r := by
  rw [addEq S c d 0 x p q r hc h, cons, zero_smul, zero_add]

theorem viaAdd (x y p q r : S.R) (hx : x = p) (hy : y = q) (h : plus S p q = r) :
    x + y = r := by subst x y; exact h

def minus (p : S.R) := -p

theorem negZ : minus S (z S) = z S := neg_zero

theorem negCons (c d : ℝ) (x p r : S.R) (hc : -c = d) (h : minus S p = r) :
    minus S (cons S c x p) = cons S d x r := by
  subst d r
  rw [minus, cons, neg_add, cons, neg_smul]
  rfl

theorem viaNeg (x p r : S.R) (hx : x = p) (h : minus S p = r) : -x = r := by
  subst x; exact h

theorem viaSub (x y p q nq r : S.R) (hx : x = p) (hy : y = q)
    (hn : minus S q = nq) (h : plus S p nq = r) : x - y = r := by
  subst x y nq
  rw [sub_eq_add_neg]
  exact h

-- The zero-polynomial certificate facts.
def Vanish (p : S.R) := p = z S

theorem rule (x y p : S.R) (h : x - y = p) (e : x = y) :
    Vanish S p := by subst p x; exact sub_self y

theorem addVanish (p q r : S.R) (hp : Vanish S p) (hq : Vanish S q)
    (h : plus S p q = r) : Vanish S r := by
  unfold Vanish at *
  subst p q r
  exact zAdd ..

theorem close (x y : S.R) (h : x - y = z S) : x = y := sub_eq_zero.mp h

-- If found cert deps = -goal. Can negate coefficients in deps so get goal.
theorem finish (x y p : S.R) (h : x - y = p) (e : Vanish S p) : x = y :=
  close S x y (h.trans e)

/-! ### Unary operations -/

structure Un (S T : Space) where
  f : S.R → T.R
  add : ∀ x y, f (x+y) = f x + f y
  scale : ∀ (c : ℝ) x, f (c • x) = c • f x

section
variable (T : Space) (u : Un S T)

theorem unZ : u.f (z S) = z T := by
  simpa [z] using u.scale 0 (z S)

theorem unCons (c : ℝ) (x p : S.R) (y q r : T.R)
    (h : u.f x = y) (hp : u.f p = q)
    (hr : plus T (cons T c y (z T)) q = r) :
    u.f (cons S c x p) = r := by
  subst y q r
  unfold plus cons z
  rw [add_zero, u.add, u.scale]

theorem viaUn (x p : S.R) (q : T.R) (hx : x = p) (h : u.f p = q) :
    u.f x = q := by subst x; exact h

theorem unVanish (p : S.R) (q : T.R) (hp : Vanish S p) (h : u.f p = q) :
    Vanish T q := by
  unfold Vanish at hp
  subst p q
  exact unZ ..
end

/-! ### Binary operations -/

structure Bi (S T U : Space) where
  f : S.R → T.R → U.R
  addL : ∀ x y z, f (x+y) z = f x z + f y z
  scaleL : ∀ (c : ℝ) x y, f (c • x) y = c • f x y
  addR : ∀ x y z, f x (y+z) = f x y + f x z
  scaleR : ∀ (c : ℝ) x y, f x (c • y) = c • f x y

section
variable (T U : Space) (b : Bi S T U)

theorem biZ (q : T.R) : b.f (z S) q = z U := by
  simpa [z] using b.scaleL 0 (z S) q

theorem biRZ (p : S.R) : b.f p (z T) = z U := by
  simpa [z] using b.scaleR 0 p (z T)

theorem biMon (c d e : ℝ) (x : S.R) (y q : T.R) (w r : U.R)
    (hc : c*d = e) (h : b.f x y = w) (hq : b.f (cons S c x (z S)) q = r) :
    b.f (cons S c x (z S)) (cons T d y q) = cons U e w r := by
  subst e w r
  unfold cons z
  rw [add_zero, b.addR, b.scaleL, b.scaleR, smul_smul]

theorem biCons (c : ℝ) (x p : S.R) (q : T.R) (a d r : U.R)
    (hx : b.f (cons S c x (z S)) q = a) (hp : b.f p q = d)
    (h : plus U a d = r) :
    b.f (cons S c x p) q = r := by
  subst a d r
  unfold cons z plus
  rw [b.addL, add_zero]

theorem viaBi (x p : S.R) (y q : T.R) (r : U.R)
    (hx : x = p) (hy : y = q) (h : b.f p q = r) :
    b.f x y = r := by subst x y; exact h

theorem biVanishL (p : S.R) (q : T.R) (r : U.R) (hp : Vanish S p) (h : b.f p q = r) :
    Vanish U r := by
  unfold Vanish at hp
  subst p r
  exact biZ ..

theorem biMonR (c d e : ℝ) (x p : S.R) (y : T.R) (w r : U.R)
    (hc : c*d = e) (h : b.f x y = w) (hq : b.f p (cons T d y (z T)) = r) :
    b.f (cons S c x p) (cons T d y (z T)) = cons U e w r := by
  subst e w r
  unfold cons z
  rw [add_zero, b.addL, b.scaleL, b.scaleR, smul_smul]

theorem biConsR (c : ℝ) (y q : T.R) (p : S.R) (a d r : U.R)
    (hy : b.f p (cons T c y (z T)) = a) (hq : b.f p q = d)
    (h : plus U a d = r) :
    b.f p (cons T c y q) = r := by
  subst a d r
  unfold cons z plus
  rw [b.addR, add_zero]

theorem biVanishR (p : S.R) (q : T.R) (r : U.R) (hq : Vanish T q) (h : b.f p q = r) :
    Vanish U r := by
  unfold Vanish at hq
  subst q r
  exact biRZ ..
end

/-! ### Real multiplication -/

def rr : Bi real real real where
  f (x y : ℝ) := x * y
  addL (x y z : ℝ) := add_mul x y z
  addR (x y z : ℝ) := mul_add x y z
  scaleL (c x y : ℝ) := mul_assoc c x y
  scaleR (c x y : ℝ) := mul_left_comm x c y

-- Real words, with trailing 1; product lemma uses `rr.f` in type.
def rmul (x y : ℝ) := x * y
def rone : ℝ := 1

theorem rr1 (y : ℝ) : rr.f rone y = y := one_mul y

theorem rr2 (x : ℝ) : rr.f x rone = x := mul_one x

theorem rrl (x y t w : ℝ) (h : rr.f y t = w) :
    rr.f (rmul x y) t = rmul x w := by subst w; exact mul_assoc x y t

theorem rrr (x y t w : ℝ) (h : rr.f x t = w) :
    rr.f x (rmul y t) = rmul y w := by subst w; exact mul_left_comm x y t

theorem realAtom (x : ℝ) :
    x = cons real (rat 1 0 0) (rmul x rone) (z real) := by
  rw [rat_one]
  change x = 1 * (x * 1) + 0
  simp

def number (c : ℝ) := cons real c rone (z real)

theorem number_eq (c : ℝ) : number c = c := by
  change c * 1 + 0 = c
  simp

theorem ofOne : (1:ℝ) = cons real (rat 1 0 0) rone (z real) := by
  rw [rat_one]
  exact (number_eq _).symm

theorem ofNat (n : ℕ) : (n:ℝ) = cons real (rat n 0 0) rone (z real) := by
  rw [rat_nat]
  exact (number_eq _).symm

theorem ofNatZ : ((0:ℕ):ℝ) = z real := Nat.cast_zero

/-! ### Real division and small powers -/

def inv (x : ℝ) := x⁻¹

theorem useInv (x y : ℝ) (h : x = y) :
    x⁻¹ = cons real (rat 1 0 0) (rmul (inv y) rone) (z real) := by
  subst y; exact realAtom _

theorem useInvZero (x : ℝ) (h : x = z real) :
    x⁻¹ = z real := by subst x; exact inv_zero

theorem useInvRat (x c d : ℝ)
    (h : x = cons real c rone (z real))
    (e : c * d = rat 1 0 0) :
    x⁻¹ = cons real d rone (z real) := by
  change x = number c at h
  change x⁻¹ = number d
  rw [h, number_eq, number_eq]
  rw [rat_one] at e
  exact inv_eq_of_mul_eq_one_right e

theorem viaInvInv (x p : ℝ) (h : x = p) : (x⁻¹)⁻¹ = p := by rwa [inv_inv]

theorem viaInvNeg (x p : ℝ) (h : -(x⁻¹) = p) : (-x)⁻¹ = p := by rwa [inv_neg]

theorem viaInvMul (x y p : ℝ) (h : x⁻¹ * y⁻¹ = p) :
    (x * y)⁻¹ = p := by rwa [mul_inv]

theorem viaInvDiv (x y p : ℝ) (h : x⁻¹ * y = p) :
    (x / y)⁻¹ = p := by rwa [inv_div, div_eq_inv_mul]

theorem viaDiv (x y p : ℝ) (h : x * y⁻¹ = p) :
    x / y = p := by rwa [div_eq_mul_inv]

theorem viaInvPow (x : ℝ) (n : ℕ) (p : ℝ) (h : (x⁻¹)^n = p) :
    (x^n)⁻¹ = p := by rwa [← inv_pow]

def rpow (x : ℝ) (n : ℕ) := x ^ n

theorem powZ (x : ℝ) :
    x^(0:ℕ) = cons real (rat 1 0 0) rone (z real) := by
  rw [pow_zero]; exact ofOne

theorem powOne (x p : ℝ) (h : x = p) : x^(1:ℕ) = p := by rwa [pow_one]

theorem powStep (x : ℝ) (n : ℕ) (p : ℝ) (h : x^n * x = p) :
    x^(n+1) = p := by rwa [pow_succ]

theorem powDouble (x : ℝ) (n : ℕ) (p : ℝ) (h : x^n * x^n = p) :
    x^(n+n) = p := by rwa [pow_add]

theorem invCancel (x : ℝ) (h : x ≠ 0) : x * x⁻¹ = 1 := mul_inv_cancel₀ h

theorem positive (x : ℝ) (h : 0 < x) : x ≠ 0 := ne_of_gt h

theorem negative (x : ℝ) (h : x < 0) : x ≠ 0 := ne_of_lt h
