module

public import Mathlib.Basic.Real.Basic

/-!
Kernel lemmas for the real polynomial proof emitter in `OAI.MathematicalPhysics.NewtonianGravity.Est.Ring`.

* In normal forms we use coefficients `C` (simple rational representation) and
  `P x n a b` for `x ^ n * a + b`.
* During normalization, each proof has the form `original = nf`.
* Thin wrapper defs for real operations simplify and speed up proof generation.
* All lemma arguments explicit, for clarity of the generated applications.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert

def zero : ℝ := 0
def one : ℝ := 1
def ofNat (n : ℕ) : ℝ := OfNat.ofNat (n + 2)
def natCast (n : ℕ) : ℝ := n
def intPos (n : ℕ) : ℝ := (Int.ofNat n : ℤ)
def intNeg (n : ℕ) : ℝ := (Int.negSucc n : ℤ)
def plus (x y : ℝ) := x + y
def times (x y : ℝ) := x * y
def minus (x y : ℝ) := x - y
def neg (x : ℝ) := -x
def pow (x : ℝ) (n : ℕ) := x ^ n
def inv (x : ℝ) := x⁻¹
def divide (x y : ℝ) := x / y

structure Frac where
  p : ℕ
  n : ℕ
  d : ℕ

def C (q : Frac) : ℝ :=
  (q.p - (q.n : ℝ)) / q.d.succ

def P (x : ℝ) (n : ℕ) (a b : ℝ) :=
  x ^ n * a + b

lemma refl (x : ℝ) : x = x := rfl
lemma trueEq : true = true := rfl

/-! ### Rational coefficient arithmetic -/

local notation "z" => (nat_lit 0)
local notation "u" => (nat_lit 1)
local notation "C0" => C ⟨z, z, z⟩
local notation "C1" => C ⟨u, z, z⟩
local notation "Cneg" => C ⟨z, u, z⟩

private lemma czero : C0 = 0 := by
  change C ⟨0, 0, 0⟩ = _
  simp [C]

private lemma cone : C1 = 1 := by
  change C ⟨1, 0, 0⟩ = _
  simp [C]

private lemma cneg : Cneg = -1 := by
  change C ⟨0, 1, 0⟩ = _
  simp [C]

private lemma den_pos (d : ℕ) : 0 < (d.succ : ℝ) :=
  Nat.cast_pos.mpr d.succ_pos

lemma coeff_pos (n d : ℕ) : 0 < C ⟨n.succ, z, d⟩ := by
  change 0 < ((n.succ : ℝ) - (↑(0 : ℕ) : ℝ)) / d.succ
  rw [Nat.cast_zero, sub_zero]
  exact div_pos (den_pos _) (den_pos _)

-- Use primitive Nat operations for fast reduction in the kernel.
local infixl:65 " +ₙ " => Nat.add
local infixl:70 " *ₙ " => Nat.mul

def checkEq (p n d : ℕ) (t : Frac) : Bool :=
  Nat.beq (p *ₙ t.d.succ +ₙ t.n *ₙ d) (t.p *ₙ d +ₙ n *ₙ t.d.succ)

def checkAdd (r s t : Frac) : Bool :=
  checkEq
    (r.p *ₙ s.d.succ +ₙ r.d.succ *ₙ s.p)
    (r.n *ₙ s.d.succ +ₙ r.d.succ *ₙ s.n)
    (r.d.succ *ₙ s.d.succ) t

def checkMul (r s t : Frac) : Bool :=
  checkEq (r.p *ₙ s.p +ₙ r.n *ₙ s.n) (r.p *ₙ s.n +ₙ r.n *ₙ s.p)
    (r.d.succ *ₙ s.d.succ) t

private lemma checkEq_spec {p n d : ℕ} {t : Frac} (h : checkEq p n d t = true) (hd : 0 < d) :
    ((p : ℝ) - n) / d = C t := by
  rw [C, div_eq_div_iff (Nat.cast_pos (α := ℝ) |>.mpr hd).ne' (den_pos _).ne',
    sub_mul, sub_mul, sub_eq_sub_iff_add_eq_add, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
  rw [checkEq, Nat.beq_eq] at h
  exact congrArg _ h

lemma add_coeff (r s t : Frac) (h : checkAdd r s t = true) :
    plus (C r) (C s) = C t := by
  rw [plus, C, C, div_add_div _ _ (den_pos _).ne' (den_pos _).ne', sub_mul, mul_sub,
    sub_add_sub_comm]
  simp only [← Nat.cast_mul, ← Nat.cast_add]
  exact checkEq_spec h (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

private lemma expand (a b c d : ℝ) :
    (a - b) * (c - d) = a*c + b*d - (a*d + b*c) := by
  rw [sub_mul, mul_sub, mul_sub, sub_eq_add_neg, neg_sub, sub_add_sub_comm]

lemma mul_coeff (r s t : Frac) (h : checkMul r s t = true) :
    times (C r) (C s) = C t := by
  rw [times, C, C, div_mul_div_comm, expand]
  simp only [← Nat.cast_mul, ← Nat.cast_add]
  exact checkEq_spec h (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-! ### Normal form addition -/

lemma add_zero_l (a : ℝ) : plus C0 a = a := by rw [plus, czero, zero_add]
lemma add_zero_r (a : ℝ) : plus a C0 = a := by rw [plus, czero, add_zero]

lemma add_l (x : ℝ) (n : ℕ) (a b c w : ℝ) (h : plus b c = w) :
    plus (P x n a b) c = P x n a w := by
  rw [← h]
  exact add_assoc _ _ _

lemma add_r (x : ℝ) (n : ℕ) (a b c w : ℝ) (h : plus c b = w) :
    plus c (P x n a b) = P x n a w := by
  rw [← h]
  exact add_left_comm _ _ _

lemma add_both (x : ℝ) (n : ℕ) (a b c d y w : ℝ)
    (h : plus a c = y) (k : plus b d = w) :
    plus (P x n a b) (P x n c d) = P x n y w := by
  rw [← h, ← k]
  unfold P plus
  rw [mul_add, add_add_add_comm]

lemma add_cancel (x : ℝ) (n : ℕ) (a b c d w : ℝ)
    (h : plus a c = C0) (k : plus b d = w) :
    plus (P x n a b) (P x n c d) = w := by
  rw [add_both x n a b c d _ _ h k, czero, P, mul_zero, zero_add]

/-! ### Normal form multiplication -/

lemma shift_zero (x : ℝ) (n : ℕ) : P x n C0 C0 = C0 := by rw [czero, P, mul_zero, zero_add]

lemma shift_cons (x : ℝ) (n m : ℕ) (a b w : ℝ) (h : P x n b C0 = w) :
    P x n (P x m a b) C0 = P x (n +ₙ m) a w := by
  change _ = P x (n + m) a w
  rw [← h]
  unfold P
  rw [pow_add, mul_assoc, mul_add, add_assoc]

lemma mul_zero_l (a : ℝ) : times C0 a = C0 := by rw [times, czero, zero_mul]
lemma mul_zero_r (a : ℝ) : times a C0 = C0 := by rw [times, czero, mul_zero]
lemma mul_one_l (a : ℝ) : times C1 a = a := by rw [times, cone, one_mul]
lemma mul_one_r (a : ℝ) : times a C1 = a := by rw [times, cone, mul_one]

lemma mul_l (x : ℝ) (n : ℕ) (a b c y w : ℝ) (h : times a c = y) (k : times b c = w) :
    times (P x n a b) c = P x n y w := by
  rw [← h, ← k]
  unfold P times
  rw [add_mul, mul_assoc]

lemma mul_r (x : ℝ) (n : ℕ) (a b c y w : ℝ) (h : times c a = y) (k : times c b = w) :
    times c (P x n a b) = P x n y w := by
  rw [← h, ← k]
  unfold P times
  rw [mul_add, mul_left_comm]

lemma mul_mono (x : ℝ) (n m : ℕ) (a c y : ℝ) (h : times a c = y) :
    times (P x n a C0) (P x m c C0) = P x (n +ₙ m) y C0 := by
  change _ = P x (n + m) y C0
  rw [← h]
  unfold P times
  rw [czero, add_zero, add_zero, add_zero, pow_add, mul_mul_mul_comm]

lemma mul_both (x : ℝ) (n : ℕ) (a b c y w s r : ℝ)
    (h : times a c = y) (k : times b c = w) (f : P x n y C0 = s) (g : plus s w = r) :
    times (P x n a b) c = r := by
  rw [mul_l _ _ _ _ _ _ _ h k, ← g, ← f, P, plus, P, czero, add_zero]

/-! ### Normalizing ring expressions -/

lemma «done» (a b c : ℝ) (h : a = c) (k : b = c) : a = b := h.trans k.symm

lemma «replace» (a b c : ℝ) (h : a = b) (k : b = c) : a = c := h.trans k

lemma atom (x : ℝ) : x = P x u C1 C0 := by
  change x = P x 1 C1 C0
  rw [P, czero, cone, pow_one, mul_one, add_zero]

lemma norm_zero : zero = C0 := czero.symm
lemma norm_one : one = C1 := cone.symm

lemma norm_natCast (n : ℕ) : natCast n = C ⟨n, z, z⟩ := by
  change (n : ℝ) = C ⟨n, 0, 0⟩
  simp [C]

lemma norm_ofNat (n : ℕ) : ofNat n = C ⟨n.succ.succ, z, z⟩ := norm_natCast _

lemma norm_intPos (n : ℕ) : intPos n = C ⟨n, z, z⟩ := by
  change ((n : ℤ) : ℝ) = _
  rw [Int.cast_natCast]
  exact norm_natCast _

lemma norm_intNeg (n : ℕ) : intNeg n = C ⟨z, n.succ, z⟩ := by
  change ((-(n.succ : ℤ) : ℤ) : ℝ) = C ⟨0, n.succ, 0⟩
  simp [C]

lemma norm_add (x y a b c : ℝ) (h : x = a) (k : y = b) (f : plus a b = c) :
    plus x y = c := by rw [h, k, f]

lemma norm_mul (x y a b c : ℝ) (h : x = a) (k : y = b) (f : times a b = c) :
    times x y = c := by rw [h, k, f]

lemma norm_neg (x a b : ℝ) (h : x = a) (k : times Cneg a = b) :
    neg x = b := by rw [← k, cneg, times, neg_one_mul, h]; rfl

lemma norm_sub (x y a b c : ℝ) (h : x = a) (k : neg y = b) (f : plus a b = c) :
    minus x y = c := by rw [← f, ← h, ← k]; exact sub_eq_add_neg _ _

lemma pow_zero (x : ℝ) : pow x z = C1 :=
  (_root_.pow_zero x).trans cone.symm

lemma pow_one (x a : ℝ) (h : x = a) : pow x u = a :=
  (_root_.pow_one x).trans h

lemma pow_double (x : ℝ) (m : ℕ) (a b : ℝ)
    (h : pow x m = a) (k : times a a = b) :
    pow x (m +ₙ m) = b := by rw [← k, ← h]; exact pow_add x m m

lemma pow_succ (x : ℝ) (m : ℕ) (a b c : ℝ)
    (h : x = a) (k : pow x m = b) (f : times a b = c) :
    pow x m.succ = c := by rw [← f, ← k, ← h]; exact pow_succ' x m

lemma norm_inv_zero (x : ℝ) (h : x = C0) : inv x = C0 := by rw [h, czero, inv, inv_zero]

lemma norm_inv (x a b : ℝ) (h : x = a) (k : times a b = C1) :
    inv x = b := by
  rw [h]
  exact inv_eq_of_mul_eq_one_right (k.trans cone)

lemma norm_div (x y a b c : ℝ) (h : x = a) (k : inv y = b) (f : times a b = c) :
    divide x y = c := by rw [← f, ← h, ← k]; exact div_eq_mul_inv _ _

end OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert
