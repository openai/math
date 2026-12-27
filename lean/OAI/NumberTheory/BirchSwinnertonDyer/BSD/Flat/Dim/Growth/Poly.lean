module

public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Low-level coefficient polynomials for `grow`. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth

/-! Proof templates. To limit kernel costs, we specialize typing rather
than relying on, e.g., instances and higher-order congruences at check time. -/
namespace P

public section

/-!
Normal form: a sum of nonconstant terms (monomial with coefficient), plus
constant. Operations use specialized lemmas throughout.
Monomials: variable product (1 or more variables).
-/

-- Number literal `n / (d+1)`.
@[expose] def num (n : ℤ) (d : ℕ) : ℚ := n / (d+1 : ℚ)

lemma num_zero : num 0 0 = 0 := by norm_num [num]
lemma num_one : num 1 0 = 1 := by norm_num [num]

@[expose] def mono (x y : ℚ) := x*y
@[expose] def term (c m t : ℚ) := c*m + t

lemma bez_add (a : ℤ) (b : ℕ) (c : ℤ) (d : ℕ) (e : ℤ) (f : ℕ)
    (h : decide ((a*(d+1) + c*(b+1))*(f+1) = e*((b+1)*(d+1))) = true) :
    num a b + num c d = num e f := by
  unfold num
  rw [div_add_div _ _ (by positivity) (by positivity)]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have g := congrArg (Int.cast (R := ℚ)) (of_decide_eq_true h)
  push_cast at g
  rw [mul_comm (↑c : ℚ)] at g
  exact g

lemma bez_mul (a : ℤ) (b : ℕ) (c : ℤ) (d : ℕ) (e : ℤ) (f : ℕ)
    (h : decide (a*c*(f+1) = e*((b+1)*(d+1))) = true) :
    num a b * num c d = num e f := by
  unfold num
  rw [div_mul_div_comm]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  exact_mod_cast of_decide_eq_true h

/-- reciprocal via multiplication (zero handled separately). -/
lemma for_inv (x y : ℚ) (h : x * y = num 1 0) : x⁻¹ = y :=
  inv_eq_of_mul_eq_one_right (h.trans num_one)
lemma zero_inv : (num 0 0)⁻¹ = num 0 0 := by rw [num_zero, inv_zero]

lemma atom (a : ℚ) : a = term (num 1 0) a (num 0 0) :=
  by rw [term, num_one, num_zero, one_mul, add_zero]

lemma add0 (t : ℚ) : t + num 0 0 = t := by rw [num_zero, add_zero]
lemma zeroadd (t : ℚ) : num 0 0 + t = t := by rw [num_zero, zero_add]
lemma mul0 (t : ℚ) : t * num 0 0 = num 0 0 := by rw [num_zero, mul_zero]
lemma zeromul (t : ℚ) : num 0 0 * t = num 0 0 := by rw [num_zero, zero_mul]
lemma mul1 (t : ℚ) : t * num 1 0 = t := by rw [num_one, mul_one]
lemma onemul (t : ℚ) : num 1 0 * t = t := by rw [num_one, one_mul]

lemma addL (c m t x s : ℚ) (h : t + x = s) :
    term c m t + x = term c m s := by
  rw [term, term, ← h, add_assoc]

lemma addR (x c m t s : ℚ) (h : x + t = s) :
    x + term c m t = term c m s := by
  rw [term, term, ← h, add_left_comm]

lemma addBoth (c d m t u e s : ℚ) (h : c + d = e) (k : t + u = s) :
    term c m t + term d m u = term e m s := by
  unfold term; rw [← h, ← k, add_mul]; ac_rfl

lemma addCancel (c d m t u s : ℚ) (h : c + d = num 0 0) (k : t + u = s) :
    term c m t + term d m u = s := by
  rw [addBoth _ _ _ _ _ _ _ h k, num_zero, term, zero_mul, zero_add]

-- Multiplication.
lemma monoL (x m r s : ℚ) (h : m*r = s) :
    mono x m * r = mono x s := by
  rw [mono, mono, mul_assoc, h]

lemma monoR (x m r s : ℚ) (h : r*m = s) :
    r * mono x m = mono x s := by
  rw [mono, mono, mul_left_comm, h]

lemma mono1L (x r : ℚ) : x * r = mono x r := by rfl
lemma mono1R (x r : ℚ) : r * x = mono x r := mul_comm _ _

lemma scale (c d m t e s : ℚ) (h : c*d = e) (k : c*t = s) :
    c * term d m t = term e m s := by
  rw [term, term, mul_add, ← mul_assoc, h, k]

-- scale poly by term. Recursive monomial multiplication.
lemma tmZero (c m : ℚ) : c * m * num 0 0 = num 0 0 := mul0 _
lemma tmNum (c m d e : ℚ) (h : c*d = e) :
    c * m * d = term e m (num 0 0) := by
  rw [term, num_zero, add_zero, ← h]; ac_rfl
lemma tm (c m d n t e p s : ℚ)
    (h : c*d = e) (k : m*n = p) (l : c*m*t = s) :
    c * m * term d n t = term e p s := by
  rw [term, term, mul_add, ← h, ← k, l]
  ac_rfl

lemma mulStep (c m t x u v s : ℚ)
    (h : c*m*x = u) (k : t*x = v) (a : u+v = s) :
    term c m t * x = s := by
  rw [term, add_mul, h, k, a]

lemma mulSwap (a b c : ℚ) (h : b*a=c) : a*b=c := (mul_comm _ _).trans h

lemma neg (x y : ℚ) (h : num (-1) 0 * x = y) : -x = y := by
  have : num (-1) 0 = -1 := by norm_num [num]
  rw [this, neg_one_mul] at h; exact h

lemma sub (x y z r : ℚ) (h : -y=z) (k : x+z=r) : x-y=r := by
  rw [sub_eq_add_neg, h, k]

-- Parsing
lemma ofNat (x : ℕ) : (x:ℚ) = num (Int.ofNat x) 0 := by simp [num]

lemma normAdd (x y a b c : ℚ) (h : x=a) (k : y=b) (l : a+b=c) :
    x+y=c := h ▸ k ▸ l

lemma normNeg (x a b : ℚ) (h : x=a) (k : -a=b) :
    -x=b := h ▸ k
lemma normMul (x y a b c : ℚ) (h : x=a) (k : y=b) (l : a*b=c) :
    x*y=c := h ▸ k ▸ l
lemma normSub (x y a b c : ℚ) (h : x=a) (k : y=b) (l : a-b=c) :
    x-y=c := h ▸ k ▸ l
lemma normDiv (x y a b c : ℚ) (h : x=a) (k : y⁻¹=b) (l : a*b=c) :
    x/y=c := by rw [div_eq_mul_inv,h,k,l]
lemma normInv (x a b : ℚ) (h : x=a) (k : a⁻¹=b) : x⁻¹=b := h ▸ k
end
end P

open Lean

public meta section

def call (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

def boolProof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def intExpr : Int → Expr
  | .ofNat n => call ``Int.ofNat #[mkRawNatLit n]
  | .negSucc n => call ``Int.negSucc #[mkRawNatLit n]

def numArgs (n : Rat) := #[intExpr n.num, mkRawNatLit (n.den - 1)]
def num (n : Rat) := call ``P.num (numArgs n)

/-- Unique scalar atom, already a rational Expr. -/
structure Var where
  idx : Nat
  e : Expr
  deriving BEq, Hashable, Inhabited

/-- Monomial, stored nonempty. Sorted variable indices. -/
structure Mon where
  xs : List Var
  e : Expr
  deriving BEq, Hashable, Inhabited

instance : Ord Mon where
  compare x y :=
    (compare x.xs.length y.xs.length).then <|
      compare (x.xs.map Var.idx) (y.xs.map Var.idx)

/-- Sparse polynomial. Descending order by graded lex on variable lists. -/
inductive Poly
  | cn (c : Rat)
  | tm (c : Rat) (m : Mon) (tail : Poly) (e : Expr)
  deriving BEq, Hashable, Inhabited

namespace Poly

def e : Poly → Expr
  | .cn c => num c
  | .tm _ _ _ e => e

def cons (c : Rat) (m : Mon) (p : Poly) :=
  Poly.tm c m p (call ``P.term #[num c, m.e, p.e])

instance (n : Nat) : OfNat Poly n where ofNat := .cn n

def val? : Poly → Option Rat
  | .cn c => some c
  | _ => none

/-- Return polynomial and proof of equality to it. Operations follow this
convention (add x y starts from the literal sum of the two already-normal
forms; etc.) -/
def ofVar (x : Var) : Poly × Expr :=
  (cons 1 ⟨[x],x.e⟩ 0, call ``P.atom #[x.e])

def addNum (a b : Rat) : Expr :=
  call ``P.bez_add (numArgs a ++ numArgs b ++ numArgs (a+b) ++ #[boolProof])
def mulNum (a b : Rat) : Expr :=
  if a == 1 then call ``P.onemul #[num b]
  else if b == 1 then call ``P.mul1 #[num a]
  else call ``P.bez_mul (numArgs a ++ numArgs b ++ numArgs (a*b) ++ #[boolProof])

def invNum (a : Rat) : Expr :=
  if a == 0 then mkConst ``P.zero_inv
  else call ``P.for_inv #[num a,num (a⁻¹),mulNum a (a⁻¹)]

partial def add (x y : Poly) : Poly × Expr := Id.run do
  if x == 0 then return (y, call ``P.zeroadd #[y.e])
  if y == 0 then return (x, call ``P.add0 #[x.e])
  let left (c : Rat) (m : Mon) (t : Poly) : Poly × Expr :=
    let (s,h) := add t y
    (cons c m s, call ``P.addL #[num c, m.e, t.e, y.e, s.e, h])
  let right (c : Rat) (m : Mon) (t : Poly) : Poly × Expr :=
    let (s,h) := add x t
    (cons c m s, call ``P.addR #[x.e, num c, m.e, t.e, s.e, h])
  match x,y with
  | .cn a, .cn b => return (.cn (a+b), addNum a b)
  | .tm c m t _, .cn _ => return left c m t
  | .cn _, .tm c m t _ => return right c m t
  | .tm c m t _, .tm d n u _ =>
    match compare m n with
    | .gt => return left c m t
    | .lt => return right d n u
    | .eq =>
      let (s,h) := add t u
      if c+d == 0 then
        return (s, call ``P.addCancel #[num c,num d,m.e,t.e,u.e,s.e,addNum c d,h])
      return (cons (c+d) m s, call ``P.addBoth
        #[num c,num d,m.e,t.e,u.e,num (c+d),s.e,addNum c d,h])

def scale (c : Rat) (x : Poly) : Poly × Expr :=
  if c == 0 then (0, call ``P.zeromul #[x.e])
  else if x == 0 then (0, call ``P.mul0 #[num c])
  else if c == 1 then (x, call ``P.onemul #[x.e])
  else match x with
  | .cn d => (.cn (c*d), mulNum c d)
  | .tm d m t _ =>
    let (s,h) := scale c t
    (cons (c*d) m s, call ``P.scale
      #[num c,num d,m.e,t.e,num (c*d),s.e,mulNum c d,h])

def neg (x : Poly) : Poly × Expr :=
  let (y,h) := scale (-1) x
  (y, call ``P.neg #[x.e,y.e,h])

def sub (x y : Poly) : Poly × Expr :=
  let (z,h) := neg y
  let (w,k) := add x z
  (w, call ``P.sub #[x.e,y.e,z.e,w.e,h,k])

def consMon (x : Var) (m : Mon) : Mon := ⟨x :: m.xs, call ``P.mono #[x.e,m.e]⟩

partial def mulMon (m n : Mon) : Mon × Expr :=
  let x := m.xs.head!
  let y := n.xs.head!
  if x.idx ≤ y.idx then
    if m.xs.tail.isEmpty then (consMon x n, call ``P.mono1L #[x.e,n.e])
    else
      let t := m.e.appArg!
      let (s,h) := mulMon ⟨m.xs.tail,t⟩ n
      (consMon x s, call ``P.monoL #[x.e,t,n.e,s.e,h])
  else
    if n.xs.tail.isEmpty then (consMon y m, call ``P.mono1R #[y.e,m.e])
    else
      let t := n.e.appArg!
      let (s,h) := mulMon m ⟨n.xs.tail,t⟩
      (consMon y s, call ``P.monoR #[y.e,t,m.e,s.e,h])

def mulTerm (c : Rat) (m : Mon) (x : Poly) : Poly × Expr :=
  match x with
  | .cn d =>
    if d == 0 then (0, call ``P.tmZero #[num c,m.e])
    else (cons (c*d) m 0, call ``P.tmNum #[num c,m.e,num d,num (c*d),mulNum c d])
  | .tm d n t _ =>
    let (s,h) := mulTerm c m t
    let (p,k) := mulMon m n
    (cons (c*d) p s, call ``P.tm
      #[num c,m.e,num d,n.e,t.e,num (c*d),p.e,s.e,mulNum c d,k,h])

def mul (x y : Poly) : Poly × Expr :=
  match x,y with
  | .cn c, _ => scale c y
  | _, .cn c =>
    let (s,h) := scale c x
    (s, call ``P.mulSwap #[x.e,y.e,s.e,h])
  | .tm c m t _, _ =>
    let (u,h) := mulTerm c m y
    let (v,k) := mul t y
    let (s,a) := add u v
    (s, call ``P.mulStep #[num c,m.e,t.e,y.e,u.e,v.e,s.e,h,k,a])

def terms : Poly → List (Rat × Mon)
  | .cn _ => []
  | .tm c m t _ => (c,m) :: t.terms

def constant : Poly → Rat
  | .cn c => c
  | .tm _ _ t _ => t.constant

def coeff (m : Mon) : Poly → Rat
  | .cn _ => 0
  | .tm c n t _ => if m == n then c else t.coeff m

end Poly

def reasonable (q : Rat) := q.num.natAbs.log2 < 8192 && q.den.log2 < 8192

def Poly.reasonable (p : Poly) : Bool :=
  reasonable' p.constant && p.terms.length ≤ 64 &&
    p.terms.all fun (c,m) => reasonable' c && m.xs.length ≤ 64
where reasonable' := Growth.reasonable

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth
