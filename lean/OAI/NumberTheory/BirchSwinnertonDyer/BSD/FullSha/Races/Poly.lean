module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Parser

/-!
Sparse real polynomials and proof templates, for comparing `races` grades.
Approach inspired by `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Poly`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

@[expose] public section
noncomputable section
namespace P

/-!
Canonical form: sum of weights, each coefficient × `k.u ^ d` × monomial,
highest monomial first, lexicographic on exponents (u has priority).
-/

def fac (x : ℝ) (i : ℕ) (m : ℝ) := x^i*m

def wt (k : Knob) (c : ℤ) (d : ℕ) (m : ℝ) := (c:ℝ)*(k.u:ℝ)^d*m

def join (x p : ℝ) := x+p

lemma mergeNil (p : ℝ) : 0+p = p := zero_add _
lemma mergeNil' (p : ℝ) : p+0 = p := add_zero _

lemma mergeL (a p q r : ℝ) (h : p+q = r) : join a p + q = join a r := by
  rw [join, join, add_assoc, h]

lemma mergeR (a p q r : ℝ) (h : p+q = r) : p + join a q = join a r := by
  rw [join, join, add_left_comm, h]

lemma mergeBoth (k : Knob) (c c' : ℤ) (d : ℕ) (m p q r : ℝ) (h : p+q = r) :
    join (wt k c d m) p + join (wt k c' d m) q =
      join (wt k (c+c') d m) r := by
  unfold join wt
  rw [← h, add_add_add_comm, Int.cast_add, add_mul, add_mul]


lemma mergeCancel (k : Knob) (c : ℤ) (d : ℕ) (m p q r : ℝ) (h : p+q = r) :
    join (wt k c d m) p + join (wt k (-c) d m) q = r := by
  rw [mergeBoth _ _ _ _ _ _ _ _ h, add_neg_cancel, join, wt, Int.cast_zero,
    zero_mul, zero_mul, zero_add]

lemma negNil : -(0:ℝ) = 0 := neg_zero

lemma negStep (k : Knob) (c : ℤ) (d : ℕ) (m p q : ℝ) (h : -p = q) :
    -join (wt k c d m) p = join (wt k (-c) d m) q := by
  unfold join wt
  rw [← h, neg_add, Int.cast_neg, neg_mul, neg_mul]

lemma facNil (m : ℝ) : 1*m = m := one_mul _
lemma facNil' (m : ℝ) : m*1 = m := mul_one _

lemma facL (x : ℝ) (i : ℕ) (m n t : ℝ) (h : m*n = t) :
    fac x i m * n = fac x i t := by rw [fac, fac, mul_assoc, h]

lemma facR (x : ℝ) (i : ℕ) (m n t : ℝ) (h : m*n = t) :
    m * fac x i n = fac x i t := by rw [fac, fac, mul_left_comm, h]

lemma facBoth (x : ℝ) (i j : ℕ) (m n t : ℝ) (h : m*n = t) :
    fac x i m * fac x j n = fac x (i+j) t := by
  unfold fac; rw [mul_mul_mul_comm, h, pow_add]

lemma mulNil (p : ℝ) : 0*p = 0 := zero_mul _
lemma mulNil' (p : ℝ) : p*0 = 0 := mul_zero _

lemma mulTerm (k : Knob) (a b : ℤ) (d e : ℕ) (m n t p r : ℝ)
    (h : m*n = t) (g : wt k a d m * p = r) :
    wt k a d m * join (wt k b e n) p = join (wt k (a*b) (d+e) t) r := by
  rw [join, join, mul_add, g]
  unfold wt
  rw [mul_mul_mul_comm, h, Int.cast_mul, pow_add,
    mul_mul_mul_comm (a:ℝ) _ (b:ℝ)]

lemma mulStep (a p q t s r : ℝ)
    (h : a*q=t) (g : p*q=s) (l : t+s=r) : join a p * q = r := by
  rw [join, add_mul, h, g, l]

lemma mulSingle (a q t : ℝ) (h : a*q=t) : join a 0 * q = t := by
  rw [join, add_zero, h]

def single (k : Knob) (c : ℤ) := join (wt k c 0 1) 0

lemma single_eq (k : Knob) (c : ℤ) : single k c = (c:ℝ) := by
  simp [single, join, wt]

lemma mulOne (k : Knob) (p : ℝ) : single k 1 * p = p := by
  rw [single_eq, Int.cast_one, one_mul]

lemma mulOne' (k : Knob) (p : ℝ) : p * single k 1 = p := by
  rw [single_eq, Int.cast_one, mul_one]

end P
end
end

open Lean
public meta section

structure Var where
  id : Nat
  e : Expr
  deriving Inhabited

/-- Powers, positive exponents, ascending variable number. -/
inductive Mon
  | unit
  | fac (x : Var) (n : Nat) (tail : Mon) (e : Expr)
  deriving Inhabited

structure Term where
  k : Expr
  c : Int
  d : Nat
  m : Mon
  e : Expr
  deriving Inhabited

inductive Poly
  | zero
  | term (t : Term) (tail : Poly) (e : Expr)
  deriving Inhabited

namespace Mon

def e : Mon → Expr
  | .unit => oneR
  | .fac _ _ _ v => v

def cons (x : Var) (n : Nat) (m : Mon) : Mon :=
  .fac x n m (call ``P.fac #[x.e,natE n,m.e])

def cmp : Mon → Mon → Ordering
  | .unit, .unit => .eq
  | .unit, _ => .lt
  | _, .unit => .gt
  | .fac x i m _, .fac y j n _ =>
    (compare y.id x.id).then <| (compare i j).then <| cmp m n

/-- Return product and proof of `m.e * n.e = product.e`. -/
partial def mul (m n : Mon) : Mon × Expr :=
  match m,n with
  | .unit, _ => (n, call ``P.facNil #[n.e])
  | _, .unit => (m, call ``P.facNil' #[m.e])
  | .fac x i a _, .fac y j b _ =>
    match compare x.id y.id with
    | .lt =>
      let (t,h) := mul a n
      (cons x i t, call ``P.facL #[x.e,natE i,a.e,n.e,t.e,h])
    | .gt =>
      let (t,h) := mul m b
      (cons y j t, call ``P.facR #[y.e,natE j,m.e,b.e,t.e,h])
    | .eq =>
      let (t,h) := mul a b
      (cons x (i+j) t, call ``P.facBoth #[x.e,natE i,natE j,a.e,b.e,t.e,h])

def reasonable : Mon → Nat → Bool
  | .unit, _ => true
  | .fac .., 0 => false
  | .fac _ i t _, n+1 => i.log2 < 8192 && reasonable t n

end Mon

def term (k : Expr) (c : Int) (d : Nat) (m : Mon) : Term :=
  ⟨k,c,d,m,call ``P.wt #[k,intE c,natE d,m.e]⟩

def Term.keyCmp (x y : Term) :=
  (compare x.d y.d).then <| x.m.cmp y.m

def Term.reasonable (t : Term) :=
  t.c.natAbs.log2 < 8192 && t.d.log2 < 8192 && t.m.reasonable 64

namespace Poly

def e : Poly → Expr
  | .zero => zeroR
  | .term _ _ x => x

def cons (t : Term) (p : Poly) : Poly := .term t p (addE t.e p.e)
where addE x y := call ``P.join #[x,y]

def single (k : Expr) (c : Int) (d : Nat := 0) (m : Mon := .unit) : Poly :=
  cons (Races.term k c d m) .zero

def one (k : Expr) := single k 1

def isOne : Poly → Bool
  | .term ⟨_, c, d, .unit, _⟩ .zero _ => c == 1 && d == 0
  | _ => false

def isZero : Poly → Bool
  | .zero => true
  | _ => false

def size : Poly → Nat
  | .zero => 0
  | .term _ p _ => 1 + p.size


def terms : Poly → List Term
  | .zero => []
  | .term t p _ => t :: p.terms

def reasonable (p : Poly) := p.size ≤ 64 && p.terms.all Term.reasonable

def neg : Poly → Poly × Expr
  | .zero => (.zero, mkConst ``P.negNil)
  | .term s p _ =>
    let (q,h) := neg p
    (cons (Races.term s.k (-s.c) s.d s.m) q, call ``P.negStep
      #[s.k,intE s.c,natE s.d,s.m.e,p.e,q.e,h])

partial def add (x y : Poly) : Poly × Expr :=
  match x,y with
  | .zero, _ => (y, call ``P.mergeNil #[y.e])
  | _, .zero => (x, call ``P.mergeNil' #[x.e])
  | .term s p _, .term t q _ =>
    match s.keyCmp t with
    | .gt =>
      let (r,h) := add p y
      (cons s r, call ``P.mergeL #[s.e,p.e,y.e,r.e,h])
    | .lt =>
      let (r,h) := add x q
      (cons t r, call ``P.mergeR #[t.e,x.e,q.e,r.e,h])
    | .eq =>
      let (r,h) := add p q
      let c := s.c+t.c
      if c == 0 then
        (r, call ``P.mergeCancel #[s.k,intE s.c,natE s.d,s.m.e,p.e,q.e,r.e,h])
      else
        (cons (Races.term s.k c s.d s.m) r,
          call ``P.mergeBoth #[s.k,intE s.c,intE t.c,natE s.d,s.m.e,p.e,q.e,r.e,h])


def mulTerm (s : Term) : Poly → Poly × Expr
  | .zero => (.zero, call ``P.mulNil' #[s.e])
  | .term t p _ =>
    let (r,h) := mulTerm s p
    let (m,g) := s.m.mul t.m
    (cons (Races.term s.k (s.c*t.c) (s.d+t.d) m) r, call ``P.mulTerm
      #[s.k,intE s.c,intE t.c,natE s.d,natE t.d,s.m.e,t.m.e,m.e,p.e,r.e,g,h])

def mul (x y : Poly) : Poly × Expr :=
  match x with
  | .zero => (.zero, call ``P.mulNil #[y.e])
  | .term s p _ =>
    if y.isZero then (.zero, call ``P.mulNil' #[x.e])
    else if x.isOne then (y, call ``P.mulOne #[s.k,y.e])
    else if y.isOne then (x, call ``P.mulOne' #[s.k,x.e])
    else
      let (t,h) := mulTerm s y
      if p.isZero then (t, call ``P.mulSingle #[s.e,y.e,t.e,h])
      else
        let (u,g) := mul p y
        let (r,a) := t.add u
        (r, call ``P.mulStep #[s.e,p.e,y.e,t.e,u.e,r.e,h,g,a])

def mul? (x y : Poly) : Option (Poly × Expr) := do
  guard (x.size * y.size ≤ 64)
  let (r,h) := x.mul y
  guard r.reasonable
  return (r,h)

end Poly
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
