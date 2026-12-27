module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Charge

/-!
Proof templates and basic operations on normalized fractions.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

@[expose] public section
noncomputable section
namespace P

def Frac (x p q : ℝ) := 0 < q ∧ x*q = p

lemma plain (k : Knob) (x p : ℝ) (h : x=p) : Frac x p (single k 1) := by
  rw [single_eq, Int.cast_one]
  exact ⟨zero_lt_one, (mul_one _).trans h⟩

lemma atom (k : Knob) (x : ℝ) :
    Frac x (join (wt k 1 0 (fac x 1 1)) 0) (single k 1) :=
  plain _ _ _ (by simp [join, wt, fac])

lemma knob (k : Knob) :
    Frac k.u (join (wt k 1 1 1) 0) (single k 1) :=
  plain _ _ _ (by simp [join, wt])

lemma number (k : Knob) (n : ℕ) (x : ℝ) (h : x = (n:ℝ)) :
    Frac x (single k n) (single k 1) :=
  plain _ _ _ (by simp [h, single_eq])

lemma numZero (k : Knob) (x : ℝ) (h : x = ((0:ℕ):ℝ)) : Frac x 0 (single k 1) :=
  plain _ _ _ (h.trans Nat.cast_zero)

lemma via (x y p q : ℝ) (e : x=y) (h : Frac y p q) : Frac x p q := e ▸ h

lemma zero_eq (x q : ℝ) (h : Frac x 0 q) : x = 0 :=
  (mul_eq_zero.mp h.2).resolve_right h.1.ne'

lemma reduceZero (k : Knob) (x q : ℝ) (h : Frac x 0 q) : Frac x 0 (single k 1) :=
  plain _ _ _ (zero_eq _ _ h)


lemma sciTrue (k : Knob) (m d : ℕ) :
    Frac (OfScientific.ofScientific m true d) (single k m)
      (single k (10^d : ℕ)) := by
  rw [single_eq, single_eq, NNRatCast.ofScientific_eq_ite,
    _root_.ite_eq_left rfl, NNRat.cast_divNat]
  push_cast
  exact ⟨by positivity, div_mul_cancel₀ _ (by positivity)⟩

lemma sciFalse (k : Knob) (m d : ℕ) :
    Frac (OfScientific.ofScientific m false d) (single k (m*10^d : ℕ))
      (single k 1) := by
  apply plain
  rw [single_eq, NNRatCast.ofScientific_eq_ite, _root_.ite_eq_right Bool.false_ne_true]
  push_cast
  rfl

lemma sciZero (k : Knob) (b : Bool) (d : ℕ) :
    Frac (OfScientific.ofScientific 0 b d) 0 (single k 1) := by
  apply plain
  cases b <;> simp [NNRatCast.ofScientific_eq_ite, NNRat.cast_divNat]


lemma neg (x p q t : ℝ) (h : Frac x p q) (e : -p=t) :
    Frac (-x) t q :=
  ⟨h.1, by rw [neg_mul, h.2, e]⟩

lemma addSame (x p q y r t : ℝ)
    (h : Frac x p q) (g : Frac y r q) (e : p+r=t) :
    Frac (x+y) t q :=
  ⟨h.1, by rw [add_mul, h.2, g.2, e]⟩

lemma add (x p q y r s u v w t : ℝ)
    (h : Frac x p q) (g : Frac y r s)
    (a : p*s=u) (b : r*q=v) (c : q*s=w) (d : u+v=t) :
    Frac (x+y) t w := by
  rw [← c]
  refine ⟨mul_pos h.1 g.1, ?_⟩
  rw [add_mul, ← mul_assoc, h.2, a, mul_comm q s, ← mul_assoc, g.2, b, d]

lemma mul (x p q y r s t u : ℝ)
    (h : Frac x p q) (g : Frac y r s)
    (a : p*r=t) (b : q*s=u) :
    Frac (x*y) t u := by
  rw [← b]
  refine ⟨mul_pos h.1 g.1, ?_⟩
  rw [mul_mul_mul_comm, h.2, g.2, a]


lemma addZero (x q y : ℝ) (h : Frac x 0 q) : x+y = y := by
  rw [zero_eq _ _ h, zero_add]
lemma addZero' (x q y : ℝ) (h : Frac x 0 q) : y+x = y := by
  rw [zero_eq _ _ h, add_zero]

lemma mulZero (x q y : ℝ) (h : Frac x 0 q) : Frac (x*y) 0 q :=
  ⟨h.1, by rw [zero_eq _ _ h, zero_mul, zero_mul]⟩
lemma mulZero' (x q y : ℝ) (h : Frac x 0 q) : Frac (y*x) 0 q := by
  rw [mul_comm]
  exact mulZero _ _ _ h

lemma sub (x y : ℝ) : x-y = x + -y := sub_eq_add_neg _ _
lemma div (x y : ℝ) : x/y = x * y⁻¹ := div_eq_mul_inv _ _

lemma powZero (k : Knob) (x : ℝ) :
    Frac (x^0) (single k 1) (single k 1) :=
  plain _ _ _ (by rw [single_eq, Int.cast_one, pow_zero])

lemma powOne (x : ℝ) : x^1 = x := pow_one _
lemma powEven (x : ℝ) (n : ℕ) : x^(n+n) = x^n * x^n := pow_add ..
lemma powOdd (x : ℝ) (n : ℕ) : x^(n+n+1) = x^n * x^n * x := by
  rw [pow_succ, pow_add]

lemma zpowNat (x : ℝ) (n : ℕ) : x^(n:ℤ) = x^n := zpow_natCast ..
lemma zpowNeg (x : ℝ) (i : ℤ) : x^(-i) = (x^i)⁻¹ := zpow_neg ..


lemma posNum (x p q : ℝ) (h : Frac x p q) (hx : 0 < x) : 0 < p := by
  rw [← h.2]
  exact mul_pos hx h.1

lemma invPos (x p q : ℝ) (h : Frac x p q) (hp : 0 < p) : Frac x⁻¹ q p := by
  have hx : x ≠ 0 := left_ne_zero_of_mul (h.2.symm ▸ hp.ne')
  exact ⟨hp, by rw [← h.2, inv_mul_cancel_left₀ hx]⟩

lemma invNeg (x p q r s : ℝ) (h : Frac x p q)
    (a : -p=r) (b : -q=s) (hp : 0 < r) : Frac x⁻¹ s r := by
  have f := invPos _ _ _ (neg _ _ _ _ h a) hp
  exact ⟨hp, by rw [← b, ← f.2, inv_neg, neg_mul, neg_neg]⟩

lemma invZero (x q : ℝ) (h : Frac x 0 q) : Frac x⁻¹ 0 q :=
  ⟨h.1, by rw [zero_eq _ _ h, inv_zero, zero_mul]⟩

end P
end
end


open Lean
public meta section

/-- Normalization certificate. Invariant: `pf : P.Frac x p.e q.e`;
formal zero normally represented with denominator one. -/
structure Frac where
  x : Expr
  p : Poly
  q : Poly
  pf : Expr
  deriving Inhabited

namespace Frac

def atom (k : Expr) (v : Var) : Frac :=
  ⟨v.e, Poly.single k 1 0 (.cons v 1 .unit), Poly.one k, call ``P.atom #[k,v.e]⟩

def knob (k : Expr) : Frac :=
  ⟨castN (call ``Knob.u #[k]), Poly.single k 1 1, Poly.one k, call ``P.knob #[k]⟩

/-- Real (including cast) literal or scientific notation. -/
def literal? (k x : Expr) : Option Frac := do
  let q := Poly.one k
  if let some (n,h) := litReal? x then
    if n == 0 then return ⟨x,.zero,q,call ``P.numZero #[k,x,h]⟩
    guard (n.log2 < 8192)
    return ⟨x,Poly.single k n,q,call ``P.number #[k,natE n,x,h]⟩
  guard (x.isAppOfArity ``OfScientific.ofScientific 5)
  let a := x.getArg! 2
  let sign := x.getArg! 3
  let e := x.getArg! 4
  let m ← lit? a
  if m == 0 then return ⟨x,.zero,q,call ``P.sciZero #[k,sign,e]⟩
  let d ← lit? e
  guard (m.log2 + d * 4 < 8192)
  let t := 10^d
  if sign.isConstOf ``Bool.true then
    return ⟨x,Poly.single k m,Poly.single k t,call ``P.sciTrue #[k,a,e]⟩
  guard (sign.isConstOf ``Bool.false)
  return ⟨x,Poly.single k (m*t),q,call ``P.sciFalse #[k,a,e]⟩

def args (a : Frac) := #[a.x,a.p.e,a.q.e]

def via (x h : Expr) (a : Frac) : Frac :=
  ⟨x,a.p,a.q,call ``P.via #[x,a.x,a.p.e,a.q.e,h,a.pf]⟩

def reduced (k : Expr) (a : Frac) : Frac :=
  if a.p.isZero && !a.q.isOne then
    ⟨a.x,.zero,Poly.one k,call ``P.reduceZero #[k,a.x,a.q.e,a.pf]⟩
  else a

def neg (a : Frac) : Frac :=
  let (p,h) := a.p.neg
  ⟨negR a.x,p,a.q,call ``P.neg (a.args ++ #[p.e,a.pf,h])⟩

def add? (k : Expr) (a b : Frac) : Option Frac := do
  let x := addR a.x b.x
  if a.p.isZero then
    return b.via x (call ``P.addZero #[a.x,a.q.e,b.x,a.pf])
  if b.p.isZero then
    return a.via x (call ``P.addZero' #[b.x,b.q.e,a.x,b.pf])
  if a.q.e == b.q.e then
    let (p,h) := a.p.add b.p
    guard p.reasonable
    return reduced k ⟨x,p,a.q,
      call ``P.addSame (a.args ++ #[b.x,b.p.e,p.e,a.pf,b.pf,h])⟩
  let (u,r) ← a.p.mul? b.q
  let (v,s) ← b.p.mul? a.q
  let (q,t) ← a.q.mul? b.q
  let (p,h) := u.add v
  guard p.reasonable
  return reduced k ⟨x,p,q,
    call ``P.add (a.args ++ b.args ++ #[u.e,v.e,q.e,p.e,a.pf,b.pf,r,s,t,h])⟩

def sub? (k : Expr) (a b : Frac) : Option Frac := do
  let f ← a.add? k b.neg
  return f.via (subR a.x b.x) (call ``P.sub #[a.x,b.x])

def mul? (a b : Frac) : Option Frac := do
  let x := mulR a.x b.x
  if a.p.isZero then
    return ⟨x,.zero,a.q,call ``P.mulZero #[a.x,a.q.e,b.x,a.pf]⟩
  if b.p.isZero then
    return ⟨x,.zero,b.q,call ``P.mulZero' #[b.x,b.q.e,a.x,b.pf]⟩
  let (p,h) ← a.p.mul? b.p
  let (q,g) ← a.q.mul? b.q
  return ⟨x,p,q,call ``P.mul (a.args ++ b.args ++ #[p.e,q.e,a.pf,b.pf,h,g])⟩


partial def pow? (k : Expr) (a : Frac) (n : Nat) : Option Frac := do
  guard (n.log2 < 32)
  let x := powRN a.x (natE n)
  if n == 0 then
    let d := Poly.one k
    return ⟨x,d,d,call ``P.powZero #[k,a.x]⟩
  if n == 1 then return a.via x (call ``P.powOne #[a.x])
  let m := n/2
  let b ← pow? k a m
  let c ← b.mul? b
  if n % 2 == 0 then return c.via x (call ``P.powEven #[a.x,natE m])
  let d ← c.mul? a
  return d.via x (call ``P.powOdd #[a.x,natE m])

end Frac
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
