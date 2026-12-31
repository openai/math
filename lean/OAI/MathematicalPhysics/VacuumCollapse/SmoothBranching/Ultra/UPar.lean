module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Giant
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Data.Nat.Cast.Field

/-!
# Parameter arithmetic tactic

`upar` supports arithmetic in parameters separated in the ultrapower
(the `giant` family), or even at ordinary real values given a
`TowerValid` hypothesis. It handles strict and weak linear inequalities
with coefficients rational functions in the parameters.

Like `rarith` we make certificate generation/verification reasonably
fast using Horner form (here sparse), specialized lemmas with explicit
parameters, and ordinary expressions of type ℝ for intermediate terms.
We do linear arithmetic by Fourier-Motzkin treating opaque monomials
as variables, with signs of coefficients certified using tower domination.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

set_option autoImplicit false

open RealArith hiding H

local notation "Z" => Code.val ⟨0,0,0⟩
local notation "O" => Code.val ⟨1,0,0⟩

@[expose] public section
noncomputable section

/-! ## Sparse Horner certificates -/

def H (x : ℝ) (k : Nat) (p q : ℝ) : ℝ := x^k * p + q

lemma refl (a : ℝ) : a = a := rfl
lemma trans (a b c : ℝ) : a = b → b = c → a = c := Eq.trans

lemma drop (x : ℝ) (k : Nat) (q : ℝ) : H x k Z q = q := by
  rw [H, ← zero, mul_zero, zero_add]

lemma compress (x : ℝ) (i j : Nat) (p q : ℝ) :
    H x i (H x j p Z) q = H x (i+j) p q := by
  unfold H
  rw [← zero, add_zero, pow_add, mul_assoc]

lemma variableH (x : ℝ) : x = H x 1 O Z := by
  rw [← one, ← zero, H, pow_one, mul_one, add_zero]

lemma negH (x : ℝ) (i : Nat) (p q p' q' : ℝ) (hp : -p = p') (hq : -q = q') :
    -H x i p q = H x i p' q' := by
  rw [← hp, ← hq, H, H, mul_neg, neg_add]

lemma addSwap (a b c : ℝ) (h : b + a = c) : a + b = c := (add_comm _ _).trans h

lemma addFirst (x : ℝ) (i : Nat) (p q b r : ℝ) (h : q + b = r) :
    H x i p q + b = H x i p r := by
  rw [← h, H, H, add_assoc]

lemma addSame (x : ℝ) (i : Nat) (p q r s a b c : ℝ)
    (ha : p + r = a) (hb : q + s = b) (hc : H x i a b = c) :
    H x i p q + H x i r s = c := by
  rw [← hc, ← ha, ← hb, H, H, H, mul_add, add_add_add_comm]

lemma addGap (x : ℝ) (i j : Nat) (p q r s c : ℝ)
    (h : H x i p q + H x i (H x j r Z) s = c) :
    H x i p q + H x (i+j) r s = c := by
  rw [compress] at h
  exact h

lemma mulSwap (a b c : ℝ) (h : b * a = c) : a * b = c := (mul_comm _ _).trans h

lemma mulFirst (x : ℝ) (i : Nat) (p q b r s t : ℝ)
    (hr : p * b = r) (hs : q * b = s) (ht : H x i r s = t) :
    H x i p q * b = t := by
  rw [← ht, ← hr, ← hs, H, H, add_mul, mul_assoc]

lemma mulBoth (x : ℝ) (i : Nat) (p q b r s t u : ℝ)
    (hr : p * b = r) (hs : q * b = s) (ht : H x i r Z = t) (hu : t + s = u) :
    H x i p q * b = u := by
  rw [← hu, ← ht, ← hr, ← hs, H, H, ← zero, add_zero, add_mul, mul_assoc]

/-! ## Signs of pure polynomials

For H(x,k,p,q), dominated by its first part, so inherits sign of p
and is non-small. To check domination, q is in the pool on the tail
and p is either constant in this pool or already non-small.
-/

abbrev Sign : Bool → ℝ → Prop
  | true => (0 < ·)
  | false => (· < 0)

lemma Sign.ne (s : Bool) (p : ℝ) : Sign s p → p ≠ 0 := by
  cases s
  · exact fun h => ne_of_lt h
  · exact fun h => ne_of_gt h

lemma Sign.negCoeff (c : Code) (h : Nat.ble (c.p+1) c.n = true) : Sign false c.val :=
  lt_of_not_ge (Good.bad false c h)

open Tower

abbrev Big (s : Bool) (p : ℝ) := Sign s p ∧ 1 ≤ |p|

abbrev Ready (xs : List ℝ) (s : Bool) (p : ℝ) :=
  Sign s p ∧ (p ∈ pool xs fuel ∨ 1 ≤ |p|)

lemma Ready.big (xs : List ℝ) (s : Bool) (p : ℝ) (h : Big s p) :
    Ready xs s p := ⟨h.1, .inr h.2⟩

lemma Ready.small (xs : List ℝ) (s : Bool) (p : ℝ) (h : Sign s p)
    (hm : p ∈ pool xs fuel) : Ready xs s p := ⟨h, .inl hm⟩

lemma bigH (s : Bool) (xs : List ℝ) (x : ℝ) (k' : Nat) (p q : ℝ)
    (hx : threshold xs < x) (hp : Ready xs s p) (hq : q ∈ pool xs fuel) :
    Big s (H x (k'+1) p q) := by
  have h := domination hx (Nat.succ_ne_zero k') (Sign.ne _ _ hp.1) hp.2 hq
  unfold H
  cases s
  · rw [abs_of_neg hp.1, mul_neg] at h
    have h' : x ^ (k'+1) * p + q < -1 := by rarith [h, le_abs_self q]
    exact ⟨h'.trans (neg_neg_of_pos zero_lt_one), (le_neg_of_le_neg h'.le).trans (neg_le_abs _)⟩
  · rw [abs_of_pos hp.1] at h
    have h' : 1 < x ^ (k'+1) * p + q := by rarith [h, neg_le_abs q]
    exact ⟨zero_lt_one.trans h', h'.le.trans (le_abs_self _)⟩

lemma poolCoeff (xs : List ℝ) (n : Nat) (c : Code)
    (ha : Nat.ble c.p cap = true) (hb : Nat.ble c.n cap = true)
    (hc : Nat.ble c.d cap = true) : c.val ∈ pool xs n :=
  pool_coeff xs _ _ _ (Nat.le_of_ble_eq_true ha) (Nat.le_of_ble_eq_true hb)
    (Nat.le_of_ble_eq_true hc) _

lemma poolH (xs : List ℝ) (n : Nat) (x : ℝ) (k : Nat) (p q : ℝ)
    (hx : x ∈ xs) (hk : Nat.ble k cap = true)
    (hp : p ∈ pool xs n) (hq : q ∈ pool xs n) :
    H x k p q ∈ pool xs (n+1) :=
  pool_node xs x k p q n hx (Nat.le_of_ble_eq_true hk) hp hq

lemma first (x : ℝ) (xs : List ℝ) : x ∈ x :: xs := List.Mem.head _

lemma later (x y : ℝ) (xs : List ℝ) : x ∈ xs → x ∈ y :: xs := List.Mem.tail _

end
end

/-! ## Polynomial normalizer -/
meta section
open Lean Meta

def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args
def truth := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
def nat := mkRawNatLit

inductive Key where
  | level (n : Nat)
  | atom (n : Nat)
  deriving Ord, BEq, Hashable, Inhabited

structure Var where
  key : Key
  x : Expr
  deriving Inhabited

/-- Horner form, greatest key at root. In `node x k p q`:
* k>0
* p ≠ 0 and has nonzero constant term in x
* q has no x
-/
inductive Poly where
  | coeff (value : Rat) (expr : Expr)
  | node (v : Var) (k : Nat) (p q : Poly) (expr : Expr)
  deriving Inhabited

structure Res where
  nf : Poly
  pf : Expr
  deriving Inhabited

def coeff (c : Rat) : Poly :=
  let code := app ``Code.mk #[nat c.num.toNat, nat (-c.num).toNat, nat (c.den - 1)]
  .coeff c (app ``Code.val #[code])

def cap : Nat := 2 ^ 4096

def checkCap (n : Nat) : CoreM Unit :=
  unless n ≤ cap do throwError "upar: coefficient or exponent too large"

def mkCoeff (c : Rat) : CoreM Poly := do
  checkCap c.num.natAbs
  checkCap c.den
  return coeff c

def ZP := coeff 0
def OP := coeff 1

def Poly.e : Poly → Expr
  | .coeff _ e | .node _ _ _ _ e => e

def Poly.is (a : Poly) (c : Rat) : Bool := match a with
  | .coeff d _ => c == d
  | _ => false

def Poly.pure : Poly → Bool
  | .node { key := .atom _, .. } .. => false
  | _ => true

def Poly.rank : Poly → Option Key
  | .node v .. => some v.key
  | _ => none

def node (v : Var) (k : Nat) (p q : Poly) : Poly :=
  .node v k p q (app ``H #[v.x, nat k, p.e, q.e])

def reflRes (a : Poly) : Res := ⟨a, app ``refl #[a.e]⟩

def mkH (v : Var) (k : Nat) (p q : Poly) : Res :=
  if p.is 0 then ⟨q, app ``drop #[v.x, nat k, q.e]⟩
  else if let .node w j r s _ := p then
    if v.key == w.key && s.is 0 then
      ⟨node v (k+j) r q, app ``compress #[v.x, nat k, nat j, r.e, q.e]⟩
    else reflRes (node v k p q)
  else reflRes (node v k p q)

/-- Multiset of denominator factors, storing multiplicities. -/
abbrev Factors := Array (Poly × Nat)

/-- Normalization result; certificate `x * d = p`.
Denominator `d` pure monic; product of `factors`. -/
structure RatRes where
  x : Expr
  p : Poly
  d : Poly
  factors : Factors
  pf : Expr
  deriving Inhabited

abbrev Map := _root_.Std.HashMap

/-- All arithmetic proof construction is *pointwise*: even for an
eventuality, we're working at a `UIdx`. Hypotheses and sign facts can be
represented by temporary fvars in the proof terms; we'll abstract the
hypotheses and resolve the signs before returning. Such fvars occur
**only in proof fields**; in particular they're not in the local context,
and those terms aren't passed to the typechecker until abstracted. -/
structure State where
  negCache : Map Expr Res := ∅
  addCache : Map (Expr × Expr) Res := ∅
  mulCache : Map (Expr × Expr) Res := ∅
  realCache : Map Expr RatRes := ∅
  natCache : Map Expr RatRes := ∅
  -- Sign requests, cache by Expr.
  signs : Array (Expr × Poly) := #[]
  signCache : Map Expr Expr := ∅
  -- Keys.
  levels : Array Nat := #[]
  atoms : Array Expr := #[]
  -- Extra hypotheses obtained while parsing.
  extras : Array Expr := #[]
  -- Eventuality requests (e.g. hypotheses or exact Nat divisions).
  -- (temporary fvar, pointwise prop, Ev proof)
  requests : Array (Expr × Expr × Expr) := #[]

inductive Mode where
  | ordinary (tower : Array Expr)
  | ev (idx : Expr)
  deriving Inhabited

abbrev M := ReaderT Mode (StateRefT State MetaM)

def temp : MetaM Expr := return .fvar (← mkFreshFVarId)

def tick : M Unit := checkSystem "upar"

partial def negP (a : Poly) : M Res := withIncRecDepth do
  tick
  if a.is 0 then return ⟨ZP, mkConst ``neg_z⟩
  if let some r := (← get).negCache[a.e]? then return r
  let r ← match a with
    | .coeff c e => pure (⟨coeff (-c), app ``Code.neg e.appArg!.getAppArgs⟩ : Res)
    | .node v i p q _ =>
      let ⟨u, h⟩ ← negP p
      let ⟨t, g⟩ ← negP q
      pure ⟨node v i u t, app ``negH #[v.x, nat i, p.e, q.e, u.e, t.e, h, g]⟩
  modify fun s => { s with negCache := s.negCache.insert a.e r }
  return r

partial def addP (a b : Poly) : M Res := withIncRecDepth do
  tick
  if a.is 0 then return ⟨b, app ``add_lz #[b.e]⟩
  if b.is 0 then return ⟨a, app ``add_rz #[a.e]⟩
  if let some r := (← get).addCache[(a.e,b.e)]? then return r
  let r ← go
  modify fun s => { s with addCache := s.addCache.insert (a.e,b.e) r }
  return r
where
  swap : M Res := do
    let ⟨c, h⟩ ← addP b a
    return ⟨c, app ``addSwap #[a.e, b.e, c.e, h]⟩
  go : M Res := do
    if compare a.rank b.rank == .lt then return ← swap
    match a with
    | .coeff c e =>
      let .coeff d f := b | throwError "expected coefficient"
      let r ← mkCoeff (c+d)
      return ⟨r, app ``Code.add #[e.appArg!, f.appArg!, r.e.appArg!, truth]⟩
    | .node v i p q _ =>
      if a.rank != b.rank then
        let ⟨r, h⟩ ← addP q b
        return ⟨node v i p r, app ``addFirst #[v.x, nat i, p.e, q.e, b.e, r.e, h]⟩
      let .node _ j r s _ := b | throwError "expected node"
      if j < i then return ← swap
      if i < j then
        -- Expose smaller power, invoke equal-exponent case (it only
        -- needs normalized children, not normalized outer nodes).
        let ⟨c, h⟩ ← addP a (node v i (node v (j-i) r ZP) s)
        return ⟨c, app ``addGap #[v.x, nat i, nat (j-i), p.e, q.e, r.e, s.e, c.e, h]⟩
      let ⟨u, hu⟩ ← addP p r
      let ⟨t, ht⟩ ← addP q s
      let ⟨c, hc⟩ := mkH v i u t
      return ⟨c, app ``addSame
        #[v.x, nat i, p.e, q.e, r.e, s.e, u.e, t.e, c.e, hu, ht, hc]⟩

partial def mulP (a b : Poly) : M Res := withIncRecDepth do
  tick
  if a.is 0 then return ⟨ZP, app ``mul_lz #[b.e]⟩
  if b.is 0 then return ⟨ZP, app ``mul_rz #[a.e]⟩
  if a.is 1 then return ⟨b, app ``mul_lo #[b.e]⟩
  if b.is 1 then return ⟨a, app ``mul_ro #[a.e]⟩
  if let some r := (← get).mulCache[(a.e,b.e)]? then return r
  let r ← go
  modify fun s => { s with mulCache := s.mulCache.insert (a.e,b.e) r }
  return r
where
  go : M Res := do
    if compare a.rank b.rank == .lt then
      let ⟨c, h⟩ ← mulP b a
      return ⟨c, app ``mulSwap #[a.e, b.e, c.e, h]⟩
    match a with
    | .coeff c e =>
      let .coeff d f := b | throwError "expected coefficient"
      let r ← mkCoeff (c*d)
      return ⟨r, app ``Code.mul #[e.appArg!, f.appArg!, r.e.appArg!, truth]⟩
    | .node v i p q _ =>
      let ⟨r, hr⟩ ← mulP p b
      let ⟨s, hs⟩ ← mulP q b
      if a.rank != b.rank || q.is 0 then
        let ⟨t, ht⟩ := mkH v i r s
        return ⟨t, app ``mulFirst #[v.x, nat i, p.e, q.e, b.e, r.e, s.e, t.e, hr, hs, ht]⟩
      let ⟨t, ht⟩ := mkH v i r ZP
      let ⟨u, hu⟩ ← addP t s
      return ⟨u, app ``mulBoth
        #[v.x, nat i, p.e, q.e, b.e, r.e, s.e, t.e, u.e, hr, hs, ht, hu]⟩

partial def powP (a : Poly) (n : Nat) : M Res := withIncRecDepth do
  tick
  if n == 0 then return ⟨OP, app ``pow_zero' #[a.e]⟩
  if n == 1 then return ⟨a, app ``pow_one' #[a.e]⟩
  let even := n%2 == 0
  let m := if even then n/2 else n-1
  let ⟨p, h⟩ ← powP a m
  let ⟨q, g⟩ ← mulP p (if even then p else a)
  return ⟨q, app (if even then ``pow_twice else ``RealArith.pow_succ')
    #[a.e, nat m, p.e, q.e, h, g]⟩

partial def Poly.lead : Poly → Rat
  | .coeff c _ => c
  | .node _ _ p _ _ => p.lead

def Poly.pos (p : Poly) : Bool := p.lead > 0

def coeffSign (pos : Bool) (p : Poly) :=
  app (if pos then ``Good.pos else ``Sign.negCoeff) #[p.e.appArg!, truth]

/-- Sign certificate (positive if `p.pos`, negative otherwise).
Nontrivial requests deferred. -/
def sign (p : Poly) : M Expr := do
  unless p.pure && !p.is 0 do throwError "expected pure nonzero polynomial"
  if p.rank.isNone then return coeffSign p.pos p
  if let some v := (← get).signCache[p.e]? then return v
  let v ← temp
  modify fun s => { s with signs := s.signs.push (v,p), signCache := s.signCache.insert p.e v }
  return v

end

/-! ## Rational function certificates -/
@[expose] public section
abbrev Den (x p d : ℝ) := x*d = p

namespace Den

lemma base (x p : ℝ) (h : x = p) : Den x p O := by rw [Den, ← one, mul_one, h]

lemma rewrite (x y p d : ℝ) (h : x = y) (g : Den y p d) : Den x p d := h.symm ▸ g

lemma enlarge (x p d s p' d' : ℝ) (h : Den x p d)
    (hp : p*s = p') (hd : d*s = d') : Den x p' d' := by
  rw [Den, ← hp, ← hd, ← mul_assoc, h]

lemma neg (x p d q : ℝ) (h : Den x p d) (e : -p = q) : Den (-x) q d := by
  rw [Den, neg_mul, h, e]

lemma add (x y p q d r : ℝ) (h : Den x p d) (g : Den y q d) (e : p+q=r) :
    Den (x+y) r d := by
  rw [Den, add_mul, h, g, e]

lemma mul (x y p q d f r s : ℝ) (h : Den x p d) (g : Den y q f)
    (e : p*q=r) (u : d*f=s) : Den (x*y) r s := by
  rw [Den, ← u, mul_mul_mul_comm, h, g, e]

lemma pow (x : ℝ) (n : Nat) (p d q f : ℝ) (h : Den x p d)
    (e : p^n = q) (u : d^n = f) : Den (x^n) q f := by
  rw [Den, ← u, ← mul_pow, h, e]

lemma inv (x p d : ℝ) (s : Bool) (h : Den x p d) (hp : Sign s p) : Den x⁻¹ d p := by
  have hn := Sign.ne s p hp
  unfold Den at *
  rw [← h] at hn ⊢
  exact inv_mul_cancel_left₀ (left_ne_zero_of_mul hn) _

lemma invZero (x d : ℝ) (h : Den x Z d) (hd : 0 < d) : Den x⁻¹ Z O := by
  rw [Den, ← zero] at h
  rw [Den, ← zero, (mul_eq_zero.mp h).resolve_right hd.ne', inv_zero, zero_mul]

end Den
end

meta section
open Lean Meta

namespace Factors

def idx? (a : Factors) (p : Poly) := a.findIdx? fun t => t.1.e == p.e

def count (a : Factors) (p : Poly) :=
  ((a.find? fun t => t.1.e == p.e).map (·.2)).getD 0

def plus (a b : Factors) : Factors :=
  b.foldl (init := a) fun c (p,k) =>
    if let some i := idx? c p then c.modify i fun (q,n) => (q,n+k)
    else c.push (p,k)

def minus (a b : Factors) : Factors :=
  a.filterMap fun (p,k) =>
    let j := k - count b p
    if j == 0 then none else some (p,j)

def poly (fs : Factors) : M Poly :=
  fs.foldlM (init := OP) fun p (q,k) => do
    return (← mulP p (← powP q k).nf).nf

end Factors

def cast (a : Expr) := app ``Op.cast #[a]

namespace RatRes

def base (x : Expr) (p : Poly) (h : Expr) : RatRes :=
  ⟨x, p, OP, #[], app ``Den.base #[x,p.e,h]⟩

def ofVar (v : Var) : RatRes := base v.x (node v 1 OP ZP) (app ``variableH #[v.x])

def rewrite (a : RatRes) (x h : Expr) : RatRes :=
  { a with x, pf := app ``Den.rewrite #[x,a.x,a.p.e,a.d.e,h,a.pf] }

def enlarge (a : RatRes) (s : Poly) (fs : Factors) : M RatRes := do
  if s.is 1 then return { a with factors := fs }
  let ⟨p,h⟩ ← mulP a.p s
  let ⟨d,g⟩ ← mulP a.d s
  return ⟨a.x,p,d,fs,app ``Den.enlarge #[a.x,a.p.e,a.d.e,s.e,p.e,d.e,a.pf,h,g]⟩

def neg (a : RatRes) : M RatRes := do
  let ⟨p,h⟩ ← negP a.p
  return ⟨app ``Op.neg #[a.x], p,a.d,a.factors,app ``Den.neg #[a.x,a.p.e,a.d.e,p.e,a.pf,h]⟩

def add (a b : RatRes) : M RatRes := do
  let (a,b) ← if a.d.e == b.d.e then pure (a,b) else do
    let sa := b.factors.minus a.factors
    let sb := a.factors.minus b.factors
    let fs := a.factors.plus sa
    pure (← a.enlarge (← sa.poly) fs, ← b.enlarge (← sb.poly) fs)
  let ⟨p,h⟩ ← addP a.p b.p
  return ⟨app ``Op.add #[a.x,b.x], p,a.d,a.factors,
    app ``Den.add #[a.x,b.x,a.p.e,b.p.e,a.d.e,p.e,a.pf,b.pf,h]⟩

def mul (a b : RatRes) : M RatRes := do
  let ⟨p,h⟩ ← mulP a.p b.p
  let ⟨d,g⟩ ← mulP a.d b.d
  return ⟨app ``Op.mul #[a.x,b.x], p,d,a.factors.plus b.factors,
    app ``Den.mul #[a.x,b.x,a.p.e,b.p.e,a.d.e,b.d.e,p.e,d.e,a.pf,b.pf,h,g]⟩

def pow (a : RatRes) (n : Nat) : M RatRes := do
  let ⟨p,h⟩ ← powP a.p n
  let ⟨d,g⟩ ← powP a.d n
  return ⟨app ``Op.pow #[a.x,nat n], p,d,
    if n == 0 then #[] else a.factors.map fun (q,k) => (q,n*k),
    app ``Den.pow #[a.x,nat n,a.p.e,a.d.e,p.e,d.e,a.pf,h,g]⟩

end RatRes

def castApp (x : Expr) :=
  x.isAppOfArity ``Nat.cast 3 || x.isAppOfArity ``NatCast.natCast 3 ||
    x.isAppOfArity ``Op.cast 1

def atomEq (x y : Expr) : MetaM Bool := withReducibleAndInstances do
  if castApp x && castApp y then
    unless ← isDefEq x.appArg! y.appArg! do return false
  isDefEq x y

def atom (x : Expr) : M RatRes := do
  if let .ordinary tower ← read then
    for i in [:tower.size] do
      let y := tower[i]!
      if x == y || (← atomEq x y) then
        return .ofVar ⟨.level (tower.size - i), y⟩
  let atoms := (← get).atoms
  for i in [:atoms.size] do
    let y := atoms[i]!
    if x == y || (← atomEq x y) then return .ofVar ⟨.atom i, y⟩
  modify fun s => { s with atoms := s.atoms.push x }
  return .ofVar ⟨.atom atoms.size, x⟩

def RatRes.inv (a : RatRes) : M RatRes := do
  let x := app ``Op.inv #[a.x]
  unless a.p.pure do return ← atom x
  if a.p.is 0 then
    return ⟨x,ZP,OP,#[],app ``Den.invZero #[a.x,a.d.e,a.pf,← sign a.d]⟩
  let r : RatRes := ⟨x,a.d,a.p,#[],
    app ``Den.inv #[a.x,a.p.e,a.d.e,toExpr a.p.pos,a.pf,← sign a.p]⟩
  let t ← r.enlarge (← mkCoeff a.p.lead⁻¹) #[]
  return { t with factors := if t.d.is 1 then #[] else #[(t.d,1)] }

end

/-! ## Term parsing -/
@[expose] public section

namespace Read
noncomputable section

abbrev addN : Nat → Nat → Nat := (· + ·)
abbrev subN : Nat → Nat → Nat := (· - ·)
abbrev mulN : Nat → Nat → Nat := (· * ·)
abbrev divN : Nat → Nat → Nat := (· / ·)
abbrev powN : Nat → Nat → Nat := (· ^ ·)
abbrev sci : Nat → Bool → Nat → ℝ := OfScientific.ofScientific
abbrev floor : ℝ → Nat := Nat.floor
abbrev ceil : ℝ → Nat := Nat.ceil

lemma sub (a b : ℝ) : a - b = a + -b := sub_eq_add_neg _ _

lemma div (a b : ℝ) : a / b = a * b⁻¹ := div_eq_mul_inv _ _

lemma csucc (a : Nat) : (a.succ : ℝ) = a + 1 := Nat.cast_succ _

lemma cadd (a b : Nat) : ((a+b : Nat) : ℝ) = (a : ℝ) + b := Nat.cast_add _ _

lemma cmul (a b : Nat) : ((a*b : Nat) : ℝ) = (a : ℝ) * b := Nat.cast_mul _ _

lemma cpow (a b : Nat) : ((a^b : Nat) : ℝ) = (a : ℝ) ^ b := Nat.cast_pow _ _

lemma nonneg (a : Nat) : 0 ≤ (a : ℝ) := Nat.cast_nonneg _

lemma sciPos (a n : Nat) : sci a false n = ((a * 10^n : Nat) : ℝ) := by
  rw [sci, Lean.Grind.LawfulOfScientific.ofScientific_def]
  simp

lemma sciNeg (a n : Nat) : sci a true n = (a : ℝ) * (↑(10^n : Nat))⁻¹ := by
  rw [sci, Lean.Grind.LawfulOfScientific.ofScientific_def]
  simp only [ite_true, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]

lemma floor_bounds (x : ℝ) :
    x < ⌊x⌋₊ + (1 : ℝ) ∧ ((⌊x⌋₊ : ℝ) ≤ x ∨ ⌊x⌋₊ ≤ 0) := by
  refine ⟨Nat.lt_floor_add_one _, ?_⟩
  rcases le_total 0 x with h|h
  · exact .inl (Nat.floor_le h)
  · exact .inr (Nat.floor_of_nonpos h).le

lemma ceil_bounds (x : ℝ) :
    x ≤ (⌈x⌉₊ : ℝ) ∧ ((⌈x⌉₊ : ℝ) < x + 1 ∨ ⌈x⌉₊ ≤ 0) := by
  refine ⟨Nat.le_ceil _, ?_⟩
  rcases le_total 0 x with h|h
  · exact .inl (Nat.ceil_lt_add_one h)
  · exact .inr (Nat.ceil_le.mpr (by simpa using h))

lemma sub_bounds (a b : Nat) :
    a ≤ a-b + b ∧ (a-b + b ≤ a ∨ a-b ≤ 0) := by omega

lemma div_bounds (a b : Nat) :
    a/b*b ≤ a ∧ (a < a/b*b + b ∨ b ≤ 0) :=
  ⟨Nat.div_mul_le_self _ _, (lt_or_ge 0 b).imp_left Nat.lt_div_mul_add⟩

lemma stdGiant (k l : Nat)
    (h : Nat.ble 1 k = true) (g : Nat.ble k l = true) : Std l (giant k) :=
  (std_giant (Nat.le_of_ble_eq_true h)).mono (Nat.le_of_ble_eq_true g)

lemma exactDivision (l : Nat) (a : Hy Nat) (h : Std l a) :
    Ev (↑(giant (l+1) / a) = (giant (l+1) : ℝ) * (a:ℝ)⁻¹) := by
  have hs := h.map (max 1)
  filter_upwards [hs.dvd_giant (Nat.lt_succ_self _) (.of_forall (le_max_left 1 a))] with i hi
  rw [← div_eq_mul_inv]
  rcases Nat.eq_zero_or_pos a with ha|ha
  · simp [ha]
  · rw [max_eq_right ha] at hi
    exact Nat.cast_div_charZero hi

end
end Read
end
meta section
open Lean Meta

/-- Head reduction preserving arithmetic operations. For projections
of non-class data in Ev mode, allows reducing the major even when not tagged. -/
partial def head (proj : Bool) (e : Expr) : MetaM Expr := withIncRecDepth do
  checkSystem "upar"
  let e ← whnfCore e
  let some n := e.getAppFn.constName? | return e
  if uparDefAttr.hasTag (← getEnv) n || n == `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Turf.α || n == `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Turf.Splan then
    if let some r ← unfoldDefinition? e true then return ← head proj r
  if let some info ← getProjectionFnInfo? n then
    if proj && !info.fromClass && info.numParams < e.getAppNumArgs then
      if let some p ← unfoldDefinition? e true then
        if let some q ← withTransparency .default <| reduceProj? p.getAppFn then
          return ← head proj (p.updateFn q)
  return e

def literal? (e : Expr) : MetaM (Option Nat) := do
  let some n := e.rawNatLit? <|> e.nat? | return none
  if ← isDefEq e (nat n) then return some n else return none

/-- For level indices we allow computed numeral. -/
def level? (e : Expr) : MetaM (Option Nat) := withTransparency .default do
  if let some n ← literal? e then return some n
  literal? (← whnf e)

def giant? (idx e : Expr) : MetaM (Option Nat) := do
  unless e.isAppOfArity ``giant 2 && e.appArg!.consumeMData == idx do return none
  return (← level? e.appFn!.appArg!).filter (0 < ·)

def giantN (idx : Expr) (k : Nat) := app ``giant #[nat k, idx]

partial def std (idx : Expr) (k : Nat) (x : Expr) : MetaM Expr := withIncRecDepth do
  checkSystem "upar"
  let y ← head true x
  if !y.containsFVar idx.fvarId! then
    return ← mkAppOptM ``Std.const #[none,nat k,y]
  if let some l ← giant? idx y then
    if l > k then throwError "giant {l} too large"
    return app ``Read.stdGiant #[nat l, nat k, truth, truth]
  let .app f a := y | throwError "can't prove standardness of {x}"
  let hf ← std idx k f
  let ha ← std idx k a
  withTransparency .default <| mkAppM ``Std.app #[hf,ha]

def hy (idx x : Expr) :=
  Expr.lam `i (mkConst ``UIdx) (x.abstract #[idx]) .instImplicit

def request (point evProof : Expr) : M Expr := do
  let v ← temp
  modify fun s => { s with requests := s.requests.push (v,point,evProof) }
  return v

def exactDiv? (a b : Expr) : M (Option Expr) := do
  let .ev idx ← read | return none
  let some k ← giant? idx (← head true a) | return none
  let some h ← (observing? (std idx (k-1) b) : MetaM _) | return none
  let proof := app ``Read.exactDivision #[nat (k-1), hy idx b, h]
  let type ← inferType proof
  return some (← request (.app type.appArg! idx) proof)

def extra (h : Expr) : M Unit := modify fun s => { s with extras := s.extras.push h }

def zeroR := RatRes.base (mkConst ``Op.zero) ZP (mkConst ``zero)
def oneR := RatRes.base (mkConst ``Op.one) OP (mkConst ``one)

def castLit (n : Nat) : M RatRes := do
  return RatRes.base (cast (nat n)) (← mkCoeff n) (app ``Code.ofNat #[nat n])

partial def parseNat (x : Expr) : M RatRes := withIncRecDepth do
  tick
  let y ← head ((← read) matches .ev _) x
  let r ← if let some r := (← get).natCache[y]? then pure r else do
    let r ← go y
    modify fun s => { s with natCache := s.natCache.insert y r }
    pure r
  return { r with x := cast x }
where
  opaqueNat (y : Expr) : M RatRes := do
    let r ← atom (cast y)
    unless r.p.pure do extra (app ``Read.nonneg #[y])
    return r
  go (y : Expr) : M RatRes := do
    if let some n ← literal? y then return ← castLit n
    if y.isConstOf ``Nat.zero then return ← castLit 0
    if let .ev idx ← read then
      if let some k ← giant? idx y then
        modify fun s =>
          if s.levels.contains k then s else { s with levels := s.levels.push k }
        return .ofVar ⟨.level k, cast (giantN idx k)⟩
    let .app f b := y | return ← opaqueNat y
    if f.isConstOf ``Nat.succ then
      return (← (← parseNat b).add oneR).rewrite (cast y) (app ``Read.csucc #[b])
    let n := f.getAppFn.constName?.getD .anonymous
    if n == ``Nat.floor && (← isDefEq f (mkConst ``Read.floor)) then
      extra (app ``Read.floor_bounds #[b])
      return ← opaqueNat y
    if n == ``Nat.ceil && (← isDefEq f (mkConst ``Read.ceil)) then
      extra (app ``Read.ceil_bounds #[b])
      return ← opaqueNat y
    let .app g a := f | return ← opaqueNat y
    if (n == ``HAdd.hAdd || n == ``Add.add || n == ``Nat.add) &&
        (← isDefEq g (mkConst ``Read.addN)) then
      let r ← (← parseNat a).add (← parseNat b)
      return r.rewrite (cast y) (app ``Read.cadd #[a,b])
    if (n == ``HMul.hMul || n == ``Mul.mul || n == ``Nat.mul) &&
        (← isDefEq g (mkConst ``Read.mulN)) then
      let r ← (← parseNat a).mul (← parseNat b)
      return r.rewrite (cast y) (app ``Read.cmul #[a,b])
    if (n == ``HPow.hPow || n == ``Pow.pow || n == ``Nat.pow) &&
        (← isDefEq g (mkConst ``Read.powN)) then
      if let some k ← literal? b then
        let r ← (← parseNat a).pow k
        return r.rewrite (cast y) (app ``Read.cpow #[a,b])
    if (n == ``HSub.hSub || n == ``Sub.sub || n == ``Nat.sub) &&
        (← isDefEq g (mkConst ``Read.subN)) then
      extra (app ``Read.sub_bounds #[a,b])
    if (n == ``HDiv.hDiv || n == ``Div.div || n == ``Nat.div) &&
        (← isDefEq g (mkConst ``Read.divN)) then
      if let some h ← exactDiv? a b then
        let r ← (← parseNat a).mul (← (← parseNat b).inv)
        return r.rewrite (cast y) h
      extra (app ``Read.div_bounds #[a,b])
    opaqueNat y

def sci? (y : Expr) : M (Option RatRes) := do
  let .app (.app (.app f a) s) b := y | return none
  unless ← isDefEq f (mkConst ``Read.sci) do return none
  let some m ← literal? a | return none
  let some n ← literal? b | return none
  if n > 2048 then return none
  if s.isConstOf ``Bool.false then
    return some ((← castLit (m*10^n)).rewrite y (app ``Read.sciPos #[a,b]))
  if s.isConstOf ``Bool.true then
    let r ← (← castLit m).mul (← (← castLit (10^n)).inv)
    return some (r.rewrite y (app ``Read.sciNeg #[a,b]))
  return none

def numeral? (y a : Expr) : M (Option RatRes) := do
  let some n := a.rawNatLit? | return none
  if n == 0 then
    return if ← isDefEq y (mkConst ``Op.zero) then some zeroR else none
  if n == 1 then
    return if ← isDefEq y (mkConst ``Op.one) then some oneR else none
  if ← isDefEq y (cast a) then return some (← castLit n)
  return none

partial def parse (x : Expr) : M RatRes := withIncRecDepth do
  tick
  let y ← head ((← read) matches .ev _) x
  let r ← if let some r := (← get).realCache[y]? then pure r else do
    let r ← go y
    modify fun s => { s with realCache := s.realCache.insert y r }
    pure r
  return { r with x := x }
where
  go (y : Expr) : M RatRes := do
    let .app f b := y | return ← atom y
    let n := f.getAppFn.constName?.getD .anonymous
    if (n == ``Nat.cast || n == ``NatCast.natCast) &&
        (← isDefEq f (mkConst ``Op.cast)) then
      return ← parseNat b
    if n == ``Neg.neg && (← isDefEq f (mkConst ``Op.neg)) then
      return ← (← parse b).neg
    if n == ``Inv.inv && (← isDefEq f (mkConst ``Op.inv)) then
      return ← (← parse b).inv
    let .app g a := f | return ← atom y
    if n == ``OfNat.ofNat then
      if let some r ← numeral? y a then return r
    if n == ``OfScientific.ofScientific then
      if let some r ← sci? y then return r
    if (n == ``HAdd.hAdd || n == ``Add.add) &&
        (← isDefEq g (mkConst ``Op.add)) then
      return ← (← parse a).add (← parse b)
    if (n == ``HMul.hMul || n == ``Mul.mul) &&
        (← isDefEq g (mkConst ``Op.mul)) then
      return ← (← parse a).mul (← parse b)
    if (n == ``HSub.hSub || n == ``Sub.sub) &&
        (← isDefEq g (mkConst ``Op.sub)) then
      let r ← (← parse a).add (← (← parse b).neg)
      return r.rewrite y (app ``Read.sub #[a,b])
    if (n == ``HDiv.hDiv || n == ``Div.div) &&
        (← isDefEq g (mkConst ``Op.div)) then
      let r ← (← parse a).mul (← (← parse b).inv)
      return r.rewrite y (app ``Read.div #[a,b])
    if (n == ``HPow.hPow || n == ``Pow.pow) &&
        (← isDefEq g (mkConst ``Op.pow)) then
      if let some k ← literal? b then return ← (← parse a).pow k
    atom y

end

/-! ## Inequalities -/

@[expose] public section

lemma fromLess (s : Bool) (a b p d : ℝ) (h : Less s a b)
    (e : Den (b + -a) p d) (hd : 0 < d) : Good s p := by
  rw [← e, ← sub_eq_add_neg]
  cases s
  · exact mul_nonneg (sub_nonneg.mpr h) hd.le
  · exact mul_pos (sub_pos.mpr h) hd

lemma bad (s : Bool) (p : ℝ) (hp : p < 0) (h : Good s p) : False := by
  cases s
  · exact hp.not_ge h
  · exact hp.not_gt h

abbrev LessN : Bool → Nat → Nat → Prop
  | false => (· ≤ ·)
  | true => (· < ·)

namespace LessN

lemma of_not (s : Bool) (a b : Nat) : ¬LessN s a b → LessN (!s) b a := by
  cases s
  · exact lt_of_not_ge
  · exact le_of_not_gt

lemma of_eq (a b : Nat) : a = b → a ≤ b := Eq.le
lemma of_eq' (a b : Nat) : a = b → b ≤ a := Eq.ge
lemma antisymm (a b : Nat) : a ≤ b → b ≤ a → a = b := le_antisymm

lemma to_le (a b : Nat) (h : a ≤ b) : (a : ℝ) ≤ b := Nat.cast_le.mpr h

lemma to_gap (a b : Nat) (h : a < b) : (a : ℝ) + 1 ≤ b := by
  rw [← Nat.cast_succ]
  exact Nat.cast_le.mpr h

end LessN

lemma split (p q : Prop) (h : p ∨ q) (hp : ¬p) (hq : ¬q) : False := h.elim hp hq

end

meta section
open Lean Meta

/-- Certificate that a polynomial is positive (or nonnegative). -/
structure Fact where
  strict : Bool
  p : Poly
  pf : Expr
  deriving Inhabited

namespace Fact

def contradiction? (f : Fact) : M (Option Expr) := do
  if !f.p.pure || f.p.pos then return none
  if f.p.is 0 then
    if !f.strict then return none
    return some (app ``Good.bad #[toExpr true, f.p.e.appArg!, truth, f.pf])
  return some (app ``bad #[toExpr f.strict, f.p.e, ← sign f.p, f.pf])

def ofLess (s : Bool) (a b : RatRes) (h : Expr) : M Fact := do
  let r ← b.add (← a.neg)
  return ⟨s, r.p, app ``fromLess #[toExpr s,a.x,b.x,r.p.e,r.d.e,h,r.pf,← sign r.d]⟩

def add (f g : Fact) : M Fact := do
  let ⟨p,h⟩ ← addP f.p g.p
  return ⟨f.strict || g.strict, p, app ``Good.add
    #[toExpr f.strict,toExpr g.strict,f.p.e,g.p.e,p.e,f.pf,g.pf,h]⟩

def scale (f : Fact) (c : Poly) : M Fact := do
  if c.is 1 then return f
  let ⟨p,h⟩ ← mulP c f.p
  return ⟨f.strict, p, app ``Good.mul
    #[toExpr true,toExpr f.strict,c.e,f.p.e,p.e,← sign c,f.pf,h]⟩

end Fact

abbrev Monomial := List (Nat × Nat)

def bump (x k : Nat) (m : Monomial) : Monomial :=
  match m with
  | (y,j)::ms => if x == y then (x,k+j)::ms else (x,k)::m
  | _ => [(x,k)]

partial def support (p : Poly) (m : Monomial) (acc : Map Monomial Poly) :
    M (Map Monomial Poly) := withIncRecDepth do
  tick
  if let .node ⟨.atom i, _⟩ k a b _ := p then
    return ← support b m (← support a (bump i k m) acc)
  if m.isEmpty || p.is 0 then return acc
  return acc.insert m p

def chooseVar (rows : Array (Map Monomial Poly)) : Option Monomial := Id.run do
  let mut counts : Map Monomial (Nat × Nat) := ∅
  for row in rows do
    for (m,p) in row do
      let (a,b) := counts.getD m (0,0)
      counts := counts.insert m (if p.pos then (a+1,b) else (a,b+1))
  -- Cheap elimination first
  let mut best : Option Monomial := none
  let mut cost := 0
  for (m,a,b) in counts do
    if best.isNone || a*b < cost then
      best := some m
      cost := a*b
  return best

partial def fourier (facts : Array Fact) : M (Option Expr) := withIncRecDepth do
  tick
  let mut live : Array Fact := #[]
  let mut seen : Map Expr Bool := ∅
  for f in facts do
    if let some p ← f.contradiction? then return some p
    if !f.p.pure && seen[f.p.e]? != some true && (!seen.contains f.p.e || f.strict) then
      seen := seen.insert f.p.e f.strict
      live := live.push f
  let rows ← live.mapM fun f => support f.p [] ∅
  let some m := chooseVar rows | return none
  let mut pos := #[]
  let mut neg := #[]
  let mut keep := #[]
  for (f,row) in live.zip rows do
    if let some p := row[m]? then
      if p.pos then pos := pos.push (f,p) else neg := neg.push (f,p)
    else keep := keep.push f
  for (g,n) in neg do
    let q := (← negP n).nf
    for (f,p) in pos do
      let r ← if p.e == q.e then f.add g else (← f.scale q).add (← g.scale p)
      keep := keep.push r
  fourier keep

/-! ## Input hypotheses and goals -/

def lam (v p b : Expr) := Expr.lam `h p (b.abstract #[v]) .default

structure Premise where
  var : Expr
  type : Expr
  fact : Fact

structure Sequent where
  facts : Array Fact := #[]
  splits : Array (Expr × Premise × Premise) := #[]

partial def refute (fs : Array Fact) (ss : List (Expr × Premise × Premise)) :
    M Expr := withIncRecDepth do
  tick
  if let some p ← fourier fs then return p
  let (h,a,b)::rest := ss | throwError "upar: linear constraints feasible"
  let pa ← refute (fs.push a.fact) rest
  let pb ← refute (fs.push b.fact) rest
  return app ``split #[a.type,b.type,h,lam a.var a.type pa,lam b.var b.type pb]

structure Cmp where
  nat : Bool
  strict : Bool
  a : Expr
  b : Expr

namespace Cmp

def type (c : Cmp) := app (if c.nat then ``LessN else ``Less) #[toExpr c.strict, c.a, c.b]
def flip (c : Cmp) : Cmp := ⟨c.nat,!c.strict,c.b,c.a⟩

/-- Proof of flipped, from proof of negation. -/
def ofNot (c : Cmp) (h : Expr) :=
  app (if c.nat then ``LessN.of_not else ``Less.of_not) #[toExpr c.strict,c.a,c.b,h]

def isNat (ty : Expr) : MetaM Bool := do
  if ← isDefEq ty (mkConst ``Real) then return false
  if ← isDefEq ty (mkConst ``Nat) then return true
  throwError "upar: expected ℕ or ℝ"

def parseCmp (p : Expr) : MetaM Cmp := do
  let (k,ty,a,b) ← p.ineq?
  if k matches .eq then throwError "upar: expected inequality"
  let c := mk (← isNat ty) (k matches .lt) a b
  unless ← withTransparency .default <| isDefEq p c.type do
    throwError "upar: wrong inequality"
  return c

def fact (c : Cmp) (h : Expr) : M Fact := do
  if !c.nat then return ← Fact.ofLess c.strict (← parse c.a) (← parse c.b) h
  let a ← parseNat c.a
  let b ← parseNat c.b
  if c.strict then
    return ← Fact.ofLess false (← a.add oneR) b (app ``LessN.to_gap #[c.a,c.b,h])
  Fact.ofLess false a b (app ``LessN.to_le #[c.a,c.b,h])

end Cmp

def premise (p : Expr) : M Premise := do
  let v ← temp
  return ⟨v,p,← (← Cmp.parseCmp p).fact v⟩

namespace Sequent

def plus (s : Sequent) (f : Fact) := { s with facts := s.facts.push f }

partial def add (s : Sequent) (p h : Expr) : M Sequent := withIncRecDepth do
  tick
  let p := p.headBeta.consumeMData
  if let some (a,b) := p.and? then
    let s ← s.add a (.proj ``And 0 h)
    return ← s.add b (.proj ``And 1 h)
  if p.isAppOfArity ``Or 2 then
    let a := p.getArg! 0
    let b := p.getArg! 1
    return { s with splits := s.splits.push (h, ← premise a, ← premise b) }
  if let some (ty,a,b) := p.eq? then
    let n ← Cmp.isNat ty
    let ha := app (if n then ``LessN.of_eq else ``Less.of_eq) #[a,b,h]
    let hb := app (if n then ``LessN.of_eq' else ``Less.of_eq') #[a,b,h]
    return (s.plus (← Cmp.fact ⟨n,false,a,b⟩ ha)).plus (← Cmp.fact ⟨n,false,b,a⟩ hb)
  if let some q := p.not? then
    let c ← Cmp.parseCmp q
    return s.plus (← c.flip.fact (c.ofNot h))
  return s.plus (← (← Cmp.parseCmp p).fact h)

def contradiction (s : Sequent) : M Expr := do
  let mut i := 0
  let mut s := s
  repeat
    tick
    let some h := (← get).extras[i]? | break
    s ← s.add (← inferType h) h
    i := i+1
  refute s.facts s.splits.toList

def solveLess (s : Sequent) (c : Cmp) : M Expr := do
  let d := c.flip
  let v ← temp
  let pf ← (s.plus (← d.fact v)).contradiction
  return d.ofNot (lam v d.type pf)

def solveNot (s : Sequent) (p : Expr) : M Expr := do
  let v ← temp
  return lam v p (← (← s.add p v).contradiction)

partial def solve (s : Sequent) (p : Expr) : M Expr := withIncRecDepth do
  tick
  let p := p.headBeta.consumeMData
  if p.isConstOf ``False then return ← s.contradiction
  if let some (a,b) := p.and? then
    return app ``And.intro #[a,b,← s.solve a,← s.solve b]
  if let some q := p.not? then return ← s.solveNot q
  if let some (_,a,b) := p.ne? then return ← s.solveNot (← mkEq a b)
  if let some (ty,a,b) := p.eq? then
    let n ← Cmp.isNat ty
    let ha ← s.solveLess ⟨n,false,a,b⟩
    let hb ← s.solveLess ⟨n,false,b,a⟩
    return app (if n then ``LessN.antisymm else ``Less.antisymm) #[a,b,ha,hb]
  s.solveLess (← Cmp.parseCmp p)

end Sequent

end

/-! ## Resolving sign requests -/

@[expose] public section

abbrev Ladder (k : Nat) (xs : Hy (List ℝ)) := Std k xs ∧ Ev (TowerValid xs)

lemma Ladder.nil : Ladder 0 [] := ⟨.const _, TowerValid.ev_nil⟩

lemma Ladder.step (k l : Nat) (xs : Hy (List ℝ)) (h : Ladder k xs)
    (hlt : Nat.ble (k+1) l = true) : Ladder l ((giant l : ℝ) :: xs) := by
  have hl : k < l := Nat.le_of_ble_eq_true hlt
  exact ⟨(std_giant (Nat.zero_le k |>.trans_lt hl)).map₂ (h.1.mono hl.le)
    (fun n xs => (n : ℝ) :: xs),
    TowerValid.ev_cons h.2 h.1 (fun _ h => h.lt_giant_real hl)⟩

lemma mp (p q : Hy Prop) (h : Ev (p → q)) : Ev p → Ev q := ev_imp.mp h

end

meta section
open Lean Meta

def nil := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Real)
def cons (x xs : Expr) :=
  mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Real) x xs

def ladder (idx : Expr) (levels : Array Nat) : M (Array Expr × Expr) := do
  let mut exprs := #[]
  let mut xs := nil
  let mut pf := mkConst ``Ladder.nil
  let mut k := 0
  for l in levels.qsort (· < ·) do
    let x := cast (giantN idx l)
    pf := app ``Ladder.step #[nat k,nat l,hy idx xs,pf,truth]
    k := l
    exprs := exprs.push x
    xs := cons x xs
  let v ← request (app ``TowerValid #[xs]) (.proj ``And 1 pf)
  return (exprs.reverse,v)

structure Col where
  x : Expr
  tail : Expr
  dom : Expr
  deriving Inhabited

def columns (xs : Array Expr) (pf : Expr) : Array Col := Id.run do
  let mut p := pf
  let mut cs := #[]
  for i in [:xs.size] do
    let x := xs[i]!
    let tail := (xs.extract (i+1)).foldr cons nil
    cs := cs.push ⟨x,tail,app ``TowerValid.head #[x,tail,p]⟩
    p := app ``TowerValid.tail #[x,tail,p]
  return cs

abbrev CertM := StateRefT (Map (Nat × Nat × Expr) Expr) CoreM

def mem (cs : Array Col) (i : Nat) (x : Expr) : CoreM Expr := do
  -- membership of x in the tail of cs[i]
  let some j := cs.findIdx? (·.x == x) | throwError "unknown tower entry"
  if j ≤ i then throwError "expected tail entry"
  let mut h := app ``first #[x,cs[j]!.tail]
  for d in [1:j-i] do
    let c := cs[j-d]!
    h := app ``later #[x,c.x,c.tail,h]
  return h

partial def pool (cs : Array Col) (i : Nat) (n : Nat) (p : Poly) :
    CertM Expr := withIncRecDepth do
  checkSystem "upar"
  let key := (i,n,p.e)
  if let some h := (← get)[key]? then return h
  let xs := cs[i]!.tail
  let h ← match p with
  | .coeff _ e =>
    pure <| app ``poolCoeff #[xs,nat n,e.appArg!,truth,truth,truth]
  | .node v k a b _ =>
    if n == 0 then throwError "pool depth exceeded"
    checkCap k
    pure <| app ``poolH #[xs,nat (n-1),v.x,nat k,a.e,b.e,
      ← mem cs i v.x,truth,← pool cs i (n-1) a,← pool cs i (n-1) b]
  modify (·.insert key h)
  return h

partial def bigCert (cs : Array Col) (s : Expr) (p : Poly) :
    CertM Expr := withIncRecDepth do
  checkSystem "upar"
  let .node v k a b _ := p | throwError "expected node"
  let some i := cs.findIdx? (·.x == v.x) | throwError "unknown tower entry"
  let c := cs[i]!
  let ready ← if a.rank.isNone then do
      let base := coeffSign a.pos a
      pure (app ``Ready.small #[c.tail,s,a.e,base,← pool cs i 1000000 a])
    else do
      pure (app ``Ready.big #[c.tail,s,a.e,← bigCert cs s a])
  return app ``bigH #[s,c.tail,v.x,nat (k-1),a.e,b.e,c.dom,ready,← pool cs i 1000000 b]

def certs (cs : Array Col) (reqs : Array (Expr × Poly)) : CertM (Array Expr) :=
  reqs.mapM fun (_,p) => do return .proj ``And 0 (← bigCert cs (toExpr p.pos) p)

def finalize (pf tower : Expr) : M Expr := do
  let reqs := (← get).signs
  if reqs.isEmpty then return pf
  let (xs,h) ← match ← read with
  | .ordinary xs => pure (xs,tower)
  | .ev idx => ladder idx (← get).levels
  let proofs ← (certs (columns xs h) reqs).run' ∅
  return pf.replaceFVars (reqs.map Prod.fst) proofs

/-- Abstract hypotheses, then abstract index and apply Ev.mp. -/
def liftEv (idx goal proof : Expr) (reqs : Array (Expr × Expr × Expr)) : Expr := Id.run do
  let mut ty := goal
  let mut body := proof.abstract (reqs.map Prod.fst)
  let mut mps := #[]
  for (_,p,hp) in reqs.reverse do
    mps := mps.push (app ``mp #[hy idx p, hy idx ty], hp)
    ty := .forallE `h p ty .default
    body := .lam `h p body .default
  let mut pf := app ``Ev.of_forall #[hy idx ty, hy idx body]
  for (f,hp) in mps.reverse do
    pf := mkApp2 f pf hp
  return pf

def point (idx p : Expr) : MetaM Expr := do
  let p := p.headBeta.consumeMData
  unless p.isAppOfArity ``Ev 1 do throwError "upar: expected Ev"
  return (p.appArg! |>.app idx).headBeta

def proveEv (idx goal : Expr) (hyps : Array Expr) : M Expr := do
  let mut s : Sequent := {}
  for h in hyps do
    let p ← point idx (← instantiateMVars (← inferType h))
    s ← s.add p (← request p h)
  let goal ← point idx goal
  let pf ← finalize (← s.solve goal) goal
  return liftEv idx goal pf (← get).requests

def ordinary (tower goal : Expr) (hyps : Array Expr) : M Expr := do
  let mut s : Sequent := {}
  for h in hyps do
    s ← s.add (← instantiateMVars (← inferType h)) h
  finalize (← s.solve goal) tower

def runM (mode : Mode) (act : M Expr) : MetaM Expr := (act mode).run' {}

def guardDepth (act : MetaM Expr) : MetaM Expr :=
  withNewMCtxDepth <| withImplicit do
    let pf ← act
    unless (← getPostponed).isEmpty do throwError "unsolved universe constraint"
    instantiateMVars pf

/-- Prove a pointwise goal with a `TowerValid [..]` proof and optional
pointwise hypotheses. Caller passes well-typed mvar-instantiated terms,
including goal type. See `upar`. -/
public def proveWith (hTower goal : Expr) (hyps : Array Expr) : MetaM Expr := guardDepth do
  let ty := (← instantiateMVars (← inferType hTower)).headBeta.consumeMData
  unless ty.isAppOfArity ``TowerValid 1 do throwError "upar: expected TowerValid"
  let some (_,xs) := ty.appArg!.listLit? | throwError "upar: expected list literal"
  runM (.ordinary xs.toArray) (ordinary hTower goal hyps)

/-- Prove an `Ev` goal with an array of `Ev` hypotheses.
Caller passes well-typed mvar-instantiated terms, including goal type.
Also accepts `Std` goals with no hypotheses. See `upar`. -/
public def prove (goal : Expr) (hyps : Array Expr) : MetaM Expr := guardDepth do
  withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
    let goal := goal.headBeta.consumeMData
    let pf ← if goal.isAppOfArity ``Std 3 then do
      unless hyps.isEmpty do throwError "upar: hypotheses unsupported for Std"
      let some k ← level? (goal.getArg! 1) | throwError "upar: expected numeric level"
      std i k (mkApp goal.appArg! i)
    else runM (.ev i) (proveEv i goal hyps)
    let pf ← instantiateMVars pf
    if pf.containsFVar i.fvarId! then throwError "upar: unexpected index dependence"
    return pf

open Elab Tactic

/-- Arithmetic in well-separated parameters.

* `upar` or `upar [h₁, h₂, ...]`: goal `Ev`; each hint also a proof
  of an `Ev`. Inside: inequalities (<, ≤, >, ≥), equalities, or
  conjunctions of them, in ℝ and/or ℕ; also negated inequalities,
  `≠` goals, False goals. Parameters are `giant k` (positive
  numeral levels).
* `upar at ht` or `upar at ht [h₁, h₂, ...]`: pointwise instead,
  using `ht : TowerValid [..]` on a literal list of parameters (ℝ).
  Each parameter should be an atom or cast of a Nat atom (atom means
  opaque to this tactic).
* Also `upar` for `Std k` (numeral level) of expressions built by
  ordinary function application from constants and `giant`s of levels
  ≤ k.

It is like linear arithmetic **over rational functions of the
parameters**: arbitrary arithmetic in parameters, but monomials in
other atoms treated as independent opaque variables.

Recognizes ordinary real and natural arithmetic (literal Nat powers,
real division by parameter expressions, decimal numerals, Nat casts).
Unrecognized expressions and other inverses treated as atoms.
Knows nonnegativity of Nat atoms and 1-unit gap for strict Nat
inequalities. Adds some bounds for Nat division, Nat subtraction,
and natural floor and ceiling, which are otherwise treated as
atoms (except: in `Ev`, a Nat division `giant k / a` may be handled
as exact if `a` recognized standard at a lower level).

Definitions marked with the `upar_def` attribute (use at definition
site) are unfolded in parsing; also `Turf.α`, `Turf.Splan`.
In `Ev`/`Std` mode may also unfold when taking projections of non-class
structures. Atom matching uses instances transparency.

Limitations: small numbers of atoms and hints (it runs Fourier-Motzkin
and may split for e.g. floors); polynomial expansions can be
expensive (particularly powers of sums); size limits on coefficients.
Prefer loose bounds, monomials and small powers. -/
scoped syntax "upar" (" at " term:max)? (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| upar $[at $tower]? $[[$hs,*]]?) => do
  closeMainGoalUsing `upar fun goal _ => do
    let tower ← tower.mapM fun t => elabTerm t none
    let hs ← (hs.map (·.getElems) |>.getD #[]).mapM fun t => elabTerm t none
    let goal ← instantiateMVars goal
    let hs ← hs.mapM instantiateMVars
    match tower with
    | some h => proveWith (← instantiateMVars h) goal hs
    | none => prove goal hs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
