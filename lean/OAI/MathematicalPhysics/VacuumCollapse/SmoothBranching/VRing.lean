module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Coordinate polynomial identities

Tactic `vring` is for concrete low-dimensional vector identities by
reduction and Horner normalization at real type. For example:
```lean
example (a b : Fin 3 → ℝ) : (a+b, a) = (b+a, a+b-b) := by vring
```

It uses `RealArith`'s Horner algorithm and certificate lemmas, with
memoization throughout one tactic call and different variable ordering
and parsing. For Atom matching and for unfolding projections / user
definitions / etc, by default it uses `.default` transparency.
For speed, operation recognition relies on whnf of real ring operations
having particular shapes. The head of real addition can be a projection
from an instance or an opaque constant. This is localized to `readHeads` /
`parse`. Proofs are of course all checked in Lean.

Component expansions can be costly (intended for identities with
typically tens to hundreds of monomials) but this tries to save on
overheads of simplification and ring normalization. If multiple
subgoals are analogous, it can be preferable to use symmetry or
abstract that part out into a single lemma. For identities with
index summations see `tensor_ring`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

set_option autoImplicit false

open RealArith

meta section
open Lean Meta
def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

/-- Horner: variable indices decrease as we go to the right / constant coefficient.
We store the real Expr it denotes (for sharing and proof construction).
-/
inductive Poly where
  | C (a : Rat) (e : Expr)
  | H (i : Nat) (x : Expr) (p q : Poly) (e : Expr)
  deriving Inhabited

def Poly.e : Poly → Expr
  | .C _ e | .H _ _ _ _ e => e

def polyC (q : Rat) := Poly.C q <| app ``Code.val #[app ``Code.mk
  #[mkRawNatLit q.num.toNat, mkRawNatLit (-q.num).toNat, mkRawNatLit (q.den - 1)]]

def polyH (i : Nat) (x : Expr) (p q : Poly) :=
  Poly.H i x p q (app ``H #[x, p.e, q.e])

def oneP := polyC 1
def zeroP := polyC 0

def Poly.isZero : Poly → Bool
  | .C a _ => a == 0
  | _ => false

def Poly.isOne : Poly → Bool
  | .C a _ => a == 1
  | _ => false

structure Info where
  poly : Poly
  pf : Expr
  deriving Inhabited

structure Rule where
  /-- Variables in leading monomial (not counting first variable) -/
  vars : List Nat
  /-- With leading coefficient -1 -/
  poly : Poly
  zero : Expr

structure Cache where
  rules : Std.HashMap Nat (List Rule) := ∅
  bad : Option Expr := none
  red : Std.HashMap Expr Info := ∅
  quotient : Std.HashMap (List Nat × Expr) Poly := ∅
  expr : Std.HashMap Expr Info := ∅
  add : Std.HashMap (Expr × Expr) Info := ∅
  neg : Std.HashMap Expr Info := ∅
  mul : Std.HashMap (Expr × Expr) Info := ∅
  groups : Std.HashMap UInt64 (List (Expr × Info)) := ∅
  nextVar : Nat := 0

abbrev M := StateRefT Cache MetaM

def coeff (q : Rat) : M Poly := do
  if max q.num.natAbs.log2 q.den.log2 > 4096 then throwError "coefficient too large"
  return polyC q

partial def negP (a : Poly) : M Info := withIncRecDepth do
  if let some r := (← get).neg[a.e]? then return r
  checkSystem "vring"
  let r ← match a with
    | .C q e => pure ⟨polyC (-q), app ``Code.neg e.appArg!.getAppArgs⟩
    | .H i x p q _ =>
      let ⟨u, e⟩ ← negP p
      let ⟨v, f⟩ ← negP q
      pure ⟨polyH i x u v, app ``neg_h #[x, p.e, q.e, u.e, v.e, e, f]⟩
  modify fun s => { s with neg := s.neg.insert a.e r }
  return r

def truth : Expr := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

def constant (lemmaName : Name) (a b : Poly) (q : Rat) : M Info := do
  let r ← coeff q
  return ⟨r, app lemmaName #[a.e.appArg!, b.e.appArg!, r.e.appArg!, truth]⟩

partial def addP (a b : Poly) : M Info := withIncRecDepth do
  if a.isZero then return ⟨b, app ``add_lz #[b.e]⟩
  if b.isZero then return ⟨a, app ``add_rz #[a.e]⟩
  let key := (a.e, b.e)
  if let some r := (← get).add[key]? then return r
  checkSystem "vring"
  let out ← go
  modify fun s => { s with add := s.add.insert key out }
  return out
where
  go : M Info := do
    match a, b with
    | .C k _, .C l _ => constant ``Code.add a b (k + l)
    | .H i x p q _, .C _ _ => left i x p q
    | .C _ _, .H j y r s _ => right j y r s
    | .H i x p q _, .H j y r s _ =>
      match compare j i with
      | .lt => left i x p q
      | .gt => right j y r s
      | .eq =>
        let ⟨u, e⟩ ← addP p r
        let ⟨v, f⟩ ← addP q s
        if u.isZero then
          return ⟨v, app ``add_equal_cancel #[x, p.e, q.e, r.e, s.e, v.e, e, f]⟩
        return ⟨polyH i x u v, app ``add_equal #[x, p.e, q.e, r.e, s.e, u.e, v.e, e, f]⟩
  left (i : Nat) (x : Expr) (p q : Poly) : M Info := do
    let ⟨v, e⟩ ← addP q b
    return ⟨polyH i x p v, app ``add_left #[x, p.e, q.e, b.e, v.e, e]⟩
  right (j : Nat) (y : Expr) (r s : Poly) : M Info := do
    let ⟨v, e⟩ ← addP a s
    return ⟨polyH j y r v, app ``add_right #[a.e, y, r.e, s.e, v.e, e]⟩

partial def mulP (a b : Poly) : M Info := withIncRecDepth do
  if a.isZero then return ⟨zeroP, app ``mul_lz #[b.e]⟩
  if b.isZero then return ⟨zeroP, app ``mul_rz #[a.e]⟩
  if a.isOne then return ⟨b, app ``mul_lo #[b.e]⟩
  if b.isOne then return ⟨a, app ``mul_ro #[a.e]⟩
  let key := (a.e, b.e)
  if let some r := (← get).mul[key]? then return r
  checkSystem "vring"
  let out ← go
  modify fun s => { s with mul := s.mul.insert key out }
  return out
where
  go : M Info := do
    match a, b with
    | .C k _, .C l _ => constant ``Code.mul a b (k * l)
    | .H i x p q _, .C _ _ => left i x p q
    | .C _ _, .H j y r s _ => right j y r s
    | .H i x p q _, .H j y r s _ =>
      match compare j i with
      | .lt => left i x p q
      | .gt => right j y r s
      | .eq =>
        -- For same-head monomials avoid the general case.
        if q.isZero then return ← left i x p q
        if s.isZero then return ← right j y r s
        let ⟨pb, e⟩ ← mulP p b
        let ⟨qr, f⟩ ← mulP q r
        let ⟨u, g⟩ ← addP pb qr
        let ⟨v, h⟩ ← mulP q s
        -- u is nonzero (compare degrees in x).
        return ⟨polyH i x u v, app ``mul_equal
          #[x, p.e, q.e, r.e, s.e, pb.e, qr.e, u.e, v.e, e, f, g, h]⟩
  left (i : Nat) (x : Expr) (p q : Poly) : M Info := do
    let ⟨u, e⟩ ← mulP p b
    let ⟨v, f⟩ ← mulP q b
    return ⟨polyH i x u v, app ``mul_left #[x, p.e, q.e, b.e, u.e, v.e, e, f]⟩
  right (j : Nat) (y : Expr) (r s : Poly) : M Info := do
    let ⟨u, e⟩ ← mulP a r
    let ⟨v, f⟩ ← mulP a s
    return ⟨polyH j y u v, app ``mul_right #[a.e, y, r.e, s.e, u.e, v.e, e, f]⟩

/-- Recognize Real operations even after user definitions and projections,
by their head symbols at whnf. Check shape first. -/
structure Heads where
  zero : Expr
  one : Expr
  neg : Expr
  add : Expr
  mul : Expr
  inv : Expr
  cast : Expr

def readHeads : MetaM Heads := do
  let real := mkConst ``Real
  withLocalDeclD `a real fun a => withLocalDeclD `b real fun b => do
    let fn (n : Name) (args : Array Expr) : MetaM Expr := do
      let e ← whnf (app n args)
      unless e.getAppArgs == args do throwError "unexpected Real whnf"
      return e.getAppFn
    let cg ← whnf (app ``Op.cast #[mkRawNatLit 7])
    return ⟨← whnf (mkConst ``Op.zero), ← whnf (mkConst ``Op.one),
      ← fn ``Op.neg #[a], ← fn ``Op.add #[a, b], ← fn ``Op.mul #[a, b], ← fn ``Op.inv #[a], cg.getAppFn⟩

private def smallNat? (e : Expr) : MetaM (Option Nat) := do
  let mut v := e
  for k in [:64] do
    let w ← whnf v
    if let some n := w.rawNatLit? then return if k+n < 64 then some (k+n) else none
    if w.isConstOf ``Nat.zero then return some k
    unless w.isAppOfArity ``Nat.succ 1 do return none
    v := w.appArg!
  return none

/-- Normalize neutral projection heads (which whnf may leave
under-normalized). For atom indexing we also include in our hash
small Fin argument values, when visible. -/
partial def canon (e : Expr) : MetaM (Expr × UInt64) := withIncRecDepth do
  let args := e.getAppArgs
  let (head, key) ← match e.getAppFn with
    | .proj d i b =>
      let (b', k) ← canon (← whnf b)
      pure (Expr.proj d i b', hash (d, i, k))
    | x => pure (x, hash x)
  let mut key := key
  for arg in args do
    let f ← whnf arg
    if f.isAppOfArity ``Fin.mk 3 then
      if let some i ← smallNat? f.appFn!.appArg! then
        key := hash (key, i)
  return (mkAppN head args, key)

def atom (e : Expr) : M Info := do
  let (e, key) ← canon e
  let group := (← get).groups.getD key []
  for (f, r) in group do
    if e == f || (← isDefEq e f) then return r
  let r : Info := ⟨polyH (← get).nextVar e oneP zeroP, app ``RealArith.atom #[e]⟩
  modify fun s => { s with groups := s.groups.insert key ((e, r)::group), nextVar := s.nextVar+1 }
  return r

def inverse (p : Poly) : M Info := do
  match p with
  | .C q _ =>
    if q == 0 then return ⟨zeroP, mkConst ``inv_z⟩
    let r := polyC q⁻¹
    return ⟨r, app ``RealArith.inv_mul #[p.e, r.e, (← mulP p r).pf]⟩
  | _ => atom (app ``Op.inv #[p.e])

partial def parse (h : Heads) (expr : Expr) : M Info := withIncRecDepth do
  if let some r := (← get).expr[expr]? then return r
  checkSystem "vring"
  let e ← whnf expr
  -- Derived ring instances can leave projections unreduced in public modules.
  -- Use the same canonical heads here as in the atom table.
  let e ← if e.getAppFn.isProj then pure (← canon e).1 else pure e
  let r ← if e == expr then go e else parse h e
  modify fun s => { s with expr := s.expr.insert expr r }
  return r
where
  go (e : Expr) : M Info := do
    if e == h.zero then return ⟨zeroP, mkConst ``RealArith.zero⟩
    if e == h.one then return ⟨oneP, mkConst ``RealArith.one⟩
    let .app g b := e | return ← atom e
    if g == h.neg then
      let ⟨p, u⟩ ← parse h b; let ⟨q, v⟩ ← negP p
      return ⟨q, app ``RealArith.neg #[b, p.e, q.e, u, v]⟩
    if g == h.inv then
      let ⟨p, u⟩ ← parse h b; let ⟨q, v⟩ ← inverse p
      return ⟨q, app ``RealArith.inv #[b, p.e, q.e, u, v]⟩
    if g == h.cast && b.isApp then
      if let some n := b.appArg!.rawNatLit? then
        let en := mkRawNatLit n
        if ← isDefEq e (app ``Op.cast #[en]) then
          return ⟨← coeff n, app ``Code.ofNat #[en]⟩
    let .app f a := g | return ← atom e
    unless f == h.add || f == h.mul do return ← atom e
    let ⟨p, u⟩ ← parse h a
    let ⟨q, v⟩ ← parse h b
    let ⟨r, w⟩ ← if f == h.add then addP p q else mulP p q
    return ⟨r, app (if f == h.add then ``RealArith.add else ``RealArith.mul)
      #[a, b, p.e, q.e, r.e, u, v, w]⟩

end

public theorem byProd {A B : Type} (x y : A × B)
    (h₁ : x.1 = y.1) (h₂ : x.2 = y.2) : x = y := Prod.ext h₁ h₂

/-- Certificate for equality by checking a prefix of components. -/
@[expose] public def prefixEq (n : Nat) (A : Type) (x y : Fin n → A)
    (k : Nat) : Prop := ∀ i, i.val < k → x i = y i

variable (n : Nat) (A : Type) (x y : Fin n → A)

public theorem prefix0 : prefixEq n A x y 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

@[expose] public def idx (n k : Nat) (h : Nat.ble (k+1) n = true) : Fin n :=
  ⟨k, Nat.le_of_ble_eq_true h⟩

public theorem prefixStep (k : Nat) (h : Nat.ble (k+1) n = true)
    (a : prefixEq n A x y k)
    (b : x (idx n k h) = y (idx n k h)) : prefixEq n A x y (k+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|he
  · exact a i hl
  rw [show i = idx n k h from Fin.ext he]
  exact b

public theorem prefixFull (h : prefixEq n A x y n) : x = y := funext fun i => h i i.isLt

/-! ## With equations as hypotheses -/

public section

namespace Cert

local notation "Z" => Code.val ⟨0, 0, 0⟩

lemma refl (x : ℝ) : x = x := rfl

lemma trans (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f

lemma horner (x a b c d : ℝ) (e : a = c) (f : b = d) :
    H x a b = H x c d := by rw [e, f]

lemma cancel (x a b d : ℝ) (e : a = Z) (f : b = d) :
    H x a b = d := by rw [e, f, H, ← RealArith.zero, mul_zero, zero_add]

lemma subMultiple (x q p t u w : ℝ)
    (ep : p = 0) (m : q * p = t) (a : x + t = u) (e : u = w) : x = w := by
  rw [← e, ← a, ← m, ep, mul_zero, add_zero]

lemma scale (c p q : ℝ) (e : p = 0) (m : c * p = q) : q = 0 := by rw [← m, e, mul_zero]

lemma bad (h : Code.val ⟨0,1,0⟩ = 0) : False := by
  have hn : Code.val ⟨0,1,0⟩ = -1 := by simp [Code.val, Code.b]
  exact (neg_ne_zero.mpr one_ne_zero) (hn.symm.trans h)

lemma fromEq (x y p : ℝ) (e : x - y = p) (h : x = y) : p = 0 := by rw [← e, h, sub_self]

lemma toEq (x y : ℝ) (e : x - y = Z) : x = y :=
  sub_eq_zero.mp (e.trans RealArith.zero.symm)

lemma fromFst {A B : Type} (x y : A × B) (h : x = y) : x.1 = y.1 := congrArg _ h
lemma fromSnd {A B : Type} (x y : A × B) (h : x = y) : x.2 = y.2 := congrArg _ h

lemma fromApp (n : Nat) (A : Type) (x y : Fin n → A) (i : Fin n)
    (h : x = y) : x i = y i := congrFun h i

end Cert
end

meta section
open Lean Meta

def sameP (p : Poly) : Info := ⟨p, app ``Cert.refl #[p.e]⟩

/-- Combine proofs for two stages, skipping no-ops. -/
def chain (x : Expr) (a b : Info) : Info :=
  if a.poly.e == b.poly.e then a
  else if a.poly.e == x then b
  else ⟨b.poly, app ``Cert.trans #[x, a.poly.e, b.poly.e, a.pf, b.pf]⟩

partial def leading (p : Poly) : M (Rat × List (Nat × Expr)) := withIncRecDepth do
  match p with
  | .C q _ => return (q, [])
  | .H i x a _ _ =>
    let (q, l) ← leading a
    return (q, (i,x) :: l)

/-- Terms divisible by a given monomial, divided by it. -/
partial def quotient (vars : List Nat) (p : Poly) : M Poly := withIncRecDepth do
  let i :: rest := vars | return p
  let .H j x a b _ := p | return zeroP
  if i > j then return zeroP
  let key := (vars, p.e)
  if let some q := (← get).quotient[key]? then return q
  checkSystem "vring"
  let q ← if i == j then quotient rest a else do
    let c ← quotient vars a
    let d ← quotient vars b
    pure (if c.isZero then d else polyH j x c d)
  modify fun s => { s with quotient := s.quotient.insert key q }
  return q

/--
Reduce by a list of polynomials known to vanish. Uses lex term order
(priority to higher-numbered variables) and reduces any monomials,
not just leading one; preserves Horner sharing.

To reduce p=x*a+b, first reduce a and b. For p'=x*a'+b' we then
only have to check if a term in x*a' is divisible **via the x**
by a leading monomial x*m, i.e. a' has terms divisible by m.
No term with a higher-numbered variable can have arisen, and b'
still doesn't have x. If such a rule applies, reduce all the matching
terms at once by subtracting a polynomial multiple of the rule, then
recurse. This terminates since replacement strictly decreases
monomials affected; and recursing on a and b is also strictly smaller
in multiset order. We don't need S-polys, just doing polynomial
division w.r.t. the given list.
-/
partial def reduceP (p : Poly) : M Info := withIncRecDepth do
  let .H i x a b _ := p | return sameP p
  if let some r := (← get).red[p.e]? then return r
  checkSystem "vring"
  let ⟨c, ec⟩ ← reduceP a
  let ⟨d, ed⟩ ← reduceP b
  let r ← if c.isZero then
    pure ⟨d, app ``Cert.cancel #[x, a.e, b.e, d.e, ec, ed]⟩
  else do
    let s : Info := if c.e == a.e && d.e == b.e then sameP p else
      ⟨polyH i x c d, app ``Cert.horner #[x, a.e, b.e, c.e, d.e, ec, ed]⟩
    step i c s
  modify fun st => { st with red := st.red.insert p.e r }
  return r
where
  step (i : Nat) (c : Poly) (s : Info) : M Info := do
    for rule in (← get).rules.getD i [] do
      let q ← quotient rule.vars c
      if !q.isZero then
        let ⟨t, e⟩ ← mulP q rule.poly
        let ⟨u, f⟩ ← addP s.poly t
        let ⟨w, g⟩ ← reduceP u
        return chain p.e s ⟨w, app ``Cert.subMultiple
          #[s.poly.e, q.e, rule.poly.e, t.e, u.e, w.e, rule.zero, e, f, g]⟩
    return s

def useRule (p : Poly) (z : Expr) : M Unit := do
  if p.isZero then return
  let (lc, l) ← leading p
  let (q, z') ← if lc == -1 then pure (p, z) else do
    let c ← coeff (-lc⁻¹)
    let ⟨q, m⟩ ← mulP c p
    pure (q, app ``Cert.scale #[c.e, p.e, q.e, z, m])
  match l with
  | [] => modify fun s => { s with bad := some (app ``Cert.bad #[z']) }
  | (i,_) :: vs =>
    modify fun s => { s with
      rules := s.rules.insert i (⟨vs.map (·.1), q, z'⟩ :: s.rules.getD i []), red := ∅ }

/-- Normalize difference modulo the rules seen so far. -/
def difference (x y : Expr) (a b : Info) : M Info := do
  let n ← negP b.poly
  let d ← addP a.poly n.poly
  let s : Info := ⟨d.poly, app ``RealArith.sub
    #[x, y, a.poly.e, b.poly.e, n.poly.e, d.poly.e, a.pf, b.pf, n.pf, d.pf]⟩
  if (← get).rules.isEmpty then return s
  return chain (app ``Op.sub #[x, y]) s (← reduceP d.poly)

inductive Shape where
  | scalar
  | prod (a b : Expr)
  | vec (n : Nat) (body : Expr)

def shape (type : Expr) : MetaM Shape := do
  let ty ← whnf type
  if ty.isAppOfArity ``Prod 2 then
    return .prod ty.appFn!.appArg! ty.appArg!
  if let .forallE _ dom body _ := ty then
    let d ← whnf dom
    unless d.isAppOfArity ``Fin 1 && !body.hasLooseBVars do
      throwError "expected Fin n → A"
    let some n ← getNatValue? d.appArg! | throwError "expected literal dimension"
    if n > 64 then throwError "expected dimension ≤64"
    unless ← isDefEq (mkRawNatLit n) d.appArg! do throwError "expected dimension"
    return .vec n body
  unless ← isDefEq ty (mkConst ``Real) do throwError "expected Real"
  return .scalar

partial def useEq (h : Heads) (type x y e : Expr) : M Unit := withIncRecDepth do
  checkSystem "vring"
  match ← shape type with
  | .prod a b =>
    useEq h a (.proj ``Prod 0 x) (.proj ``Prod 0 y) (app ``Cert.fromFst #[a,b,x,y,e])
    useEq h b (.proj ``Prod 1 x) (.proj ``Prod 1 y) (app ``Cert.fromSnd #[a,b,x,y,e])
  | .vec n body =>
    let en := mkRawNatLit n
    for i in [:n] do
      let j := app ``idx #[en, mkRawNatLit i, truth]
      useEq h body (mkApp x j) (mkApp y j) (app ``Cert.fromApp #[en,body,x,y,j,e])
  | .scalar =>
    let a ← parse h x
    let b ← parse h y
    if a.poly.e != b.poly.e then
      let d ← difference x y a b
      useRule d.poly (app ``Cert.fromEq #[x,y,d.poly.e,d.pf,e])

partial def solve (h : Heads) (type x y : Expr) : M Expr := withIncRecDepth do
  checkSystem "vring"
  match ← shape type with
  | .prod a b =>
    let l ← solve h a (.proj ``Prod 0 x) (.proj ``Prod 0 y)
    let r ← solve h b (.proj ``Prod 1 x) (.proj ``Prod 1 y)
    return app ``byProd #[a, b, x, y, l, r]
  | .vec n body =>
    let en := mkRawNatLit n
    let mut pf := app ``prefix0 #[en, body, x, y]
    for i in [:n] do
      let ei := mkRawNatLit i
      let j := app ``idx #[en, ei, truth]
      let p ← solve h body (mkApp x j) (mkApp y j)
      pf := app ``prefixStep #[en, body, x, y, ei, truth, pf, p]
    return app ``prefixFull #[en, body, x, y, pf]
  | .scalar =>
    let a ← parse h x
    let b ← parse h y
    if a.poly.e == b.poly.e then
      return app ``close_eq #[x, y, a.poly.e, a.pf, b.pf]
    let d ← difference x y a b
    unless d.poly.isZero do
      let (q, l) ← leading d.poly
      throwError "couldn't prove {x} = {y}; (reduced) difference includes monomial \
        {q} times product of {l.map (·.2)}"
    return app ``Cert.toEq #[x, y, d.pf]

def small (ty : Expr) : MetaM Unit := do
  unless (← getLevel ty).normalize == .one do throwError "expected Type"

def prove (goal : Expr) (hints : Array Expr) : M Expr := do
  let some (ty, l, r) := goal.eq? | throwError "expected equality"
  small ty
  let h ← readHeads
  for e in hints do
    let t ← instantiateMVars (← inferType e)
    if let some (a, x, y) := (← whnf t).eq? then
      small a
      useEq h a x y e
    else
      small t
      useEq h t e e (← mkEqRefl e)
  if let some b := (← get).bad then
    return mkApp2 (mkConst ``False.elim [.zero]) goal b
  solve h ty l r

open Lean.Elab Tactic

def evalVRing (name : Name) (ts : Array Term) : TacticM Unit := do
  closeMainGoalUsing name fun goal _ => do
    let es ← ts.mapM fun t => elabTerm t none
    let hints ← es.mapM instantiateMVars
    liftMetaM <| withNewMCtxDepth <| withTransparency .default do
      let pf ← (prove (← instantiateMVars goal) hints).run' {}
      unless (← getPostponed).isEmpty do throwError "unsolved universe constraint"
      instantiateMVars pf

/-- Polynomial identities of reals / fixed finite-dimensional vectors,
by reduction (including unfolding definitions) and Horner normalization.

Targets: equality on reals / pairs / functions with domain `Fin n`
for small concrete n. Coordinates split recursively. Real components
simplified by definitional equality, then as polynomial expressions;
inverses of rational constants supported, other inverses become atoms.
Define operations by explicit formulas using field operations (not
e.g. sums over Finsets). No hypotheses used. Can mark definitions as
`[local irreducible]` to avoid unfolding.
-/
scoped syntax "vring" : tactic

/-- Like `vring`, with equalities as hints. `vring_mod [h₁, h₂, ...]`
does polynomial reduction modulo the given equalities (split into
scalar components) by rules from their leading terms. Uses lex order;
scalar atoms seen later have higher priority. Each equation is reduced
by the previous rules before adding. This is incomplete for multiple
equations (does not run a Gröbner basis algorithm). Particularly
useful for identities under a single equation, e.g. a unit vector.
Inverses are still parsed just as by `vring`, i.e. before any usage
of these equations.

Additionally accepts non-proof hints: expressions of types understood
by the tactic. These are just to set atom order (which can also impact
performance); e.g. `vring_mod [x]` pre-processes the atoms of x first,
then works like `vring`.
-/
scoped syntax "vring_mod" " [" term,* "]" : tactic

elab_rules : tactic
| `(tactic| vring) => evalVRing `vring #[]
| `(tactic| vring_mod [$ts,*]) => evalVRing `vring_mod ts.getElems

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
