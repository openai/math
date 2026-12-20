module

public import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic.MatSupport
public meta import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic.Search

/-!
Proof generation for elementary operations on normal forms.
-/

public meta section

namespace OAI.NumberTheory.BSD.RADCOM.QMatTac

open Lean

def ap (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

structure Vars where
  axes : Array Expr := #[]
  finite : Std.HashMap Axis Expr := {}
  atoms : Array Expr := #[]

namespace Vars

variable (v : Vars)

def t (i : Axis) := v.axes[i]!

-- Whenever an empty matrix-word appears, that axis has already appeared in
-- an identity matrix or power. So these finite instance lookups must succeed.
def inst (i : Axis) := v.finite[i]!

def space : Shape → Expr
| .real => mkConst ``Prf.real
| .mat i j => ap ``Prf.mat #[v.t i, v.t j]

def idM (i : Axis) := ap ``Prf.ident #[v.t i, v.inst i]

def letter (x : Letter) : Expr :=
  let e := v.atoms[x.atom]!
  if x.flip then ap ``QMat.adj #[v.t x.j, v.t x.i, e] else e

def word (j : Axis) : Word → Expr
| [] => v.idM j
| [x] => v.letter x
| x::xs@(_::_) => ap ``QMat.mul #[v.t x.i, v.t x.j, v.t j, v.letter x, word j xs]

def sym : Sym → Expr
| .atom i => v.atoms[i]!
| .tr i w => ap ``QMat.tr #[v.t i, v.word i w]

def sc (xs : List Sym) :=
  xs.foldr (fun x z => ap ``Prf.rmul #[v.sym x, z]) (mkConst ``Prf.rone)

def denote (s : Shape) (m : Mon) : Expr :=
  match s with
  | .real => v.sc m.sc
  | .mat i j => ap ``Prf.scale #[v.t i, v.t j, v.sc m.sc, v.word j m.w]

private def refl (ty e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty e

private partial def scMul (xs ys : List Sym) : Expr :=
  match xs,ys with
  | [],_ => ap ``Prf.rr1 #[v.sc ys]
  | _,[] => ap ``Prf.rr2 #[v.sc xs]
  | x::xt, y::yt =>
    if geq x y then
      let ih := scMul xt ys
      ap ``Prf.rrl
        #[v.sym x, v.sc xt, v.sc ys, v.sc (xt.merge ys geq), ih]
    else
      let ih := scMul xs yt
      ap ``Prf.rrr
        #[v.sc xs, v.sym y, v.sc yt, v.sc (xs.merge yt geq), ih]

private def qtype (i j : Axis) := ap ``QMat #[v.t i, v.t j]

private def wordMul (i j k : Axis) (a b : Word) : Expr :=
  match a,b with
  | [],_ => ap ``Prf.mulL #[v.t i, v.t k, v.inst i, v.word k b]
  | _,[] => ap ``Prf.mulR #[v.t i, v.t k, v.inst k, v.word k a]
  | [_],_ => refl (v.qtype i k) (v.word k (a ++ b))
  | x::xs@(_::_),_ =>
    let ih := wordMul x.j j k xs b
    ap ``Prf.mulStep #[v.t i, v.t x.j, v.t j, v.t k, v.letter x, v.word j xs,
      v.word k b, v.word k (xs ++ b), ih]

-- Optional special handling for BSD.HMat.mat, using BSD.HMat.adj_mat.
-- Stable names so HMat doesn't need to be an import of this tactic.
def hermitian (e : Expr) : Bool :=
  e.isAppOfArity `OAI.NumberTheory.BSD.RADCOM.HMat.mat 2

private def letterAdj (x : Letter) :=
  if x.herm then
    ap `OAI.NumberTheory.BSD.RADCOM.HMat.adj_mat (v.letter x).getAppArgs
  else if x.flip then
    ap ``QMat.adj_adj #[v.t x.j, v.t x.i, v.letter x.adj]
  else
    refl (v.qtype x.j x.i) (v.letter x.adj)

-- With nonempty accumulator, proves adj(a) * acc = ...
private def wordAdj (i k l : Axis) (a : Word) (acc : Word := []) : Expr :=
  match a with
  | [] => ap ``Prf.adjId #[v.t i, v.inst i]  -- empty input and accumulator
  | [x] =>
    let h := v.letterAdj x
    if acc.isEmpty then h
    else ap ``Prf.adjEnd #[v.t i, v.t k, v.t l, v.letter x, v.letter x.adj, v.word l acc, h]
  | x::xs@(_::_) =>
    let hx := v.letterAdj x
    let ht := wordAdj x.j k l xs (x.adj :: acc)
    let w := v.word l (a.adj ++ acc)
    if acc.isEmpty then
      ap ``Prf.adjStart #[v.t i, v.t x.j, v.t k, v.letter x, v.letter x.adj,
        v.word k xs, w, hx, ht]
    else
      ap ``Prf.adjCont #[v.t i, v.t x.j, v.t k, v.t l, v.letter x, v.letter x.adj,
        v.word k xs, v.word l acc, w, hx, ht]

private def wordTr (i : Axis) (w : Word) : Expr :=
  let n := canonicalNeck w
  let w' := if n.flip then w.adj else w
  let j := start i n.w
  let t := v.sym (.tr j n.w)
  let h := if n.shift == 0 then refl (mkConst ``Real) t else
    let a := w'.take n.shift
    let b := w'.drop n.shift
    ap ``Prf.trRotate #[v.t i, v.t j, v.word j a, v.word i b,
      v.word i w', v.word j n.w, v.wordMul i j i a b, v.wordMul j i j b a]
  if n.flip then
    ap ``Prf.trFlip #[v.t i, v.word i w, v.word i w', t, v.wordAdj i i i w, h]
  else h

end Vars

def ratArgs (c : Rat) : Array Expr :=
  #[mkRawNatLit c.num.toNat, mkRawNatLit (-c.num).toNat, mkRawNatLit (c.den - 1)]

def rat (c : Rat) := ap ``Prf.rat (ratArgs c)

private def ratBin (n : Name) (c d e : Rat) : Expr :=
  let p := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  ap n ((ratArgs c ++ ratArgs d ++ ratArgs e).push p)

def ratMul (c d : Rat) := ratBin ``Prf.rat_mul c d (c*d)

structure Cell where
  m : Mon
  c : Rat
  /-- Denotation of unit-coefficient monomial. -/
  x : Expr
deriving Inhabited

def Vars.cell (v : Vars) (s : Shape) (m : Mon) (c : Rat) : Cell :=
  ⟨m, c, v.denote s m⟩

inductive NF where
| nil (expr : Expr)
| more (expr : Expr) (a : Cell) (p : NF)
deriving Inhabited

def NF.e : NF → Expr
| .nil e | .more e .. => e

def NF.isNil : NF → Bool
| .nil _ => true
| _ => false

def NF.len : NF → Nat
| .nil _ => 0
| .more _ _ p => p.len+1

def NF.poly : NF → Poly
| .nil _ => []
| .more _ a p => (a.m, a.c) :: p.poly

def zero (S : Expr) : NF := .nil (ap ``Prf.z #[S])

def cons (S : Expr) (a : Cell) (p : NF) : NF :=
  .more (ap ``Prf.cons #[S, rat a.c, a.x, p.e]) a p

def single (S : Expr) (a : Cell) : NF := cons S a (zero S)

/-- Normal form and proof expression (typically an equality with that NF). -/
structure Result where
  p : NF
  h : Expr
deriving Inhabited

partial def add (S : Expr) (p q : NF) : Result :=
  match p,q with
  | .nil _,_ => ⟨q, ap ``Prf.zAdd #[S, q.e]⟩
  | _,.nil _ => ⟨p, ap ``Prf.addZ #[S, p.e]⟩
  | .more _ x p', .more _ y q' =>
    match compare x.m y.m with
    | .gt =>
      let ⟨r,h⟩ := add S p' q
      ⟨cons S x r, ap ``Prf.addGt #[S, rat x.c, x.x, p'.e, q.e, r.e, h]⟩
    | .lt =>
      let ⟨r,h⟩ := add S p q'
      ⟨cons S y r, ap ``Prf.addLt #[S, rat y.c, y.x, p.e, q'.e, r.e, h]⟩
    | .eq =>
      let c := x.c + y.c
      let ⟨r,h⟩ := add S p' q'
      if c == 0 then
        let hc := ap ``Prf.rat_cancel (ratArgs x.c)
        ⟨r, ap ``Prf.addCancel #[S, rat x.c, rat y.c, x.x, p'.e, q'.e, r.e, hc, h]⟩
      else
        let hc := ratBin ``Prf.rat_add x.c y.c c
        ⟨cons S { x with c } r, ap ``Prf.addEq
          #[S, rat x.c, rat y.c, rat c, x.x, p'.e, q'.e, r.e, hc, h]⟩

def neg (S : Expr) : NF → Result
| .nil _ => ⟨zero S, ap ``Prf.negZ #[S]⟩
| .more _ x p =>
  let ⟨r,h⟩ := neg S p
  let c := -x.c
  let hc := ap ``Prf.rat_neg (ratArgs x.c)
  ⟨cons S { x with c } r, ap ``Prf.negCons #[S, rat x.c, rat c, x.x, p.e, r.e, hc, h]⟩

/-- Unary operation with proofs on unit-coefficient monomials. -/
structure Un where
  S : Expr
  T : Expr
  u : Expr
  step : Cell → Cell × Expr

def Un.args (u : Un) := #[u.S, u.T, u.u]

def Un.eval (u : Un) : NF → Result
| .nil _ => ⟨zero u.T, ap ``Prf.unZ u.args⟩
| .more _ x p =>
  let (y,hy) := u.step x
  let ⟨q,hq⟩ := Un.eval u p
  let ⟨r,h⟩ := add u.T (single u.T y) q
  ⟨r, ap ``Prf.unCons (u.args ++ #[rat x.c, x.x, p.e, y.x, q.e, r.e, hy, hq, h])⟩

def Vars.adj (v : Vars) (i j : Axis) : Un where
  S := v.space (.mat i j)
  T := v.space (.mat j i)
  u := ap ``Prf.adj #[v.t i, v.t j]
  step x :=
    let y := v.cell (.mat j i) x.m.adj x.c
    let h := ap ``Prf.adjStep #[v.t i, v.t j, v.sc x.m.sc,
      v.word j x.m.w, v.word i y.m.w, v.wordAdj i j i x.m.w]
    (y,h)

def Vars.tr (v : Vars) (i : Axis) : Un where
  S := v.space (.mat i i)
  T := v.space .real
  u := ap ``Prf.tr #[v.t i]
  step x :=
    let y := v.cell .real (x.m.tr i) x.c
    let t := trSym i x.m.w
    let h := ap ``Prf.trStep #[v.t i, v.sc x.m.sc, v.sym t, y.x,
      v.word i x.m.w, v.wordTr i x.m.w, v.scMul x.m.sc [t]]
    (y,h)

structure Bi where
  S : Expr
  T : Expr
  U : Expr
  b : Expr
  step : Cell → Cell → Cell × Expr

def Bi.args (b : Bi) := #[b.S, b.T, b.U, b.b]

private def mulL (b : Bi) (x : Cell) : NF → Result
| .nil _ =>
  ⟨zero b.U, ap ``Prf.biRZ (b.args.push (single b.S x).e)⟩
| .more _ y q =>
  let (w,hw) := b.step x y
  let ⟨r,h⟩ := mulL b x q
  ⟨cons b.U w r, ap ``Prf.biMon (b.args ++ #[rat x.c, rat y.c, rat w.c, x.x, y.x,
    q.e, w.x, r.e, ratMul x.c y.c, hw, h])⟩

private def mulR (b : Bi) (p : NF) (y : Cell) : Result :=
  match p with
  | .nil _ => ⟨zero b.U, ap ``Prf.biZ (b.args.push (single b.T y).e)⟩
  | .more _ x p =>
    let (w,hw) := b.step x y
    let ⟨r,h⟩ := mulR b p y
    ⟨cons b.U w r, ap ``Prf.biMonR (b.args ++ #[rat x.c, rat y.c, rat w.c, x.x,
      p.e, y.x, w.x, r.e, ratMul x.c y.c, hw, h])⟩

private def expandL (b : Bi) (p q : NF) : Result :=
  match p with
  | .nil _ => ⟨zero b.U, ap ``Prf.biZ (b.args.push q.e)⟩
  | .more _ x p =>
    let left := mulL b x q
    if p.isNil then left
    else
      let right := expandL b p q
      let ⟨r,h⟩ := add b.U left.p right.p
      ⟨r, ap ``Prf.biCons (b.args ++ #[rat x.c, x.x, p.e, q.e, left.p.e,
        right.p.e, r.e, left.h, right.h, h])⟩

private def expandR (b : Bi) (p q : NF) : Result :=
  match q with
  | .nil _ => ⟨zero b.U, ap ``Prf.biRZ (b.args.push p.e)⟩
  | .more _ y q =>
    let left := mulR b p y
    if q.isNil then left
    else
      let right := expandR b p q
      let ⟨r,h⟩ := add b.U left.p right.p
      ⟨r, ap ``Prf.biConsR (b.args ++ #[rat y.c, y.x, q.e, p.e, left.p.e,
        right.p.e, r.e, left.h, right.h, h])⟩

def Bi.eval (b : Bi) (p q : NF) : Result :=
  if p.len ≤ q.len then expandL b p q else expandR b p q

def Vars.rr (v : Vars) : Bi where
  S := v.space .real
  T := v.space .real
  U := v.space .real
  b := mkConst ``Prf.rr
  step x y := (v.cell .real (x.m.mul y.m) (x.c*y.c), v.scMul x.m.sc y.m.sc)

def Vars.sm (v : Vars) (i j : Axis) : Bi where
  S := v.space .real
  T := v.space (.mat i j)
  U := v.space (.mat i j)
  b := ap ``Prf.sm #[v.t i, v.t j]
  step x y :=
    let w := v.cell (.mat i j) (x.m.mul y.m) (x.c*y.c)
    let h := ap ``Prf.smStep #[v.t i, v.t j, x.x, v.sc y.m.sc, v.sc w.m.sc,
      v.word j y.m.w, v.scMul x.m.sc y.m.sc]
    (w,h)

def Vars.mm (v : Vars) (i j k : Axis) : Bi where
  S := v.space (.mat i j)
  T := v.space (.mat j k)
  U := v.space (.mat i k)
  b := ap ``Prf.mm #[v.t i, v.t j, v.t k]
  step x y :=
    let w := v.cell (.mat i k) (x.m.mul y.m) (x.c*y.c)
    let h := ap ``Prf.mmStep #[v.t i, v.t j, v.t k, v.sc x.m.sc, v.sc y.m.sc,
      v.sc w.m.sc, v.word j x.m.w, v.word k y.m.w, v.word k w.m.w,
      v.scMul x.m.sc y.m.sc, v.wordMul i j k x.m.w y.m.w]
    (w,h)

def Vars.scale (v : Vars) : Shape → Bi
| .real => v.rr
| .mat i j => v.sm i j

/-! ### Certificate reconstruction -/

structure Equation where
  shape : Shape
  /-- Vanishing proof. -/
  zero : Result
deriving Inhabited

private def zeroAdd (S : Expr) (a b : Result) : Result :=
  let ⟨r,h⟩ := add S a.p b.p
  ⟨r, ap ``Prf.addVanish #[S, a.p.e, b.p.e, r.e, a.h, b.h, h]⟩

def Un.zero (u : Un) (a : Result) : Result :=
  let ⟨r,h⟩ := u.eval a.p
  ⟨r, ap ``Prf.unVanish (u.args ++ #[a.p.e, r.e, a.h, h])⟩

private def Bi.onRight (b : Bi) (a : Result) (x : Cell) : Result :=
  let q := single b.T x
  let ⟨r,h⟩ := b.eval a.p q
  ⟨r, ap ``Prf.biVanishL (b.args ++ #[a.p.e, q.e, r.e, a.h, h])⟩

private def Bi.onLeft (b : Bi) (x : Cell) (a : Result) : Result :=
  let p := single b.S x
  let ⟨r,h⟩ := b.eval p a.p
  ⟨r, ap ``Prf.biVanishR (b.args ++ #[p.e, a.p.e, r.e, a.h, h])⟩

private def opScalar (v : Vars) (s : Shape) (a : Result) (x : Mon) (c : Rat) : Result :=
  if s == .real && x.sc.isEmpty && c == 1 then a
  else (v.scale s).onRight a (v.cell s x c)

private def applyOp (v : Vars) (s : Shape) (eqn : Equation) (op : Op) (c : Rat) : Result :=
  let a := eqn.zero
  match op, s, eqn.shape with
  | .scalar x, _, _ => opScalar v s a x c
  | .flank l r sc, .mat i n, .mat j k =>
    if !l.isEmpty then
      let a := if r.isEmpty then a else
        (v.mm j k n).onRight a (v.cell (.mat k n) (mon [] r) 1)
      (v.mm i j n).onLeft (v.cell (.mat i j) (mon sc l) c) a
    else if !r.isEmpty then
      (v.mm i k n).onRight a (v.cell (.mat k n) (mon sc r) c)
    else if sc.isEmpty && c == 1 then a
    else (v.scale s).onLeft (v.cell .real (mon sc) c) a
  | .close t x, _, .mat i j =>
    let a := if t.isEmpty then a else
      (v.mm i j i).onRight a (v.cell (.mat j i) (mon [] t) 1)
    opScalar v s ((v.tr i).zero a) x c
  | _, _, _ => a

/-- Reconstruct using the negative of the search witness. -/
def reconstruct (v : Vars) (eqns : Array Equation) (s : Shape)
    (cert : Cert) : CoreM Result := do
  let S := v.space s
  -- Keep all the large sums balanced.
  let mut stack : List (Nat × Result) := []
  for (key,c) in cert.deps do
    Core.checkSystem "qmat"
    let mut a := applyOp v s eqns[key.id]! key.op (-c)
    let mut k := 0
    for _ in [:stack.length] do
      let (i,b)::tl := stack | break
      if i != k then break
      stack := tl
      a ← addChecked S b a
      k := k+1
    stack := (k,a)::stack
  let (_,a)::tl := stack | throwError "qmat: empty certificate"
  tl.foldlM (fun a b => addChecked S b.2 a) a
where
  addChecked S a b := do
    let r := zeroAdd S a b
    if r.p.len > 512 then
      throwError "qmat: certificate expansion too large"
    return r
