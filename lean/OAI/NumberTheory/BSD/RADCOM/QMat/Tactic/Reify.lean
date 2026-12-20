module

public meta import OAI.NumberTheory.BSD.RADCOM.QMat.Tactic.Norm

/-!
Read expressions and equations (real and QMat) into the normalizer.
-/

public meta section

namespace OAI.NumberTheory.BSD.RADCOM.QMatTac

open Lean Meta

structure Config where
  /-- Search steps (0 means only greedy reduction). -/
  steps : Nat := 400
  /-- Use simple pairwise defeq checks with default transparency,
  even between atoms with different head symbols. -/
  slow : Bool := false

structure Context extends Vars where
  cache : Std.HashMap (Shape × Bool × Expr) Result := {}
  axisCache : Std.HashMap Expr Axis := {}
  index : Std.HashMap (Shape × Expr) (List Nat) := {}
  -- Inverse atoms always use syntactic equality on normalized arguments.
  inverse : Std.HashMap Nat Poly := {}
  invIndex : Std.HashMap Expr Nat := {}

abbrev M := ReaderT Config (StateRefT Context MetaM)

def vars : M Vars := return (← get).toVars

private def mode : M TransparencyMode := do
  return if (← read).slow then .default else .instances

private def defEq (e e' : Expr) : M Bool := do
  if e == e' then return true
  withTransparency (← mode) <| isDefEq e e'

private def axis (e : Expr) : M Axis := do
  if let some i := (← get).axisCache[e]? then return i
  let v ← vars
  let i ← if let some i ← v.axes.findIdxM? (defEq e) then
      pure i
    else
      modify fun c => { c with axes := c.axes.push e }
      pure v.axes.size
  modify fun c => { c with axisCache := c.axisCache.insert e i }
  return i

def shape? (type : Expr) : M (Option Shape) := do
  match_expr ← whnf type with
  | Real => return some .real
  | QMat i j => return some (.mat (← axis i) (← axis j))
  | _ => return none

private def ensureFinite (i : Axis) : M Unit := do
  let v ← vars
  unless v.finite.contains i do
    let inst ← synthInstance (← mkAppM ``Finite #[v.t i])
    modify fun c => { c with finite := c.finite.insert i inst }

private def atomId (s : Shape) (e : Expr) : M Nat := do
  let v ← vars
  let e' := if (← read).slow then mkConst ``True else e.getAppFn.consumeMData
  let key := (s, e')
  let l := (← get).index.getD key []
  for i in l do
    if ← defEq e v.atoms[i]! then return i
  let i := v.atoms.size
  modify fun c => { c with atoms := c.atoms.push e, index := c.index.insert key (i :: l) }
  return i

private def invId (e : Expr) (p : NF) : M Nat := do
  if let some i := (← get).invIndex[e]? then return i
  let i := (← vars).atoms.size
  modify fun c => { c with
    atoms := c.atoms.push e
    inverse := c.inverse.insert i p.poly
    invIndex := c.invIndex.insert e i }
  return i

private def small (p : NF) : M Unit := do
  if p.len > 192 then throwError "qmat: expansion too large"
  if p.poly.any (fun (m,c) =>
      m.weight > 64 || c.den.log2 > 2048 || c.num.natAbs.log2 > 2048) then
    throwError "qmat: term too large"

private def Vars.singleton (v : Vars) (s : Shape) (m : Mon) (c : Rat) :=
  single (v.space s) (v.cell s m c)

private def atom (s : Shape) (e : Expr) : M Result := do
  let n ← atomId s e
  let v ← vars
  let e := v.atoms[n]!
  return match s with
    | .real => ⟨v.singleton s (mon [.atom n]) 1, ap ``Prf.realAtom #[e]⟩
    | .mat i j =>
      ⟨v.singleton s (mon [] [⟨n,false,i,j, i == j && Vars.hermitian e⟩]) 1, ap ``Prf.matrixAtom #[v.t i, v.t j, e]⟩

private def useZero (v : Vars) (s : Shape) : Result :=
  ⟨zero (v.space s), ap ``Prf.viaZero #[v.space s]⟩

private def useNat (v : Vars) (n : Nat) : Result :=
  if n == 0 then ⟨zero (v.space .real), mkConst ``Prf.ofNatZ⟩
  else ⟨v.singleton .real (mon []) n, ap ``Prf.ofNat #[mkRawNatLit n]⟩

private def literal (s : Shape) (n : Nat) : M Result := do
  if n == 0 then return useZero (← vars) s
  match s with
  | .real =>
    let v ← vars
    if n == 1 then return ⟨v.singleton s (mon []) 1, mkConst ``Prf.ofOne⟩
    return useNat v n
  | .mat i j =>
    unless i == j do throwError "qmat: couldn't identify literal axes; try +slow"
    ensureFinite i
    let v ← vars
    let h := if n == 1 then ap ``Prf.matrixAtom #[v.t i, v.t i, v.idM i]
      else ap ``Prf.matNat #[v.t i, v.inst i, mkRawNatLit n]
    return ⟨v.singleton s (mon []) n, h⟩

private def viaNeg (S x : Expr) (a : Result) : Result :=
  let ⟨r,h⟩ := neg S a.p
  ⟨r, ap ``Prf.viaNeg #[S, x, a.p.e, r.e, a.h, h]⟩

private def viaAdd (S x y : Expr) (a b : Result) : Result :=
  let ⟨r,h⟩ := add S a.p b.p
  ⟨r, ap ``Prf.viaAdd #[S, x, y, a.p.e, b.p.e, r.e, a.h, b.h, h]⟩

private def viaSub (S x y : Expr) (a b : Result) : Result :=
  let ⟨q,hq⟩ := neg S b.p
  let ⟨r,h⟩ := add S a.p q
  ⟨r, ap ``Prf.viaSub #[S, x, y, a.p.e, b.p.e, q.e, r.e, a.h, b.h, hq, h]⟩

private def viaUn (u : Un) (x : Expr) (a : Result) : Result :=
  let ⟨r,h⟩ := u.eval a.p
  ⟨r, ap ``Prf.viaUn (u.args ++ #[x, a.p.e, r.e, a.h, h])⟩

private def viaBi (b : Bi) (x y : Expr) (a c : Result) : M Result := do
  if a.p.len * c.p.len > 512 then throwError "qmat: product expansion too large"
  let ⟨r,h⟩ := b.eval a.p c.p
  return ⟨r, ap ``Prf.viaBi (b.args ++ #[x, a.p.e, y, c.p.e, r.e, a.h, c.h, h])⟩

private def wrap (name : Name) (args : Array Expr) (a : Result) : Result :=
  ⟨a.p, ap name (args ++ #[a.p.e, a.h])⟩

private def inv (x : Expr) := ap ``Prf.inv #[x]

private def viaInv (x : Expr) (a : Result) : M Result := do
  if a.p.isNil then return ⟨a.p, ap ``Prf.useInvZero #[x, a.h]⟩
  if let [(m,c)] := a.p.poly then
    if m.sc.isEmpty then
      return ⟨(← vars).singleton .real m c⁻¹,
        ap ``Prf.useInvRat #[x, rat c, rat c⁻¹, a.h, ratMul c c⁻¹]⟩
  let i ← invId (inv a.p.e) a.p
  return ⟨(← vars).singleton .real (mon [.atom i]) 1,
    ap ``Prf.useInv #[x, a.p.e, a.h]⟩

private partial def viaPow (s : Shape) (x : Expr) (n : Nat) (a : Result) : M Result := do
  if let .mat i j := s then
    unless i == j do throwError "qmat: couldn't identify power axes; try +slow"
    ensureFinite i
  let v ← vars
  let (args,pow,Z,O,step,dbl,b) := match s with
    | .real => (#[x], ``Prf.rpow, ``Prf.powZ, ``Prf.powOne, ``Prf.powStep,
        ``Prf.powDouble, v.rr)
    | .mat i _ => (#[v.t i, v.inst i, x], ``Prf.mpow, ``Prf.mpowZ, ``Prf.mpowOne,
        ``Prf.mpowStep, ``Prf.mpowDouble, v.mm i i i)
  if n == 0 then return ⟨v.singleton s (mon []) 1, ap Z args⟩
  if n == 1 then return wrap O args a
  if n % 2 == 0 then
    let c ← viaPow s x (n/2) a
    small c.p
    let args := args.push (mkRawNatLit (n/2))
    let t := ap pow args
    return wrap dbl args (← viaBi b t t c c)
  else
    let c ← viaPow s x (n-1) a
    small c.p
    let args := args.push (mkRawNatLit (n-1))
    return wrap step args (← viaBi b (ap pow args) x c a)

private inductive View where
| other
| lit (n : Nat)
| realNat (n : Nat)
| add (x y : Expr)
| sub (x y : Expr)
| neg (x : Expr)
| pow (x : Expr) (n : Nat)
| div (x y : Expr)
| inv (x : Expr)
| scale (x y : Expr) -- real-real or real-matrix
| nsmul (x y : Expr)
| mm (i j k : Axis) (x y : Expr)
| adj (i j : Axis) (x : Expr)
| tr (i : Axis) (x : Expr)

private def nat? (x : Expr) := x.nat? <|> x.rawNatLit?

private def view (s : Shape) (e : Expr) : M View := do
  match_expr e with
  | OfNat.ofNat _ n _ => return ((nat? n).map View.lit).getD .other
  | Zero.zero _ _ => return .lit 0
  | One.one _ _ => return .lit 1
  | NatCast.natCast _ _ n => ofNat n
  | Nat.cast _ _ n => ofNat n
  | HAdd.hAdd α β _ _ x y => both α β (.add x y)
  | HSub.hSub α β _ _ x y => both α β (.sub x y)
  | Add.add _ _ x y => return .add x y
  | Sub.sub _ _ x y => return .sub x y
  | Neg.neg _ _ x => return .neg x
  | HPow.hPow α β _ _ x y =>
    if (← shape? α) == some s then pow β x y else return .other
  | Pow.pow _ β _ x y => pow β x y
  | HDiv.hDiv α β _ _ x y =>
    if s == .real then both α β (.div x y) else return .other
  | Div.div _ _ x y => return if s == .real then .div x y else .other
  | Inv.inv _ _ x => return if s == .real then .inv x else .other
  | HMul.hMul α β _ _ x y => mul α β x y
  | Mul.mul α _ x y => mul α α x y
  | HSMul.hSMul α β _ _ x y => smul α β x y
  | SMul.smul α β _ x y => smul α β x y
  | QMat.mul _ j _ x y =>
    let .mat i k := s | return .other
    return .mm i (← axis j) k x y
  | QMat.adj _ _ x => adj x
  | QMat.tr i x => return .tr (← axis i) x
  | Star.star _ _ x => adj x
  | _ => return .other
where
  ofNat n : M View :=
    return if s == .real then ((nat? n).map View.realNat).getD .other else .other
  both α β v : M View := do
    return if (← shape? α) == some s && (← shape? β) == some s then v else .other
  pow β x y : M View := do
    let some n := nat? y | return .other
    return if n ≤ 64 && (← defEq β (mkConst ``Nat)) then .pow x n else .other
  mul α β x y : M View := do
    match s, ← shape? α, ← shape? β with
    | .real, some .real, some .real => return .scale x y
    | .mat i k, some (.mat i' j), some (.mat j' k') =>
      return if i == i' && j == j' && k == k' then .mm i j k x y else .other
    | _,_,_ => return .other
  smul α β x y : M View := do
    if (← shape? β) == some s then
      if (← shape? α) == some .real then return .scale x y
      if ← defEq α (mkConst ``Nat) then return .nsmul x y
    return .other
  adj x : M View := do
    let .mat j i := s | return .other
    return .adj i j x

/-- Evaluate an expression or (for reals) its inverse. -/
private partial def eval (s : Shape) (inverse : Bool) (e : Expr) : M Result :=
  withIncRecDepth do
    let e := e.headBeta.consumeMData
    let key := (s,inverse,e)
    if let some r := (← get).cache[key]? then return r
    Core.checkSystem "qmat"
    let v ← view s e
    let r ← if inverse then invCase e v else ordinary e v
    small r.p
    modify fun c => { c with cache := c.cache.insert key r }
    return r
where
  ordinary (e : Expr) : View → M Result
  | .other => atom s e
  | .lit n => literal s n
  | .realNat n => return useNat (← vars) n
  | .add x y => do
    let a ← eval s false x
    let b ← eval s false y
    return viaAdd ((← vars).space s) x y a b
  | .sub x y => do
    let a ← eval s false x
    let b ← eval s false y
    return viaSub ((← vars).space s) x y a b
  | .neg x => do
    let a ← eval s false x
    return viaNeg ((← vars).space s) x a
  | .pow x n => do viaPow s x n (← eval s false x)
  | .div x y => do
    let a ← eval s false x
    let b ← eval s true y
    return wrap ``Prf.viaDiv #[x,y] (← viaBi (← vars).rr x (inv y) a b)
  | .inv x => eval s true x
  | .scale x y => do
    let a ← eval .real false x
    let b ← eval s false y
    viaBi ((← vars).scale s) x y a b
  | .nsmul n x => do
    let y ← mkAppOptM ``Nat.cast #[some (mkConst ``Real), none, some n]
    let a ← eval .real false y
    let b ← eval s false x
    let v ← vars
    return wrap ``Prf.nsmul #[v.space s,n,x] (← viaBi (v.scale s) y x a b)
  | .mm i j k x y => do
    let a ← eval (.mat i j) false x
    let b ← eval (.mat j k) false y
    viaBi ((← vars).mm i j k) x y a b
  | .adj i j x => do
    let a ← eval (.mat i j) false x
    return viaUn ((← vars).adj i j) x a
  | .tr i x => do
    let a ← eval (.mat i i) false x
    return viaUn ((← vars).tr i) x a
  invCase (e : Expr) : View → M Result
  | .neg x => do
    let a ← eval s true x
    return wrap ``Prf.viaInvNeg #[x] (viaNeg ((← vars).space s) (inv x) a)
  | .pow x n => do
    let a ← viaPow s (inv x) n (← eval s true x)
    return wrap ``Prf.viaInvPow #[x, mkRawNatLit n] a
  | .div x y => do
    let a ← eval s true x
    let b ← eval s false y
    return wrap ``Prf.viaInvDiv #[x,y] (← viaBi (← vars).rr (inv x) y a b)
  | .inv x => do
    return wrap ``Prf.viaInvInv #[x] (← eval s false x)
  | .scale x y => do
    let a ← eval s true x
    let b ← eval s true y
    return wrap ``Prf.viaInvMul #[x,y] (← viaBi (← vars).rr (inv x) (inv y) a b)
  | _ => do viaInv e (← eval s false e)

structure Difference where
  shape : Shape
  lhs : Expr
  rhs : Expr
  nf : Result

def readEq (type : Expr) : M Difference := do
  let some (α,x,y) := (← whnf type).eq?
    | throwError "qmat: expected equality, got{indentExpr type}"
  let some s ← shape? α
    | throwError "qmat: expected QMat or real equality"
  let a ← eval s false x
  let b ← eval s false y
  let nf := viaSub ((← vars).space s) x y a b
  small nf.p
  return ⟨s,x,y,nf⟩

private def readHintEq (h : Expr) : M Equation := do
  let d ← readEq (← instantiateMVars (← inferType h))
  let pf := ap ``Prf.rule #[(← vars).space d.shape, d.lhs, d.rhs, d.nf.p.e, d.nf.h, h]
  return ⟨d.shape, d.nf.p, pf⟩

def readHint (h : Expr) : M Equation := do
  let type ← instantiateMVars (← inferType h)
  match_expr type with
  | Ne α x y =>
    checkReal α
    unless ← defEq y (← mkNumeral α 0) do
      throwError "qmat: expected nonzero proof"
    nonzero x h
  | LT.lt α _ x y => lt α x y
  | GT.gt α _ x y => lt α y x
  | _ => readHintEq h
where
  nonzero e he := readHintEq (ap ``Prf.invCancel #[e,he])
  checkReal α : M Unit := do
    unless (← shape? α) == some .real do
      throwError "qmat: inequality hints only supported over ℝ"
  lt α x y : M Equation := do
    checkReal α
    let z ← mkNumeral α 0
    if ← defEq x z then nonzero y (ap ``Prf.positive #[y,h])
    else if ← defEq y z then nonzero x (ap ``Prf.negative #[x,h])
    else throwError "qmat: expected strict inequality with zero"
