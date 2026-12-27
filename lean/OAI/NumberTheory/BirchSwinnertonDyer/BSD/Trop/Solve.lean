module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Proof

/-!
Search and proof generation for tropical arithmetic.

A small sparse LP engine is used for the logs on forced-positive support.
We also branch, in particular for sums x+y (bounded by twice a summand).
A heuristic tactic aid only; proof search here can readily be exponential
e.g. on complicated products of sums.
-/

public meta section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop
open Lean

namespace LP

/-- Tableau rows: basic variable value expressed as an affine function
of nonbasics. Sorted coefficients; denominator positive. -/
structure Eqn where
  denom : Nat
  const : Int
  xs : List (Nat × Int)
  deriving Inhabited

def Eqn.reduce (denom : Nat) (const : Int) (xs : List (Nat × Int)) : Eqn := Id.run do
  if denom != 1 then
    let mut g := denom.gcd const.natAbs
    if g != 1 then
      for (_,v) in xs do
        g := g.gcd v.natAbs
      if g != 1 then
        return ⟨denom/g, const/g, xs.map (fun (j,v) => (j, v/g))⟩
  return ⟨denom, const, xs⟩

partial def merge (α β : Int) (xs ys : List (Nat × Int))
    (acc : List (Nat × Int) := []) : List (Nat × Int) :=
  match xs, ys with
  | (i,u)::xt, (j,v)::yt =>
      if i == j then
        let w := α*u + β*v
        merge α β xt yt (if w == 0 then acc else (i,w)::acc)
      else if i < j then
        merge α β xt ys ((i, α*u)::acc)
      else
        merge α β xs yt ((j, β*v)::acc)
  | _, [] => acc.reverseAux (if α == 1 then xs else xs.map fun (i,u) => (i,α*u))
  | [], _ => acc.reverseAux (if β == 1 then ys else ys.map fun (j,v) => (j,β*v))

private def pop (j : Nat) (xs : List (Nat × Int)) (acc : List (Nat × Int) := []) :
    Int × List (Nat × Int) :=
  match xs with
  | [] => (0, acc.reverse)
  | (i,u)::xt =>
      if i == j then (u,acc.reverseAux xt)
      else pop j xt ((i,u)::acc)

def subst (j : Nat) (byRow row : Eqn) : Eqn :=
  let (c,xs) := pop j row.xs
  if c == 0 then row else
    let ys := merge byRow.denom c xs byRow.xs
    Eqn.reduce (row.denom*byRow.denom) ((byRow.denom:Int)*row.const+c*byRow.const) ys

def pivot (i j : Nat) (row : Eqn) : Eqn :=
  let (c,xs) := pop j row.xs
  let s : Int := if c < 0 then -1 else 1
  ⟨c.natAbs, -s*row.const, merge (-s) s xs [(i,row.denom)]⟩

abbrev SSet := Std.TreeSet Nat

structure Table where
  /-- variables with index < m unrestricted; others nonnegative. -/
  m : Nat
  rows : Array (Option Eqn)
  occ : Array SSet
  bad : SSet := {}
  deriving Inhabited

def init (m : Nat) : Table :=
  { m, rows := Array.replicate m none, occ := Array.replicate m {} }

def Table.set (t : Table) (i : Nat) (next : Option Eqn) : Table := Id.run do
  let ⟨m,rows,occ,bad⟩ := t
  let old := rows[i]!
  let mut occ := occ
  if let some r := old then
    for (j,_) in r.xs do
      occ := occ.modify j (·.erase i)
  if let some r := next then
    for (j,_) in r.xs do
      occ := occ.modify j (·.insert i)
  let bad := if i<m then bad else
    if next.any (·.const < 0) then bad.insert i else bad.erase i
  return ⟨m, rows.set! i next, occ, bad⟩

def Table.pivot (t : Table) (i j : Nat) (row : Eqn) : Table := Id.run do
  let inv := LP.pivot i j row
  let mut t := (t.set i none).set j (some inv)
  for k in t.occ[j]! do
    if let some row := t.rows[k]! then
      t := t.set k (some (subst j inv row))
  return t

def Table.add (t : Table) (strict : Bool) (coeffs : List (Nat × Int)) : Table := Id.run do
  let mut row := Eqn.mk 1 (if strict then -1 else 0) coeffs
  for (j,_) in coeffs do
    if let some e := t.rows[j]! then row := subst j e row
  let n := t.rows.size
  let ⟨m,rows,occ,bad⟩ := t
  return Table.set ⟨m,rows.push none,occ.push {},bad⟩ n (some row)

abbrev Core := List (Nat × Nat)

partial def Table.solve (t : Table) : CoreM (Except LP.Core Table) := do
  let some i := t.bad.min? | return .ok t
  Core.checkSystem "trop.solve"
  let some row := t.rows[i]! | throwError "internal simplex invariant"
  -- Prefer entering with any unbounded coefficient; otherwise Bland.
  let some (j,_) := row.xs.find? (fun (j,c) => j<t.m || c>0)
    | return .error ((i-t.m,row.denom)::row.xs.map (fun (j,c) => (j-t.m,c.natAbs)))
  Table.solve (t.pivot i j row)

def Table.eval (t : Table) (j : Nat) : Rat :=
  match t.rows[j]! with
  | some r => r.const / (r.denom : Rat)
  | none => 0

end LP

namespace Search

def call (n : Name) (xs : Array Expr := #[]) : Expr := mkAppN (mkConst n) xs
def nn := mkRawNatLit
def rflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- Monomial, storing NNreal expression in atoms. -/
inductive M where
  | atom (i : Nat) (val : Expr)
  | unit
  | mul (x y : M)
  | pow (x : M) (pred : Nat)
  deriving Inhabited

def M.val : M → Expr
  | .atom _ v => v
  | .unit => mkConst ``monOne
  | .mul x y => call ``monMul #[x.val,y.val]
  | .pow x m => call ``monPow #[x.val,nn (m+1)]

def M.size : M → Nat
  | .mul x y => x.size+y.size+1
  | .pow x _ => x.size+1
  | _ => 1

def M.exp : M → List (Nat × Int)
  | .atom i _ => [(i,1)]
  | .unit => []
  | .mul x y => LP.merge 1 1 x.exp y.exp
  | .pow x m => x.exp.map fun (i,v) => (i,v*(m+1))

structure Row where
  l : M
  r : M
  strict : Bool := false
  deriving Inhabited

def Row.ty (r : Row) : Expr := call ``Rel #[toExpr r.strict,r.l.val,r.r.val]

structure Conclusion extends Row where
  proof : Expr
  deriving Inhabited

structure Rule extends Conclusion where
  /-- Optional precondition of positive monomial (proof is then of function type). -/
  pre : Option M := none
  deriving Inhabited

structure Split where
  l : Row
  r : Row
  proof : Expr
  deriving Inhabited

/-- Inputs. Atom 0 must represent zero. -/
structure Problem where
  atoms : Array Expr := #[mkConst ``Dom.monZero]
  rules : Array Rule := #[]
  splits : Array Split := #[]
  deriving Inhabited

/-! Support propagation -/

structure Support where
  entries : Array (Option Expr)
  count : Nat := 0
  deriving Inhabited

def Support.mark (m : M) (p : Expr) (s : Support) : Support :=
  match m with
  | .unit => s
  | .atom i _ =>
    let ⟨es,n⟩ := s
    if es[i]!.isSome then ⟨es,n⟩ else ⟨es.set! i (some p), n+1⟩
  | .mul x y =>
    let args := #[x.val,y.val,p]
    let s := s.mark x (call ``pos_left args)
    s.mark y (call ``pos_right args)
  | .pow x m => s.mark x (call ``pos_of_pow #[x.val,nn m,p])

def Support.pos? (s : Support) (m : M) : Option Expr :=
  match m with
  | .atom i _ => s.entries[i]!
  | .unit => some (mkConst ``one_pos)
  | .mul x y => do
    let a ← s.pos? x
    let b ← s.pos? y
    return call ``mul_pos #[x.val,y.val,a,b]
  | .pow x m => do
    let a ← s.pos? x
    return call ``pow_pos #[x.val,nn (m+1),a]

structure Active extends Conclusion where
  pos : Expr
  deriving Inhabited

structure Sit where
  todo : Array Rule
  support : Support
  done : Array Active
  table : LP.Table
  deriving Inhabited

def Rule.enable? (s : Support) (r : Rule) : Option Expr :=
  match r.pre with
  | none => some r.proof
  | some m => (s.pos? m).map (mkApp r.proof)

partial def Sit.propagate (s : Sit) : CoreM Sit := do
  let startCount := s.support.count
  let ⟨todo,s,rows,t⟩ := s
  let mut s := s
  let mut pending := #[]
  let mut rows := rows
  let mut t := t
  for r in todo do
    let some pf := r.enable? s
      | pending := pending.push r; continue
    if r.strict then
      s := s.mark r.r (call ``pos_strict #[r.l.val,r.r.val,pf])
    let some pos := s.pos? r.l
      | pending := pending.push r; continue
    if !r.strict then
      s := s.mark r.r (call ``pos_weak #[r.l.val,r.r.val,pf,pos])
    t := t.add r.strict (LP.merge (-1) 1 r.l.exp r.r.exp)
    rows := rows.push ⟨⟨r.toRow,pf⟩,pos⟩
  if s.count == startCount || pending.isEmpty then
    return ⟨pending,s,rows,t⟩
  Core.checkSystem "trop.propagate"
  Sit.propagate ⟨pending,s,rows,t⟩

/-! LP certificate reconstruction -/

def M.degree : M → Nat
  | .atom .. => 1
  | .unit => 0
  | .mul x y => x.degree+y.degree
  | .pow x m => x.degree*(m+1)

/-- Accessor tree layout:
left subtree indices (1,3,5,...) remapped, right (2,4,...). -/
partial def vars (p : Problem) (support : Array Nat) (start stride : Nat) : Expr :=
  match support[start]? with
  | none => mkConst ``emptyVars
  | some i =>
    let l := vars p support (start+stride) (stride*2)
    let r := vars p support (start+2*stride) (stride*2)
    call ``joinVars #[p.atoms[i]!,l,r]

structure Maker where
  base : Nat
  idx : Std.HashMap Nat Nat
  ctx : Expr

structure Size where
  k : Nat
  d : Nat
  deriving Inhabited
instance : Zero Size := ⟨⟨0,0⟩⟩
instance : Add Size := ⟨fun x y => ⟨x.k+y.k,x.d+y.d⟩⟩
def Size.mul (x : Size) (n : Nat) : Size := ⟨x.k*n,x.d*n⟩

def reflN (n : Nat) := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (nn n)

partial def path (v : Expr) (root : Expr) (i : Nat) : Expr :=
  let args := root.getAppArgs
  if i == 0 then call ``jz args
  else
    let j := (i-1)/2
    let left := i%2==1
    let child := args[if left then 1 else 2]!
    call (if left then ``jl else ``jr) (args ++ #[nn j,v,path v child j])

def bag (m : Maker) : M → Size × Expr
  | .unit => (0,call ``Mon.one #[m.ctx])
  | .atom i v =>
    let k := m.idx[i]!
    let root := m.ctx.appArg!
    (⟨m.base^k,1⟩, call ``atomRaw #[nn m.idx.size,nn m.base,root,nn k,rflTrue,v,path v root k])
  | .mul x y =>
    let (a,p) := bag m x
    let (b,q) := bag m y
    (a+b,call ``Mon.mul #[m.ctx,x.val,nn a.k,nn a.d,y.val,nn b.k,nn b.d,p,q])
  | .pow x n =>
    let (a,p) := bag m x
    (a.mul (n+1),call ``Mon.pow #[m.ctx,x.val,nn a.k,nn a.d,nn (n+1),p])

structure Witness where
  s : Bool
  l : Size
  r : Size
  proof : Expr
  deriving Inhabited

def witness (m : Maker) (x : Active) (n : Nat) : Witness :=
  let (l,p) := bag m x.l
  let (r,q) := bag m x.r
  let args := #[m.ctx,toExpr x.strict,nn l.k,nn l.d,nn r.k,nn r.d]
  let pf := call ``Cert.mk (args ++ #[x.l.val,x.r.val,p,q,x.pos,x.proof])
  if n == 1 then ⟨x.strict,l,r,pf⟩
  else ⟨x.strict,l.mul n,r.mul n,call ``Cert.pow (args ++ #[nn (n-1),pf])⟩

def combine (m : Maker) (x y : Witness) : Witness :=
  ⟨x.s||y.s, x.l+y.l, x.r+y.r, call ``Cert.mul
    #[m.ctx,toExpr x.s,nn x.l.k,nn x.l.d,nn x.r.k,nn x.r.d,
      toExpr y.s,nn y.l.k,nn y.l.d,nn y.r.k,nn y.r.d,x.proof,y.proof]⟩

partial def allWitness (m : Maker) (xs : Array Witness) (i j : Nat) : Witness :=
  if i+1<j then
    let k := (i+j)/2
    combine m (allWitness m xs i k) (allWitness m xs k j)
  else xs[i]!

def lpProof (p : Problem) (rows : Array Active) (cert : LP.Core) : CoreM Expr := do
  let mut support := #[]
  let mut idx : Std.HashMap Nat Nat := {}
  let mut base := 2
  for (j,n) in cert do
    let row := rows[j]!
    for mon in [row.l,row.r] do
      base := base+mon.degree*n
      for (i,_) in mon.exp do
        unless idx.contains i do
          idx := idx.insert i support.size
          support := support.push i
  if (base.log2+1)*(support.size+1) > 250000 then
    throwError "trop certificate keys too big"
  let ctx := call ``Ctx.mk #[nn base,nn support.size,vars p support 0 1]
  let m : Maker := {base, idx, ctx}
  let ws := (cert.map fun (i,n) => witness m rows[i]! n).toArray
  let w := allWitness m ws 0 ws.size
  unless w.s && w.l.k == w.r.k && w.l.d < base && w.r.d < base do
    throwError "internal trop certificate error"
  return call ``boomRaw #[ctx,nn w.l.k,nn w.l.d,nn w.r.d,nn base,reflN base,rflTrue,rflTrue,w.proof]

abbrev Model := Array (Option Rat)

def M.eval (v : Model) : M → Option Rat
  | .unit => some 0
  | .atom i _ => v[i]!
  | .mul x y => return (←x.eval v) + (←y.eval v)
  | .pow x n => return (n+1)*(←x.eval v)

def Row.failed (v : Model) (r : Row) : Bool :=
  if r.strict then compare (r.l.eval v) (r.r.eval v) != .lt
  else compare (r.l.eval v) (r.r.eval v) == .gt

open Meta

partial def search (p : Problem) (s : Sit) : MetaM (Except Model Expr) := do
  Core.checkSystem "trop.search"
  let s ← s.propagate
  if let some pf := s.support.entries[0]! then return .ok (call ``zero_nil #[pf])
  match ← s.table.solve with
  | .error cert => return .ok (← lpProof p s.done cert)
  | .ok t =>
    let v := s.support.entries.mapIdx fun i pos => pos.map fun _ => t.eval i
    let some split := p.splits.find? (fun a => a.l.failed v && a.r.failed v)
      | return .error v
    let recside (r : Row) : MetaM (Except (Except Model Expr) Expr) := withLocalDeclD `hr r.ty fun h => do
      let r ← withIncRecDepth <| search p {s with table := t, todo := s.todo.push ⟨⟨r,h⟩,none⟩}
      match r with
      | .error _ => return .error r
      | .ok pf =>
        let body := pf.abstract #[h]
        if !body.hasLooseBVars then return .error r
        return .ok (← mkLambdaFVars #[h] pf)
    match ← recside split.l with
    | .error r => return r
    | .ok l =>
      match ← recside split.r with
      | .error r => return r
      | .ok r => return .ok (call ``branch #[split.l.ty,split.r.ty,split.proof,l,r])

def run (p : Problem) : MetaM (Except Model Expr) :=
  search p ⟨p.rules, {entries := Array.replicate p.atoms.size none}, #[], LP.init p.atoms.size⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Search
