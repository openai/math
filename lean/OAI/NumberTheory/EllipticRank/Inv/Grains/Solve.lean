module
public meta import OAI.NumberTheory.EllipticRank.Inv.Grains.Inverter

/-!
Tactic: combining elimination with products and clause splitting. See Inv/Grains.lean.
-/

public meta section
namespace OAI.NumberTheory.EllipticRank.Grains
open Lean Meta OAI.NumberTheory.RankCircuits Cash Cash.Proof

open FM

structure Params where
  products : Nat := 1
  fm : Nat := 400
  splits : Nat := 16
  zeta : Bool := true
deriving Inhabited

/-- For non-scale monomials with products present, multiply rows. -/
def products (c : Chain) (fs : Array Row) (cap : Nat) : CoreM (Array Row) := do
  let mut ks := #[]
  let mut set : Std.HashSet Nat := {}
  let mut out := #[]
  for f in fs do
    if !(sane f.p) then continue
    let k := keys c f.p
    if !k.isEmpty then
      for i in k do set := set.insert i
      ks := ks.push (k,f)
  if set.all (fun k => Key.degree k ≤ 1) then return out
  for i in [:ks.size] do
    Core.checkSystem "grains products"
    let (a,f) := ks[i]!
    -- Equations times external monomial
    if f.kind == .eq then
      for y in set do
        if a.any (fun x => set.contains (x+y)) then
          out := out.push (f.timesEq (.var y))
    else
      for j in [:i+1] do
        let (b,g) := ks[j]!
        if g.kind != .eq && a.any (fun x => b.any (fun y => set.contains (x+y))) then
          out := out.push (f.times g)
    if out.size ≥ cap then break
  for k in set do
    if set.contains (k+k) then out := out.push (.sq (.var k))
  return out

def fm (c : Chain) (cfg : Params) (fs : Array Row) : CoreM (Option Cert) := do
  let mut rows := fs
  for i in [:cfg.products+1] do
    if let some pf ← FM.run c rows cfg.fm then return some pf
    if i < cfg.products then
      let more ← products c rows cfg.fm
      if more.isEmpty then break
      rows := rows ++ more
  return none

initialize registerTraceClass `grains

/-- Try elimination; if needed, branch on binary clauses. Can ignore branch if unused. -/
partial def searchAux (c : Chain) (bs : List Pairing) (cfg : Params)
    (clauses : Array Clause) (fs : Array Row) (i fuel : Nat) : CoreM (Option (Nat × Cert)) := do
  if let some pf ← fm c cfg fs then return some (fuel,pf)
  if fuel == 0 then return none
  let mut j := i
  repeat
    let some cl := clauses[j]? | return none
    let x := Expr.fvar (← mkFreshFVarId)
    let y := Expr.fvar (← mkFreshFVarId)
    let f ← clearAll bs (Search.assumeLit cl.a x j)
    let g ← clearAll bs (Search.assumeLit cl.b y j)
    if !(constant c f.p && constant c g.p) then
      trace[grains] "branching clause {j}"
      let some (n,p) ← searchAux c bs cfg clauses (fs.push f) (j+1) (fuel-1) | return none
      if !p.deps.testBit j then return some (n,p)
      let some (n,q) ← searchAux c bs cfg clauses (fs.push g) (j+1) n | return none
      if !q.deps.testBit j then return some (n,q)
      return some (n,Search.joinBranches cl j x y p q)
    -- Both constant: can refute clause directly if both fail
    if let some p := conflict? c f then
      if let some q := conflict? c g then
        return some (fuel,Search.joinBranches cl j x y p q)
    j := j+1
  return none

/-- Clear inverses then search for refutation. -/
def search (c : Chain) (s : Parse.State) (cfg : Params) : CoreM (Option Cert) := do
  let bs ← pairing c s
  let fs ← s.facts.mapM (clearAll bs)
  trace[grains] "rows {fs.size}, cleared {bs.length}, clauses {s.clauses.size}"

  return (← searchAux c bs cfg s.clauses fs 0 cfg.splits).map Prod.snd

end OAI.NumberTheory.EllipticRank.Grains
