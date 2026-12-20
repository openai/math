module
public meta import OAI.NumberTheory.EllipticRank.Inv.Grains.FM

/-!
Tactic: clearing inverses. See Inv/Grains.lean.
-/

public meta section
namespace OAI.NumberTheory.EllipticRank.Grains
open Lean Meta OAI.NumberTheory.RankCircuits Cash Cash.Proof

open FM

/-- Positive denominator and matching inverse variable `var`, powered to `step`. -/
structure Pairing where
  var : Nat
  step : Nat
  /-- source^step -/
  den : Row
  /-- den*y^step-1 = 0 -/
  rel : Row
deriving Inhabited

def safe (f : Row) : CoreM Row := do
  Core.checkSystem "grains clearing"
  unless sane f.p do throwError "grains: inverse clearing polynomial too large"
  return f.memo (← mkFreshId)

def Link (i : Nat) (d : Row) (a t : Parse.N) : CoreM Pairing := do
  let u := a.p * t.p
  let r := u + Vec.const (-1)
  let f : Row := ⟨⟨r,.eq⟩,{ pf := do
    return appl ``Proof.invert #[a.x, ← vl a.p, ← vl t.p, ← vl u, ← vl r,
      ← a.pf, ← t.pf, ← d.pf,
      ← mulOk a.p t.p, ← addOk u (.const (-1))] }⟩
  return ⟨i,1,d,← safe f⟩

def Pairing.double (b : Pairing) : CoreM Pairing := do
  return { var := b.var, step := b.step*2, den := ← safe (b.den.times b.den)
           rel := ← safe (b.rel.timesEq (b.rel.p + Vec.const 2)) }

/-- Reduce degree in inverse variable y to below step (intended case:
denominator has no y). Double step recursively as needed, then clear one
chunk if necessary: multiply row by denominator power and reduce terms
using denominator-power × y^step = 1. -/
partial def Pairing.clear (b : Pairing) (f : Row) : CoreM Row := do
  let n := f.p.fold (fun n k _ => max n (Key.count k b.var)) 0
  if n < b.step then return f

  let f ← if n ≥ b.step*2 then (← b.double).clear f else pure f
  let q := f.p.fold (fun v k r =>
    if Key.count k b.var ≥ b.step then
      v + Vec.one (k-Key.atom b.var*b.step) (-r)
    else v) (0 : Vec)
  if q.isZero then return f
  safe ((f.times b.den).plus (b.rel.timesEq q))

def clearAll (bs : List Pairing) (f : Row) : CoreM Row :=
  bs.foldlM (fun f b => b.clear f) f

/-- Try proving positivity, possibly after clearing known inverses.
In latter path the hypothetical proof uses bvar 0, closed off by lambda below. -/
def provePos (c : Chain) (bs : List Pairing) (p : Vec) : CoreM (Option Row) := do
  if constant c p then
    return (sign? c p).filter (·.kind == .gt)
  -- hypothetical -p ≥ 0
  let test : Row := ⟨⟨-p,.ge⟩,{ pf := pure (.bvar 0) }⟩
  let f ← clearAll bs test
  if let some cert := conflict? c f then
    return some ⟨⟨p,.gt⟩,{ pf := do
      return appl ``Proof.of_neg_false #[← vl p,← vl (-p),← addOk p (-p),
        mkLambda `h .default (← test.toLit.prop) (← cert.pf)] }⟩
  return none

/-- Try pairing inverse atoms with positive denominators (process by atom index,
hoping for triangular dependencies; can then clear in reverse). -/
def pairing (c : Chain) (s : Parse.State) : CoreM (List Pairing) := do
  let mut bs := []
  let invs := s.invs.toArray.map fun (_,a,t) => (Key.var t.p.key,a,t)
  for (i,a,t) in invs.qsort (fun p q => p.1 < q.1) do
    if i < c.n then continue
    if let some d ← provePos c bs a.p then
      bs := (← Link i d a t) :: bs
  return bs

end OAI.NumberTheory.EllipticRank.Grains
