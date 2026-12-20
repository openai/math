module
public import OAI.NumberTheory.HeckeWeil.Money.Expand

/-!
# Candidate multipliers

Cheap syntax-directed heuristics for multiplying input comparisons
(e.g., through by a denominator).
-/

public meta section
namespace OAI.NumberTheory.HeckeWeil.Money.Boost
open Closure Expand

/-- Expansion level, not cumulative. -/
inductive Level where
| off
| expand  -- plain expansion
| field   -- also expand fractions; attempt to clear denominators
| overlap -- plain expansion with additional overlap lifting
  deriving Inhabited, BEq, Repr

/-- Multiset join. -/
partial def join (a b : List Nat) : List Nat :=
  match a with
  | [] => b
  | x :: xs => x :: join xs (b.erase x)

/-- Estimate denominators: short list of term IDs, with multiplicity. -/
def dens (s : State) : Array (List Nat) := Id.run do
  let mut out := Array.emptyWithCapacity s.arena.terms.size
  for i in [:s.arena.terms.size] do
    let l :=
      if !(s.seen.testBit i) then []
      else
        match s.arena.op i with
        | .add x y | .max x y => join out[x]! out[y]!
        | .mul x y => out[x]! ++ out[y]!
        | .pow x n => (List.replicate (min n 4) out[x]!).flatten
        | .neg x | .abs x => out[x]!
        | .inv x => [x]
        | _ => []
    out := out.push (l.take 5)
  return out

def fieldLift (budget : Nat) : M Unit := do
  let ds := dens (← get)
  for f in (← get).inputs do
    let d := join ds[f.x]! ds[f.y]!
    if !d.isEmpty then
      if (← get).extra.size >= budget then break
      Lift.input (← build (prod d)) f

/-- Collect monomials, opening additive pieces near the root. -/
def pieces (s : State) : Array (List Mono) := Id.run do
  let mut out := Array.emptyWithCapacity s.arena.terms.size
  for i in [:s.arena.terms.size] do
    if !(s.seen.testBit i) then out := out.push []
    else
      let more :=
        match s.arena.op i with
        | .add x y | .max x y => out[x]! ++ out[y]!
        | .neg x | .abs x => out[x]!
        | .mul x y => if (s.arena.term x).posQ?.isSome then out[y]! else []
        | _ => []
      out := out.push (((mono s.arena i :: more).take 32).eraseDups)
  return out

/-- Multiplier index. For a short product, list some splits. -/
def splits (v : Mono) : List (Mono × Mono) :=
  if v.length < 2 then []
  else
    let one := v.eraseDups.map fun x => ([x], v.erase x)
    let parts :=
      if v.length < 4 then []
      else (List.range (v.length - 3)).map fun i => (v.take (i + 2), v.drop (i + 2))
    let opts := one ++ parts
    opts ++ opts.map Prod.swap

abbrev Map := Std.HashMap Mono (List Mono)

def mapFor (s : State) : Map := Id.run do
  let mut seen : Std.HashSet Mono := {}
  let mut map : Map := {}
  for i in s.live.reverse do
    let v := mono s.arena i
    if v.length < 2 || seen.contains v then continue
    seen := seen.insert v
    for (x, m) in splits v do map := map.insert x (m :: map.getD x [])
  return map

/-- Multiply an input comparison if that would extend one of the
monomials in it to a monomial already present elsewhere. -/
def overlapLift (src : State) (budget : Nat) : M Unit := do
  let pcs := pieces src
  let map := mapFor src
  for f in src.inputs do
    let mut seen : Std.HashSet Mono := {}
    for piece in pcs[f.x]! ++ pcs[f.y]! do
      for m in (map.getD piece []).take 8 do
        if seen.contains m then continue
        seen := seen.insert m
        if (← get).extra.size >= budget then return
        Lift.input (← build (prod m)) f

def run (level : Level) (budget : Nat := 128) : M Unit := do
  if level == .off then return
  let field := level == .field
  let idx ← Expand.setup field budget
  if field then fieldLift budget
  let c ← Expand.run idx {} budget
  if level == .overlap then
    let cap := (← get).extra.size + budget / 2
    overlapLift (← get) cap
    let _ ← Expand.run idx c (cap + budget)
  return

end OAI.NumberTheory.HeckeWeil.Money.Boost
