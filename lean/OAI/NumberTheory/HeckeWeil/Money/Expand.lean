module
public import OAI.NumberTheory.HeckeWeil.Money.Lift

/-!
# Product expansion

A small bounded saturation under rewriting products by (possibly
conditional) equations. Each equation template has a "head" term.
When we see a monomial divisible by that head, we can multiply the
equation by the cofactor and add it to the theory for LP search.
Works uniformly with e.g. distributing `(x+y)*z`, canceling
in `x*a*a⁻¹` or expanding the log in `r*log (a*b)`.

We only track monomials up to proportionality this way. Because scalar
multiplications are handled separately in the LP, expanding one monomial
normally takes care of all proportional occurrences.
-/

public section
namespace OAI.NumberTheory.HeckeWeil.Money.Expand

theorem cancelP (x y : ℝ) (p : x * x⁻¹ = y) (h : 0 < x) : y = 1 := by
  rw [← p, mul_inv_cancel₀ h.ne']

theorem cancelN (x y : ℝ) (p : x * x⁻¹ = y) (h : x < 0) : y = 1 := by
  rw [← p, mul_inv_cancel₀ h.ne]

theorem imul (x y z : ℝ) (p : x⁻¹ * y⁻¹ = z) : (x * y)⁻¹ = z := by rw [← p, mul_inv]

theorem ipow (x : ℝ) (n : ℕ) (z : ℝ) (p : (x⁻¹) ^ n = z) : (x ^ n)⁻¹ = z :=
  (inv_pow _ _).symm.trans p

theorem pp (x : ℝ) (n : ℕ) (z : ℝ) (p : x ^ n * x = z) : x ^ n.succ = z :=
  (pow_succ x n).trans p

meta section
open Lean Closure

/-- Descending list of factors in a short product, dropping constants. -/
abbrev Mono := List Nat

partial def mono (a : Arena) (i : Nat) : Mono :=
  match a.op i with
  | .mul x y =>
    if (a.term i).factors > 24 then [i]
    else mono a x ++ mono a y
  | .neg x => mono a x
  | .const _ | .zero => []
  | _ => [i]

def prod (ns : Mono) : Build Term :=
  ns.foldrM (fun i y => do return (← Build.mulCore (← Build.term i) y).term)
    (Arena.init.term 1)

partial def cofactor (d v : Mono) : Option Mono :=
  match d, v with
  | [], _ => some v
  | _, [] => none
  | i :: is, j :: js =>
    if i == j then cofactor is js
    else if i > j then none
    else (cofactor d js).map (j :: ·)

/-- Generate equations for a base term, besides the built-ins. -/
def algebra (k : Nat) (field : Bool) : M Unit := do
  let op := (← get).arena.op k
  let rel := fun (r : Reduction) name (args : Array Expr) =>
    Lift.add (.unit (.eq (.ofId k) (.ofId r.id))
      (DB.head name (args ++ #[r.e, r.proof])))
  match op with
  | .pow i n =>
    if n ≤ 4 then
      let t := (← get).arena.term i
      let r ← build (do Build.mul (← Build.powCore t (n - 1)) t)
      rel r ``pp #[t.e, mkRawNatLit (n - 1)]
  | .inv i =>
    if !field then return
    let t := (← get).arena.term i
    let r ← build (Build.mulCore t ((← get).arena.term k))
    let cancel := fun dep name =>
      Lift.add { out := .eq (.ofId r.id) (.var 1), deps := #[dep]
                 pf := mkAppN (DB.head name #[t.e, r.e, r.proof]) }
    cancel (.lt 0 (.ofId i)) ``cancelP
    cancel (.lt (.ofId i) 0) ``cancelN
    match t.op with
    | .mul x y =>
      let x := (← get).arena.term x
      let y := (← get).arena.term y
      let r ← build (do Build.mul (← Build.invCore x) (← Build.invCore y))
      rel r ``imul #[x.e, y.e]
    | .pow x n =>
      if n ≤ 4 then
        let x := (← get).arena.term x
        -- Since x came from a .pow base, expect inv x to need no normalization
        -- (unless x is itself inv, or a huge coefficient).
        let y ← build (Build.invCore x)
        if y.proof?.isNone then
          let r ← build (Build.powCore y.term n)
          rel r ``ipow #[x.e, mkRawNatLit n]
    | _ => pure ()
  | _ => pure ()

/-- LHS simple (possibly scaled). -/
def leading : Lin → Option Nat
| .var i => some i
| .mul _ a => leading a
| _ => none

structure Entry where
  pattern : Mono
  r : Rule

/-- Templates indexed by a factor of the head (highest ID). -/
abbrev Index := Std.HashMap Nat (List Entry)

def put (a : Arena) (idx : Index) (r : Rule) : Index := Id.run do
  if r.out.rel != .eq then return idx
  let some i := leading r.out.l | return idx
  -- No trivial structural equations (e.g. for negations or coefficient
  -- multiplications) wanted: they wouldn't change the monomial.
  let pattern := mono a i
  let h :: _ := pattern | return idx
  return idx.insert h (⟨pattern, r⟩ :: idx.getD h [])

/-- Generate a static set of equation templates for expansion.
The `algebra` equations are added here, and we also access theory equations
(`DB.termRules`) that will be added anyway. -/
def setup (field : Bool) (budget : Nat) : M Index := do
  -- Inverses of factors and smaller powers added here may in turn
  -- need equations.
  let start := (← get).extra.size
  let mut j := 0
  while j < (← get).live.size && (← get).extra.size < budget do
    algebra (← get).live[j]! field
    j := j + 1
  -- Freeze equation templates for current terms.
  let idx := (← get).extra.foldl (put (← get).arena) {} start
  let w := finish (← get)
  -- Preserve any new log node allocations.
  set w.toState
  let action : DB.M Unit := do
    for i in w.live do DB.termRules i
  let eqns := ((action w).run {}).2.rules
  return eqns.foldl (fun idx r =>
    if r.out.rel != .eq then idx
    else if let some i := leading r.out.l then
      match w.arena.op i with
      | .add .. | .abs .. | .max .. | .log .. => put w.arena idx r
      | _ => idx
    else idx) idx

structure Cursor where
  next : Nat := 0
  done : Std.HashSet Mono := {}

/-- Saturate (or resume). Budget measured in total extra rules. -/
def run (idx : Index) (c : Cursor) (budget : Nat) : M Cursor := do
  let mut j := c.next
  let mut done := c.done
  while j < (← get).live.size && (← get).extra.size < budget do
    let v := mono (← get).arena (← get).live[j]!
    j := j + 1
    if v.length >= 2 && !done.contains v then
      done := done.insert v
      for h in v.eraseDups do
        for t in idx.getD h [] do
          if let some m := cofactor t.pattern v then
            if !m.isEmpty then Lift.rule (← build (prod m)) t.r
  return ⟨j, done⟩

end
end OAI.NumberTheory.HeckeWeil.Money.Expand
