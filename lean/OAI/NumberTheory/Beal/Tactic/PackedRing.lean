/-
Compare Init.Grind.Ring.CommSolver.
Ring expression syntax, also used in Tactic.PackedRingCore.

Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
/-
Compare Lean.Meta.Tactic.Grind.Order.Assert.
The getDecLevel and synthInstance pattern.

Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module

public import OAI.NumberTheory.Beal.Tactic.PackedRingCore
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Mathlib.Algebra.Ring.Int.Defs

/-!
# `packed_ring` tactic

For proving polynomial identities by Kronecker substitution in the kernel.
Useful especially for homogeneous, few-variable inputs.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Tactic.PackedRing.Meta

open Lean Meta Elab Tactic

meta section

/-- Shared input syntax, using indices into a table. -/
private inductive Node where
| var (i : Nat)
| num (k : Nat)
| neg (x : Nat)
| add (x y : Nat)
| sub (x y : Nat)
| mul (x y : Nat)
| pow (x k : Nat)
deriving Inhabited

private structure SyntaxGraph where
  nodes : Array Node := #[]
  atoms : Array Lean.Expr := #[]
  cache : Std.HashMap Lean.Expr Nat := ∅

private def asAtom (e : Lean.Expr) : StateT SyntaxGraph MetaM Node := do
  let s ← get
  set {s with atoms := s.atoms.push e}
  return .var s.atoms.size

private def reify : Nat → Lean.Expr → StateT SyntaxGraph MetaM Nat
| 0, _ => throwError "reify: recursion too deep"
| fuel + 1, e => do
  let e := e.consumeMData
  if let some i := (← get).cache[e]? then return i
  let node : Node ←
    if let some k := e.nat? then pure (.num k)
    else
      match_expr e with
      | Neg.neg _ _ x => pure (.neg (← reify fuel x))
      | HAdd.hAdd _ _ _ _ x y => pure (.add (← reify fuel x) (← reify fuel y))
      | HSub.hSub _ _ _ _ x y => pure (.sub (← reify fuel x) (← reify fuel y))
      | HMul.hMul _ _ _ _ x y => pure (.mul (← reify fuel x) (← reify fuel y))
      | HPow.hPow _ _ _ _ x y =>
        if let some k := y.nat? <|> y.rawNatLit? then pure (.pow (← reify fuel x) k)
        else asAtom e
      | _ => asAtom e
  let s ← get
  set {s with nodes := s.nodes.push node, cache := s.cache.insert e s.nodes.size}
  return s.nodes.size

/-- Run a semiring-like fold (optionally signed). -/
private def scan {α : Type} [Inhabited α] (g : SyntaxGraph)
    (vars nums : Nat → α) (plus times : α → α → α) (pow : α → Nat → α)
    (neg : α → α := id) :
    Array α :=
  g.nodes.foldl (init := #[]) fun a nd =>
    a.push <| match nd with
    | .var i => vars i
    | .num k => nums k
    | .neg x => neg a[x]!
    | .add x y => plus a[x]! a[y]!
    | .sub x y => plus a[x]! (neg a[y]!)
    | .mul x y => times a[x]! a[y]!
    | .pow x k => pow a[x]! k

private abbrev Vec := Array Int

private def axis (n i : Nat) : Vec := (Array.range n).map fun j => if i == j then 1 else 0

private def dot (a b : Vec) : Int := (a.zipWith (· * ·) b).sum

/-- Extreme exponent oracle from a tropical forward sweep. -/
private def extreme (g : SyntaxGraph) (w : Vec) : Vec :=
  let n := w.size
  let zero : Vec := Array.replicate n 0
  let out : Array (Option Vec) :=
    scan g (fun i => some (axis n i)) (fun k => if k == 0 then none else some zero)
      (Option.merge (fun a b => if dot w a ≥ dot w b then a else b))
      (fun a b => do return (← a).zipWith (· + ·) (← b))
      (fun a k => if k == 0 then some zero else a.map (fun x => x.map (k * ·)))
  out.back!.getD zero

private def spread (g : SyntaxGraph) (w : Vec) : Vec :=
  (extreme g w).zipWith (· - ·) (extreme g (w.map (-·)))

/-- Reduce one weight-vector so that it annihilates one more difference-vector. -/
private def eliminate (w basis dir : Vec) : Vec :=
  let u := dot w dir
  if u == 0 then w else
  let v := dot basis dir
  let row := w.zipWith (fun x y => v * x-u * y) basis
  let divisor := row.foldl (init := 0) fun n x => n.gcd x.natAbs
  row.map (· / (divisor : Int))

private structure Plan where
  order : Array Nat
  hints : Array (Option Vec)
  weights : Array Nat

/-- Discover the support's affine span and give triangular dependence hints in greedy
order of exponent width (so preferably omitting larger widths).
Vectors are in original coordinates until the hints are saved. -/
private def plan (g : SyntaxGraph) : Plan := Id.run do
  let n := g.atoms.size
  let widths := (Array.range n).map fun i => (spread g (axis n i))[i]!.toNat
  let order := (Array.range n).mergeSort fun i j => widths[i]! ≤ widths[j]!
  let mut pivots : Array (Vec × Vec) := #[]
  let mut hints := #[]
  let mut weights := Array.replicate n 0
  for i in order do
    let row := pivots.foldl (init := axis n i) fun w (basis, dir) => eliminate w basis dir
    let diff := spread g row
    if dot row diff == 0 then
      hints := hints.push (some (order.map (row[·]!)))
    else
      pivots := pivots.push (row, diff)
      weights := (weights.map (· * (widths[i]! + 1))).set! i 1
      hints := hints.push none
  return {order, hints, weights}

/-- Conservative bit-length heuristic. Packed reduction can blow up exponentially
in the number of variables; reject particularly large instances early. -/
private def guardSize (g : SyntaxGraph) (p : Plan) : MetaM Unit := do
  let bits (vars : Nat → Nat) :=
    scan g vars (fun k => k.log2 + 1) (fun a b => max a b + 1) (· + ·) (· * ·)
  let baseBits := (bits fun _ => 0).back! + 1
  let cost := (bits fun i => baseBits * p.weights[i]!).foldl max 0
  if cost > 16000000 then
    throwError "`packed_ring` estimated intermediate too large ({cost} bits)"
  let bigExp := g.nodes.any fun | .pow _ k => k > 500000 | _ => false
  if bigExp || p.weights.any (· > 500000) then
    throwError "`packed_ring` exponent too large"

/-- Pretest the packed equality, for better errors. -/
private def pretest (g : SyntaxGraph) (p : Plan) : MetaM Unit := do
  let base := (scan g (fun _ => 1) id (· + ·) (· * ·) Nat.pow).back! + 1
  let vars (i : Nat) : Int := Nat.pow base p.weights[i]!
  if (scan g vars Int.ofNat (· + ·) (· * ·) Int.pow (-·)).back! != 0 then
    throwError "`packed_ring` nonzero test; check the identity and syntax of the atoms"

end

@[expose] public section

def hintsOfList {n : Nat} (rows : List (Option (List Int))) : Hints n :=
  fun k => (rows.getD k none).map fun row i => row.getD i.val 0

def varsOfList {R : Type*} [CommRing R] (n : Nat) (xs : List R) : Fin n → R :=
  fun i => xs.getD i.val 0

end

meta section

private def reflectNodes (g : SyntaxGraph) (order : Array Nat) : MetaM (Array Lean.Expr) := do
  let n := order.size
  let constructor (name : Name) := mkApp (mkConst name) (mkRawNatLit n)
  let mut a := #[]
  for node in g.nodes do
    let e ← match node with
      | .var i =>
        let j := order.idxOf i
        if h : j < n then
          pure <| mkApp (constructor ``PackedRing.Expr.var) (toExpr (⟨j, h⟩ : Fin n))
        else throwError "internal error: atom not found"
      | .num k => pure <| mkApp (constructor ``PackedRing.Expr.num) (mkRawNatLit k)
      | .neg x => pure <| mkApp (constructor ``PackedRing.Expr.neg) a[x]!
      | .add x y => pure <| mkApp2 (constructor ``PackedRing.Expr.add) a[x]! a[y]!
      | .sub x y => pure <| mkApp2 (constructor ``PackedRing.Expr.sub) a[x]! a[y]!
      | .mul x y => pure <| mkApp2 (constructor ``PackedRing.Expr.mul) a[x]! a[y]!
      | .pow x k => pure <| mkApp2 (constructor ``PackedRing.Expr.pow) a[x]! (mkRawNatLit k)
    a := a.push e
  return a

private def prove (goal : Lean.Expr) : MetaM Lean.Expr := do
  let goal ← instantiateMVars goal
  let some (α, lhs, rhs) := goal.eq? | throwError "`packed_ring` expects an equality"
  let (i, g) ← (reify 1024 lhs).run {}
  let (j, g) ← (reify 1024 rhs).run g
  if g.atoms.size > 100 then throwError "`packed_ring` is intended for few-variable goals"
  -- Include difference node for the estimate.
  let diff := { g with nodes := g.nodes.push (.sub i j) }
  let p := plan diff
  guardSize diff p
  pretest diff p
  let u ← getDecLevel α
  let inst ← synthInstance (mkApp (mkConst ``CommRing [u]) α)
  let n := mkRawNatLit p.order.size
  let vals := mkApp4 (mkConst ``varsOfList [u]) α inst n
    (← mkListLit α (p.order.map (g.atoms[·]!)).toList)
  let hints := mkApp2 (mkConst ``hintsOfList) n
    (toExpr (p.hints.toList.map fun r => r.map Array.toList))
  let a ← reflectNodes g p.order
  let proof := mkAppN (mkConst ``equal_of_test [u])
    #[n, α, inst, vals, a[i]!, a[j]!, hints, ← mkEqRefl (toExpr (0 : Int))]
  -- Ask the kernel to check the proof, caching the checked result via mkAuxTheorem.
  withOptions (Elab.async.set · false) do
    -- zetaDelta := true avoids a Meta.check pass (and so avoids redoing
    -- the calculation via Meta defeq). As always, kernel checks via addDecl.
    commitIfNoEx do
      mkAuxTheorem goal proof (zetaDelta := true)

/-- Prove a polynomial identity over a commutative ring by kernel-checked
Kronecker substitution. Expects `+`, `*`, `-`, `^` (literal natural exponents)
and numeral syntax; other expressions become atoms (up to *syntactic* equality).
Intended for few-variable, medium-degree problems. Tries to detect multihomogeneity
to pack more tightly. Can be expensive or fail on larger instances, especially
in many variables (cost can scale like a product of degrees). -/
elab "packed_ring" : tactic =>
  closeMainGoalUsing `packed_ring fun goal _ => prove goal

end
end OAI.NumberTheory.Beal.Tactic.PackedRing.Meta
