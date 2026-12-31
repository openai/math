module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Ray prices

Some coarse price inequalities common to both tours, and automation for using them
efficiently. Uses the mathlib linarith oracle (simplex) and builds a direct
proof via `Shift`, with `RealArith.Code` arithmetic.

* `rtoll s` for Tour `s`: prove an inequality on homogeneous linear prices.
  Optionally `rtoll s [extra inequality proofs]`.
* Goals `< ≤ ≥ >` on ℝ; hints these or conjunctions. Prices using
  `0, +, -, -`, multiplication on either side by decimal or integer literals
  (including negative; modest literals, decimal fractional length at most 120).
  Abbreviations generally unfolded at the head when reading prices.
* With distinguished atoms `s.g`, `s.geo`, `s.weight`, `s.fare q` (menu slot literal),
  `s.unit`, `s.stride`, `s.radius k`, `s.spinCost`, `s.zoomCost`.
  Also `s.budget k`. Use literal `k` (including decimals).
  The coarse inequalities are available in the linear program.
* Other atoms formal, compared syntactically. Use the indicated notation consistently
  (e.g. explicitly `s.fare 1` not `s.fy (s.v 1)`).
  Only for small expressions even as expanded trees. Also has a guard on
  certificate construction (2048 nodes of price expressions, including supporting
  inequalities used internally). Standard operations/instances.
  Tour must match.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
namespace Tour
open ZoomCalc

@[expose] public section

noncomputable section

variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

/-- Margin between adjacent bowl radii -/
def stride : ℝ :=
  if s.atJ then s.ny 1 else s.gy 0.000000001

theorem radius_step (k : ℝ) : s.radius k = s.radius 0 + k * s.stride := by
  unfold radius stride
  split <;> eprice []

theorem budget_eq (x : ℝ) : s.budget x = x * s.fare 230 := by
  unfold budget Params.fy Params.cost fare
  exact mul_left_comm ..

theorem geo_pos : 0 < s.geo := by eprice [s.weight_pos]
theorem g_pos : 0 < s.g := by unfold g; split <;> eprice [s.weight_pos]

theorem g_bounds :
    10000000000000000000000 * s.geo < s.g ∧ s.g ≤ s.weight := by
  unfold g
  split <;> eprice [s.weight_pos]

theorem unit_bounds :
    0.49999999 * s.g < s.unit ∧ s.unit ≤ 0.5 * s.g := by
  simp only [unit, gy, g]
  split <;> eprice [s.weight_pos]

theorem radius_bounds :
    10000000000000000000000 * s.geo < s.stride ∧
    100000000 * s.stride < s.radius 0 ∧
    s.radius 0 < 0.100001 * s.g := by
  simp only [radius, stride, gy, g]
  split <;> eprice [s.weight_pos]

theorem spin_bounds :
    100000 * s.stride < s.zoomCost ∧
    200000 * s.stride + 2 * s.radius 0 + s.zoomCost < s.spinCost ∧
    s.spinCost ≤ 0.201 * s.g := by
  simp only [stride, zoomCost, spinCost, radius, gy, g]
  split <;> eprice [s.weight_pos]

private theorem menu_base (q : ℚ) (h : Menu.Valid q) :
    10000000000000000000000 < s.m.v q :=
  lt_of_lt_of_le (lt_trans (Nat.lt_of_lt_of_le (by decide : 10000000000000000000000 < 2^100)
    (Nat.pow_le_pow_right (by decide) (by decide))) (Slot.base_step _)) (s.m.start h)

theorem fare_base (q : ℚ) (h : Menu.Valid q) :
    10000000000000000000000 * s.weight < s.fare q := by
  rw [mul_comm]
  apply mul_lt_mul_of_pos_left _ s.weight_pos
  exact_mod_cast s.menu_base q h

set_option exponentiation.threshold 4100 in
theorem fare_gap (p q : ℚ) (h : Menu.Valid p) (j : Menu.Valid q) (hpq : p < q) :
    10000000000000000000000 * s.fare p < s.fare q := by
  have a : s.m.v p * s.m.v p < s.m.v q :=
    lt_of_lt_of_le (lt_of_le_of_lt (by
      rw [← sq]
      exact Nat.pow_le_pow_right (s.m.pos h)
        (Nat.le_trans (Nat.le_trans (Nat.pow_one 2).symm.le
          (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 4096))) (Nat.le_add_left (2^4096) (s.m.v p))))
      (Slot.pow_step _)) (s.m.step h j hpq)
  unfold fare Params.fy
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ s.weight_pos
  exact_mod_cast (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (s.menu_base p h).le) a)

end
end
end Tour
end

namespace Toll

open RealArith

/- Proof certificates. Walk through a linear combination of inequalities,
accumulating the total in a register. `Shift` manipulates that register
recursively along affine expression syntax; it stores a sparse list of
atoms. -/

@[expose] public section
noncomputable section

open ZoomCalc in abbrev kGeo [Zoom] [Request] [Design] [Forecast] (s : Tour) := s.geo
open ZoomCalc in abbrev kWeight [Zoom] [Request] [Design] [Forecast] (s : Tour) := s.weight

def Shift (x : ℝ) (q : Code) (a b : ℝ) : Prop := a + q.val * x = b
def cell (a : ℝ) (q : Code) (x : ℝ) : ℝ := a + q.val * x
def flip (q : Code) : Code := ⟨q.n, q.p, q.d⟩
theorem flip_val (q : Code) : (flip q).val = -q.val := (Code.neg ..).symm

theorem add (x y : ℝ) (q : Code) (a b c : ℝ) (h : Shift x q a b) (i : Shift y q b c) :
    Shift (x+y) q a c := by
  unfold Shift
  rw [mul_add, ← add_assoc, h]
  exact i

theorem sub (x y : ℝ) (q : Code) (a b c : ℝ) (h : Shift x q a b) (i : Shift y (flip q) b c) :
    Shift (x-y) q a c := by
  unfold Shift
  rw [sub_eq_add_neg, mul_add, ← add_assoc, h, mul_neg, ← neg_mul, ← flip_val]
  exact i

theorem neg (x : ℝ) (q : Code) (a b : ℝ) (h : Shift x (flip q) a b) :
    Shift (-x) q a b := by
  unfold Shift
  rw [mul_neg, ← neg_mul, ← flip_val]
  exact h

theorem zero (q : Code) (a : ℝ) : Shift 0 q a a := by simp [Shift]

theorem mul (c : ℝ) (p : Code) (h : c = p.val) (x : ℝ) (q r : Code)
    (e : q.val * p.val = r.val) (a b : ℝ) (s : Shift x r a b) :
    Shift (c*x) q a b := by
  unfold Shift
  rw [h, ← mul_assoc, e]
  exact s

theorem mul' (c : ℝ) (p : Code) (h : c = p.val) (x : ℝ) (q r : Code)
    (e : q.val * p.val = r.val) (a b : ℝ) (s : Shift x r a b) :
    Shift (x*c) q a b := by
  rw [mul_comm]
  exact mul c p h x q r e a b s

theorem via (x y : ℝ) (e : x = y) (q : Code) (a b : ℝ) (s : Shift y q a b) :
    Shift x q a b := e ▸ s

theorem push (x : ℝ) (q : Code) (a : ℝ) : Shift x q a (cell a q x) := rfl
theorem merge (x : ℝ) (q : Code) (a : ℝ) (p r : Code) (e : p.val + q.val = r.val) :
    Shift x q (cell a p x) (cell a r x) := by
  unfold Shift cell
  rw [add_assoc, ← add_mul, e]
theorem pop (x : ℝ) (q : Code) (a : ℝ) :
    Shift x q (cell a (flip q) x) a := by simp [Shift, cell, flip_val]
theorem pass (x : ℝ) (q : Code) (a b : ℝ) (h : Shift x q a b) (p : Code) (y : ℝ) :
    Shift x q (cell a p y) (cell b p y) := by
  unfold Shift cell
  rw [add_right_comm, h]

theorem start : Good false 0 := le_rfl
theorem take (f : Bool) (a : ℝ) (ha : Good f a) (d : Bool) (x y : ℝ) (h : Less d x y)
    (q : Code) (pq : Good true q.val)
    (b c : ℝ) (i : Shift x (flip q) a b) (j : Shift y q b c) :
    Good (f || d) c := by
  refine Good.add f d a (q.val*(y-x)) c ha ?_ ?_
  · cases d
    · exact mul_nonneg (le_of_lt pq) (sub_nonneg.mpr h)
    · exact mul_pos pq (sub_pos.mpr h)
  · rw [mul_sub, sub_eq_add_neg, add_comm (q.val*y), ← neg_mul, ← flip_val,
      ← add_assoc, i]
    exact j

theorem stop (e : Good true 0) : False := lt_irrefl (0:ℝ) e

theorem cneg (x : ℝ) (q : Code) (h : x = q.val) : -x = (flip q).val := by rw [h, flip_val]
abbrev rSci (n e : Nat) : ℝ := OfScientific.ofScientific n true e
theorem sci (n e : Nat) {q : Code}
    (h : (⟨n, 0, (10^e)-1⟩ : Code).val + Code.val ⟨0,0,0⟩ = q.val) :
    OfScientific.ofScientific n true e = q.val := by
  rw [← h]
  simp [Code.val, Code.b, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide : 0 < 10)),
    NNRatCast.ofScientific_eq_ite, NNRat.cast_divNat]

end
end

public theorem free (x a : ℝ) : Shift x ⟨0,0,0⟩ a a := by simp [Shift, Code.val]

meta section

open Lean Meta
open Ultra.Grow (call num)

def tru := mkConst ``Ultra.Grow.rflTrue

def raw (p n d : Nat) : Expr := call ``Code.mk #[num p, num n, num d]

def code (q : Rat) : Expr := raw q.num.toNat (-q.num).toNat (q.den - 1)

structure Seat where
  atom : Expr
  coeff : Rat
  prev : Expr

structure Acc where
  total : Expr := mkConst ``Op.zero
  tail : List Seat := []

def Acc.cons (a : Acc) (x : Expr) (q : Rat) : Acc :=
  ⟨call ``cell #[a.total, code q, x], ⟨x, q, a.total⟩ :: a.tail⟩

partial def Acc.find (a : Acc) (x : Expr) (q : Rat) : Option (Acc × Expr) := do
  let i :: tail := a.tail | none
  let b : Acc := ⟨i.prev, tail⟩
  if i.atom == x then
    let r := i.coeff + q
    if r == 0 then return (b, call ``pop #[x, code q, i.prev])
    let pf := call ``Code.add #[code i.coeff, code q, code r, tru]
    return (b.cons x r, call ``merge #[x, code q, i.prev, code i.coeff, code r, pf])
  let (c, pf) ← b.find x q
  return (c.cons i.atom i.coeff, call ``pass
    #[x, code q, b.total, c.total, pf, code i.coeff, i.atom])

structure Form where
  size : Nat
  x : Expr
  shift : Rat → Acc → Acc × Expr

def Form.atom (x : Expr) : Form :=
  ⟨1, x, fun q a =>
    if q == 0 then
      (a, call ``free #[x, a.total])
    else
      match a.find x q with
      | some pair => pair
      | none => (a.cons x q, call ``push #[x, code q, a.total])⟩

def Form.zero : Form :=
  ⟨1, mkConst ``Op.zero, fun q a => (a, call ``Toll.zero #[code q, a.total])⟩

def Form.neg (f : Form) : Form :=
  ⟨f.size + 1, call ``Op.neg #[f.x], fun q a =>
    let (b, pf) := f.shift (-q) a
    (b, call ``Toll.neg #[f.x, code q, a.total, b.total, pf])⟩

def Form.bin (sub : Bool) (f g : Form) : Form :=
  ⟨f.size + g.size + 1, call (if sub then ``Op.sub else ``Op.add) #[f.x, g.x], fun q a =>
    let (b, p) := f.shift q a
    let (c, r) := g.shift (if sub then -q else q) b
    (c, call (if sub then ``Toll.sub else ``Toll.add)
      #[f.x, g.x, code q, a.total, b.total, c.total, p, r])⟩

structure Lit where
  x : Expr
  q : Rat
  pf : Expr

partial def lit (e : Expr) : Option Lit := do
  match_expr (meta := false) e with
  | OfNat.ofNat _ k _ =>
    let n ← k.rawNatLit?
    if n == 0 then return ⟨mkConst ``Op.zero, 0, mkConst ``RealArith.zero⟩
    if n == 1 then return ⟨mkConst ``Op.one, 1, mkConst ``RealArith.one⟩
    return ⟨call ``Op.cast #[k], n, call ``Code.ofNat #[k]⟩
  | OfScientific.ofScientific _ _ n s k =>
    guard (s.isConstOf ``Bool.true)
    let a ← n.rawNatLit?
    let p ← k.rawNatLit?
    guard (p ≤ 120)
    let q : Rat := a / 10^p
    let h := call ``Code.add #[raw a 0 (10^p - 1), code 0, code q, tru]
    return ⟨call ``rSci #[n,k], q, call ``sci #[n,k,code q,h]⟩
  | Neg.neg _ _ y =>
    let t ← lit y
    return ⟨call ``Op.neg #[t.x], -t.q, call ``cneg #[t.x, code t.q, t.pf]⟩
  | _ => none

def Form.mul (first : Bool) (k : Lit) (f : Form) : Form :=
  ⟨f.size + 1, call ``Op.mul (if first then #[k.x, f.x] else #[f.x, k.x]), fun q a =>
    let r := q * k.q
    let (b,p) := f.shift r a
    let h := call ``Code.mul #[code q, code k.q, code r, tru]
    (b, call (if first then ``Toll.mul else ``Toll.mul')
      #[k.x, code k.q, k.pf, f.x, code q, code r, h, a.total, b.total, p])⟩

def Form.via (x eqPf : Expr) (f : Form) : Form :=
  ⟨f.size + 1, x, fun q a =>
    let (b,p) := f.shift q a
    (b,call ``Toll.via #[x, f.x, eqPf, code q, a.total, b.total, p])⟩

structure Fact where
  strict : Bool
  x : Form
  y : Form
  pf : Expr

structure State where
  tour : Array Expr
  facts : Array Fact := #[]
  fares : Std.HashSet Rat := {}
  used : Std.HashSet Name := {}
  size : Nat := 0
  memo : Std.HashMap Expr Form := {}

abbrev M := StateRefT State MetaM

def knot (n : Name) (args : Array Expr := #[]) : M Expr := do
  modify fun s => {s with used := s.used.insert n}
  return call n ((← get).tour ++ args)

def fare (q : Rat) : M Form := do
  modify fun s => {s with fares := s.fares.insert q}
  return .atom (← knot ``Tour.fare #[Market.keyExpr q])

def atom (e : Expr) : M Form := do
  unless ← isDefEq (← inferType e) (mkConst ``Real) do
    throwError "rtoll: expected real expression {e}"
  return .atom e

def checkSize (n : Nat) : M Unit := do
  unless n ≤ 2048 do throwError "rtoll: system too large"

/-- Abbreviations and memoization allow price syntax to form DAGs; also check
the expanded tree size since the proof generator uses one shift per node. -/
partial def parse (x : Expr) : M Form := withIncRecDepth do
  if let some f := (← get).memo[x]? then return f
  let f ← loop (x.headBeta.consumeMData)
  checkSize f.size
  modify fun s => {s with memo := s.memo.insert x f}
  return f
where
  loop (e : Expr) : M Form := do
    match_expr (meta := false) e with
    | OfNat.ofNat _ n _ =>
      if n.rawNatLit? == some 0 then return .zero
    | HAdd.hAdd _ _ _ _ x y => return .bin false (← parse x) (← parse y)
    | HSub.hSub _ _ _ _ x y => return .bin true (← parse x) (← parse y)
    | Neg.neg _ _ x => return (← parse x).neg
    | HMul.hMul _ _ _ _ x y =>
      if let some k := lit x then return .mul true k (← parse y)
      if let some k := lit y then return .mul false k (← parse x)
    | _ => pure ()
    let some n := e.getAppFn.constName? | atom e
    if [``Tour.g, ``Tour.unit, ``Tour.stride, ``Tour.zoomCost, ``Tour.spinCost].contains n then
      return .atom (← knot n)
    if n == ``Scene.geo then return .atom (← knot ``kGeo)
    if n == ``Params.weight then return .atom (← knot ``kWeight)
    if n == ``Tour.fare && e.isApp then
      let key := e.appArg!
      for q in (← get).fares do
        if key == Market.keyExpr q then return ← fare q
      if let some q ← Market.readKey? key then
        if q ≤ 245 then return ← fare q
      throwError "rtoll: expected literal menu slot {key}"
    if n == ``Tour.radius && e.isApp then
      if let some k := lit e.appArg! then
        let r := Form.atom (← knot ``Tour.radius #[mkConst ``Op.zero])
        if k.x.isConstOf ``Op.zero then return r
        let stride := Form.atom (← knot ``Tour.stride)
        return (Form.bin false r (.mul true k stride)).via
          (← knot ``Tour.radius #[k.x]) (← knot ``Tour.radius_step #[k.x])
    if n == ``Tour.budget && e.isApp then
      if let some k := lit e.appArg! then
        return (Form.mul true k (← fare 230)).via
          (← knot ``Tour.budget #[k.x]) (← knot ``Tour.budget_eq #[k.x])
      else
        return ← atom e
    let env ← getEnv
    if let some (.defnInfo d) := env.find? n then
      if d.hints.isAbbrev && !env.isProjectionFn n then
        if let some y ← delta? e then return ← parse y
    atom e

def guardType (x y : Expr) : M Unit := do
  unless ← withTransparency .all (Ultra.Auction.fitsDefEq x y) do
    throwError "rtoll: inconsistent Tour/knots or nonstandard expression in {x} (expected {y})"

def less (d : Bool) (x y : Form) := call ``RealArith.Less #[toExpr d, x.x, y.x]

def comparison (t : Expr) : M (Bool × Form × Form) := do
  let (k, _, x, y) ← t.ineq?
  let f ← parse x; let g ← parse y
  let d := k matches .lt
  guardType t (less d f g)
  return (d, f, g)

def record (d : Bool) (x y : Form) (pf : Expr) : M Unit := do
  let n := (← get).size + x.size + y.size
  checkSize n
  modify fun s => {s with size := n, facts := s.facts.push ⟨d, x, y, pf⟩}

partial def learn (t p : Expr) : M Unit := withIncRecDepth do
  let t := t.headBeta.consumeMData
  if let some (x,y) := t.and? then
    learn x (.proj ``And 0 p)
    learn y (.proj ``And 1 p)
  else
    let (d,x,y) ← comparison t
    record d x y p

def hint (p : Expr) : M Unit := do
  let t ← inferType p >>= instantiateMVars
  if p.hasMVar || t.hasMVar then throwError "rtoll: metavariables in hint"
  learn t p

def used (n : Name) : M Bool := return (← get).used.contains n

def support : M Unit := do
  if (← used ``Tour.unit) then hint (← knot ``Tour.unit_bounds)
  if (← used ``Tour.zoomCost) || (← used ``Tour.spinCost) then
    hint (← knot ``Tour.spin_bounds)
  if (← used ``Tour.stride) || (← used ``Tour.radius) then
    hint (← knot ``Tour.radius_bounds)
  let mut prev := none
  for q in (← get).fares.toList.mergeSort do
    let j := Market.keyExpr q
    let hj := call ``Bazaar.menu_valid #[j, Market.validProof q, tru]
    if let some (p,i,hi) := prev then
      hint (← knot ``Tour.fare_gap #[i,j,hi,hj,Market.ltProof p q])
    else
      hint (← knot ``Tour.fare_base #[j,hj])
    prev := some (q,j,hj)
  if (← used ``kWeight) || ((← used ``Tour.g) && (← used ``kGeo)) then
    hint (← knot ``Tour.g_bounds)
  if (← used ``kGeo) then hint (← knot ``Tour.geo_pos)
  else if (← used ``Tour.g) then hint (← knot ``Tour.g_pos)

open Mathlib.Tactic.Linarith.SimplexAlgorithm

def contradict : M Expr := do
  let facts := (← get).facts
  let mut i := 0
  let mut rows : Std.HashMap Expr Nat := {}
  let mut entries := []
  let mut strict := []
  for f in facts do
    if f.strict then strict := i :: strict
    for s in (f.y.shift 1 (f.x.shift (-1) {}).1).1.tail do
      let j := rows.getD s.atom rows.size
      rows := rows.insert s.atom j
      entries := (j,i,s.coeff) :: entries
    i := i+1
  let A : SparseMatrix rows.size facts.size := ofValues entries
  let ws ← findPositiveVector A strict
  let some w0 := ws.find? (· > 0) | throwError "rtoll: empty certificate"
  let mut st := false
  let mut a : Acc := {}
  let mut pf := mkConst ``start
  for (f,w) in facts.zip ws do
    if w ≤ 0 then continue
    let q := w / w0
    let (b,ip) := f.x.shift (-q) a
    let (c,j) := f.y.shift q b
    pf := call ``take #[toExpr st, a.total, pf, toExpr f.strict, f.x.x, f.y.x, f.pf,
      code q, call ``Good.pos #[code q, tru], b.total, c.total, ip, j]
    st := st || f.strict
    a := c
  unless st && a.tail.isEmpty do throwError "rtoll: invalid certificate"
  return call ``stop #[pf]

def solve (goal : Expr) (hints : Array Expr) : M Expr := do
  let (d,x,y) ← comparison goal
  record (!d) y x (.bvar 0)
  hints.forM hint
  support
  let pf ← contradict
  return call ``Less.of_not #[toExpr (!d), y.x, x.x, mkLambda `h .default (less (!d) y x) pf]

open Lean.Elab Tactic

scoped syntax &"rtoll" term:max (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| rtoll $s $[[$hs,*]]?) => do
  closeMainGoalUsing `rtoll fun goal _ => do
    let e ← elabTerm s none >>= instantiateMVars
    let hints ← (hs.map (·.getElems) |>.getD #[]).mapM fun h =>
      elabTerm h none >>= instantiateMVars
    let goal ← instantiateMVars goal
    let t ← inferType e >>= instantiateMVars
    unless !(goal.hasMVar || e.hasMVar || t.hasMVar) && t.isAppOfArity ``Tour 4 do
      throwError "rtoll: expected Tour and no metavariables"
    let pf ← (solve goal hints).run' { tour := t.getAppArgs.push e }
    unless (← getPostponed).isEmpty do throwError "rtoll: unsolved universe constraint"
    return pf

end

open ZoomCalc

section
variable [Zoom] [Request] [Design] [Forecast] (s : Tour)

example : 0 < s.gy 0.1 := by rtoll s

example : s.radius 12 + s.zoomCost + s.cost3 < s.spinCost := by rtoll s

example : 2 * s.g + s.fare 3 < s.fare 4 := by rtoll s

example {x : ℝ} (h : x ≤ s.budget 0.4) :
    x + s.fare 11 + s.gy 0.2 ≤ s.budget 0.5 := by rtoll s [h]

end

/-! ## Explicit price certificates

A little shorthand when using explicit decompositions to pay a price.
`payby (rtoll s) (hx * hy - hz)` can be used essentially for

```
suffices h : Price r (x*y-z) by [algebraic equality]
exact ((hx.mul hy).mono (by rtoll s)).sub (hz.mono (by rtoll s))
```

The tactic argument is used for weakening inequalities. The expression is
a signed sum of terms that call the usual multiplication, division and
scalar multiplication lemmas (also `^2`; no sums inside). Use price
proofs as the factors. Low proofs after a division sign. Literal `2`
is shorthand for a price (or low) bound on `(2:K)`.

Also works with a `High` goal (on strictly weakening). For a `Low` goal
provide a *leading* term proving the requested lower bound (products but
no division here); the others must give strictly better prices.

One goal remains, that the decomposition gives the desired expression.
Use this in cases where a non-trivial identity is useful! Otherwise write
`payas` to match the result against the goal, as with `exact`.
-/

namespace Pay

public section
variable {A : Type} [Prices A] {p : ℝ} {x y : A}

theorem ofPrice (h : Price p x) (e : y = x) : Price p y := e ▸ h
theorem ofHigh (h : High p x) (e : y = x) : High p y := e ▸ h
theorem ofLow (h : Low p x) (e : y = x) : Low p y := e ▸ h
end

variable [Zoom]

public theorem priceSq {p} {x:K} (h : Price p x) : Price (p+p) (x^2) :=
  sq x ▸ h.mul h
public theorem lowSq {p} {x:K} (h : Low p x) : Low (p+p) (x^2) :=
  sq x ▸ h.mul h
public theorem priceTwo : Price 0 (2:K) := Price.ofNat 2
public theorem lowTwo : Low 0 (2:K) :=
  ExactPrice.one.low.of_abs_le (by norm_num)

meta section
open Lean Elab Tactic

inductive Mode where | price | high | low deriving BEq

def pick (k : Mode) (p h l : Name) : Ident :=
  mkIdent (match k with | .price => p | .high => h | .low => l)

def pn (l : Bool) (p q : Name) : Ident := mkIdent (if l then q else p)

partial def product (lo : Bool) : Term → TacticM Term
  | `(($a)) => product lo a
  | `(2) => `($(pn lo ``priceTwo ``lowTwo))
  | `($a * $b) => do
    `($(pn lo ``Price.mul ``Low.mul) $(← product lo a) $(← product lo b))
  | `($a • $b) => do
    `($(pn lo ``Price.smul ``Low.smul) $(← product lo a) $(← product lo b))
  | `($a ^ 2) => do `($(pn lo ``priceSq ``lowSq) $(← product lo a))
  | `(-$a) => do `($(pn lo ``Price.neg ``Low.neg) $(← product lo a))
  | `($a / $b) => do
    if lo then throwError "division not allowed in leading term"
    `(Price.div $(← product false a) $(← product true b))
  | t => pure t

def Mode.remain (m : Mode) : Mode := if m == .price then .price else .high

partial def tree (tac : TSyntax `tactic) (k : Mode) : Term → TacticM Term
  | `(($a)) => tree tac k a
  | `(-$a) => do
    `($(pick k ``Price.neg ``High.neg ``Low.neg) $(← tree tac k a))
  | `($a + $b) => do
    `($(pick k ``Price.add ``High.add ``Low.add) $(← tree tac k a) $(← tree tac k.remain b))
  | `($a - $b) => do
    `($(pick k ``Price.sub ``High.sub ``Low.sub) $(← tree tac k a) $(← tree tac k.remain b))
  | t => do
    let inner ← product (k == .low) t
    `($(pick k ``Price.mono ``Price.high ``Low.mono) $inner (by $tac:tactic))

def pay (relaxed : Bool) (tac : TSyntax `tactic) (t : Term) : TacticM Unit := do
  let goal ← getMainTarget
  let k ← match goal.consumeMData.headBeta.getAppFn.constName? with
    | some ``Price => pure .price
    | some ``High => pure .high
    | some ``Low => pure .low
    | _ => throwError "expected Price, High or Low goal"
  let pf ← tree tac k t
  if relaxed then
    evalTactic (← `(tactic| refine $(pick k ``ofPrice ``ofHigh ``ofLow) $pf ?_))
  else
    evalTactic (← `(tactic| exact $pf))

scoped elab &"payas" "(" tac:tactic ")" t:term : tactic => pay false tac t
scoped elab &"payby" "(" tac:tactic ")" t:term : tactic => pay true tac t

end

variable [Request] [Design] [Forecast] {s : Tour}
example (x y : K) (hx : Price 0 x) (hy : Price s.g y) : Price s.g (x*y) := by
  payas (rtoll s) hx * hy

example (x y : K) (hx : Low 0 x) (hy : Price s.g y) :
    Low 0 (y + x^2) := by
  payby (rtoll s) hx ^ 2 + hy
  rw [add_comm]

end Pay

end Toll

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
