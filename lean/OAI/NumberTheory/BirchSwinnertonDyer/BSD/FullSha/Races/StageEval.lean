module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.IntervalPower
import Mathlib.Algebra.Order.Floor.Semifield

/-!
Parsing expressions, atoms and hints for `races`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

public section
namespace I


lemma nat_sub (x y : ℕ) : ((x-y : ℕ):ℝ) = max ((x:ℝ)-y) 0 := by
  rcases le_total y x with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

lemma to_nat (x : ℤ) : (x.toNat:ℝ) = max (x:ℝ) 0 := by
  rw [← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
lemma nat_abs (x : ℤ) : (x.natAbs:ℝ) = |(x:ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
lemma int_abs (x : ℤ) : ((|x|:ℤ):ℝ) = |(x:ℝ)| := Int.cast_abs

lemma floor_N (x : ℝ) : (⌊x⌋₊:ℝ) = (⌊x⌋.toNat:ℝ) := by rw [Int.floor_toNat]
lemma ceil_N (x : ℝ) : (⌈x⌉₊:ℝ) = (⌈x⌉.toNat:ℝ) := by rw [Int.ceil_toNat]
lemma div_N (x y : ℕ) : ((x/y : ℕ):ℝ) = (⌊(x:ℝ)/y⌋₊:ℝ) := by rw [Nat.floor_div_eq_div]


lemma floor_up (x : ℝ) : (⌊x⌋:ℝ) ≤ x := Int.floor_le x
lemma floor_dn (x : ℝ) : x - 1 ≤ (⌊x⌋:ℝ) := (Int.sub_one_lt_floor x).le
lemma floor_nn (x : ℝ) (h : 0 ≤ x) : 0 ≤ (⌊x⌋:ℝ) :=
  Int.cast_nonneg (Int.floor_nonneg.mpr h)

lemma ceil_up (x : ℝ) : (⌈x⌉:ℝ) ≤ x+1 := (Int.ceil_lt_add_one x).le
lemma ceil_dn (x : ℝ) : x ≤ (⌈x⌉:ℝ) := Int.le_ceil x
lemma ceil_np (x : ℝ) (h : x ≤ 0) : (⌈x⌉:ℝ) ≤ 0 :=
  Int.cast_nonpos.mpr (Int.ceil_nonpos.mpr h)

lemma sqrt_via_max (x : ℝ) : √x = max x 0 ^ (1/2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h,Real.sqrt_eq_zero_of_nonpos h,Real.sqrt_zero]

lemma pow_via (x : ℝ) (n : ℕ) : x ^ n = x ^ (n:ℝ) := (Real.rpow_natCast ..).symm
lemma zpow_via (x : ℝ) (n : ℤ) : x ^ n = x ^ (n:ℝ) := (Real.rpow_intCast ..).symm

lemma L (k : Knob) (s : Stage k) : s.L = Real.log s.P ^ (0.01:ℝ) := rfl
lemma θ (k : Knob) (s : Stage k) : s.θ = s.P ^ ((0.6:ℝ)-k.a) := rfl


lemma pos_log (x : ℝ) (h : 1 < x) : 0 < Real.log x := Real.log_pos h
lemma neg_pos' (x : ℝ) (h : x < 0) : 0 < -x := neg_pos.mpr h
lemma via_neg (x : ℝ) : x = - -x := (neg_neg x).symm
lemma le_abs (x : ℝ) : x ≤ |x| := le_abs_self _
lemma neg_le_abs' (x : ℝ) : -x ≤ |x| := neg_le_abs _

lemma pos_nat (x : ℕ) (h : 0 < (x:ℝ)) : (1:ℝ) ≤ x := by
  exact_mod_cast (show 1 ≤ x from Nat.cast_pos.mp h)
lemma pos_int (x : ℤ) (h : 0 < (x:ℝ)) : (1:ℝ) ≤ x := by
  have : 0 < x := by exact_mod_cast h
  exact_mod_cast (show 1 ≤ x by omega)
end I
end

open Lean Meta Qq

public meta section

def abs? (x : Expr) : Option Expr :=
  if x.isAppOfArity ``abs 4 then some x.appArg! else none

def independent (x : Expr) : StageM Bool := do
  let c := (← get).cutoff
  (Lean.collectFVars {} x).fvarIds.allM fun y => do return (← y.getDecl).index < c

namespace Box


private def cUp (p : Pt) (x : Expr) : Cert :=
  ⟨.hi (.constant p x), call ``Mag.const_hi #[p.k,p.s,x]⟩

private def cBoth (p : Pt) (x : Expr) : Box :=
  ⟨x, some (cUp p x), some (cUp p (negR x))⟩

private def cPos (p : Pt) (x h : Expr) : Box :=
  ⟨x, some (cUp p x),
    some ⟨.lo (.constant p x), call ``Mag.const_lo #[p.k,p.s,x,h]⟩⟩

private def cNeg (p : Pt) (x h : Expr) : Box :=
  via x (call ``I.via_neg #[x]) (cPos p (negR x) (call ``I.neg_pos' #[x,h])).neg

private def pointSign (p : Pt) (x : Expr) (s : Sign) : Box := Id.run do
  if s.strict then
    if let some y := natCast? x then
      return ⟨x,none,(one p).lower x (call ``I.pos_nat #[y,s.pf])⟩
    if let some y := intCast? x then
      return ⟨x,none,(one p).lower x (call ``I.pos_int #[y,s.pf])⟩
  return nn x (s.weaken x)


/-- Independent of the stage: can use the expression itself in
amplitudes, and a strict sign gives a bound away from zero. -/
private def withConstant (a : Box) (p : Pt) (s? : Option Sign) : StageM Box := do
  let x := a.x
  let mut a := a
  if let some s := s? then
    if s.strict then return ← (cPos p x s.pf).better a
    a ← a.better (nn x s.pf)
  if a.zero?.isSome then return a
  if let some h := a.pos? then return ← (cPos p x h).better a
  if let some h := a.neg? then return ← (cNeg p x h).better a
  if x.isAppOfArity ``Real.log 1 then
    let y := x.appArg!
    if let some ⟨.lt,h⟩ ← Scalar.compare? oneR y then
      return ← (cPos p x (call ``I.pos_log #[y,h])).better a
  match ← Scalar.compare? zeroR x with
  | some ⟨.lt,h⟩ => (cPos p x h).better a
  | some ⟨.eq,h⟩ => (via x (eqSymm zeroR x h) zero).better a
  | some ⟨.le,h⟩ => (cBoth p x).better (← a.better (nn x h))
  | none =>
    match ← Scalar.compare? x zeroR with
    | some ⟨.lt,h⟩ => (cNeg p x h).better a
    | some ⟨.eq,h⟩ => (via x h zero).better a
    | some ⟨.le,h⟩ => (cBoth p x).better (← a.better ⟨x,some ⟨.zero,h⟩,none⟩)
    | none => (cBoth p x).better a


def boost (b : Box) : StageM Box := do
  let x := b.x
  let p := (← get).pt
  let s? := (← getThe ScalarState).db.get? x
  let mut a := b
  if let some h := (← get).hints[x]? then a ← a.better h
  if ← independent x then
    a.withConstant p s?
  else if let some s := s? then a.better (pointSign p x s)
  else return a

def floor (z : Expr) (a : Box) : StageM Box := do
  let b ← a.sub (one (← get).pt)
  let v : Box := ⟨z, a.upper z (call ``I.floor_up #[a.x]), b.lower z (call ``I.floor_dn #[a.x])⟩
  if let some h := a.nn? then v.better (nn z (call ``I.floor_nn #[a.x,h]))
  else return v

def ceil (z : Expr) (a : Box) : StageM Box := do
  let b ← a.add (one (← get).pt)
  let v : Box := ⟨z, b.upper z (call ``I.ceil_up #[a.x]), a.lower z (call ``I.ceil_dn #[a.x])⟩
  if let some h := a.np? then v.better ⟨z,some ⟨.zero,call ``I.ceil_np #[a.x,h]⟩,none⟩
  else return v

end Box


namespace Eval

private def label : Option Cert → MessageData
  | none => "?"
  | some c =>
    match c.tip with
    | .zero => "0"
    | .hi m => m!"+{m.g.e}"
    | .lo m => m!"-{m.g.e}"

/-- Floor/ceil application to a real. -/
private def rounding (x : Expr) (fn : Name) : Bool :=
  x.isAppOfArity fn 5 && (x.getArg! 0).isConstOf ``Real

private def natDiv (x : Expr) : Bool :=
  (x.isAppOfArity ``HDiv.hDiv 6 &&
    (x.getArg! 0).isConstOf ``Nat && (x.getArg! 1).isConstOf ``Nat) ||
  x.isAppOfArity ``Div.div 4 || x.isAppOfArity ``Nat.div 2

/-- Analyze expression x (real), caching at each node. -/
partial def parse (x : Expr) : StageM Box := Core.withIncRecDepth do
  let z := clean x
  if let some b := (← get).memo[z]? then return {b with x}
  Core.checkSystem "races"
  let b ← go z
  -- May have minor defeq adjustments to outer operation
  let b ← ({b with x := z} : Box).boost
  modify fun st => {st with memo := st.memo.insert z b}
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races] "bounds on {z}: {label b.up}; neg: {label b.dn}"
  return {b with x}
where
  viaLemma (z : Expr) (thm : Name) (args : Array Expr) : StageM Box := do
    let body := (← getConstInfo thm).type.getForallBody
    let y := body.appArg!.instantiateRev args
    return Box.via z (call thm args) (← parse y)


  go (z : Expr) : StageM Box := do
    match readOp z with
    | .rewrite y h => return Box.via z h (← parse y)
    | .natSub x y => viaLemma z ``I.nat_sub #[x,y]
    | .add x y => (← parse x).add (← parse y)
    | .sub x y => (← parse x).sub (← parse y)
    | .neg x => return (← parse x).neg
    | .mul x y => (← parse x).mul (← parse y)
    | .inv x => (← parse x).inv
    | .div x y => viaLemma z ``P.div #[x,y]
    | .max x y => (← parse x).max (← parse y)
    | .min x y => (← parse x).min (← parse y)
    | .pow x n => viaLemma z ``I.pow_via #[x,n]
    | .zpow x n => viaLemma z ``I.zpow_via #[x,n]
    | .rpow x t =>
      unless ← independent t do return .unknown z
      (← parse x).rpow (← parse (absR x)) t
    | .other => more z (← get).pt

  more (z : Expr) (p : Pt) : StageM Box := do
    if let some x := natCast? z then return ← nat z (clean x) p
    if let some x := intCast? z then return ← int z (clean x)
    if let some x := abs? z then return ← (← parse x).abs
    if z.isAppOfArity ``Real.sqrt 1 then
      return ← viaLemma z ``I.sqrt_via_max #[z.appArg!]
    let args := #[p.k,p.s]
    let base := call ``Stage.P args
    if z == base then
      return .exactMag z ⟨p,.leaf oneR zeroR,mkConst ``Mag.Amp.one⟩ (call ``Mag.exact_P args)
    if z.isAppOfArity ``Real.log 1 then
      let x := z.appArg!
      if clean x == base then
        return .exactMag z ⟨p,.leaf zeroR oneR,mkConst ``Mag.Amp.one⟩ (call ``Mag.exact_log args)
      return ← Box.log x (← parse (absR x))
    if z == call ``Stage.L args then return ← viaLemma z ``I.L args
    if z == call ``Stage.θ args then return ← viaLemma z ``I.θ args
    return .unknown z

  int (z x : Expr) : StageM Box := do
    if rounding x ``Int.floor then Box.floor z (← parse x.appArg!)
    else if rounding x ``Int.ceil then Box.ceil z (← parse x.appArg!)
    else if let some y := abs? x then viaLemma z ``I.int_abs #[y]
    else return .unknown z

  nat (z x : Expr) (p : Pt) : StageM Box := do
    if rounding x ``Nat.floor then return ← viaLemma z ``I.floor_N #[x.appArg!]
    if rounding x ``Nat.ceil then return ← viaLemma z ``I.ceil_N #[x.appArg!]
    if natDiv x then return ← viaLemma z ``I.div_N #[x.appFn!.appArg!,x.appArg!]
    if x.isAppOfArity ``Int.toNat 1 then return ← viaLemma z ``I.to_nat #[x.appArg!]
    if x.isAppOfArity ``Int.natAbs 1 then return ← viaLemma z ``I.nat_abs #[x.appArg!]
    let args := #[p.k,p.s]
    if x == call ``Stage.n args then return ← viaLemma z ``Stage.cast_n args
    if x == call ``Stage.r args then return ← viaLemma z ``Stage.cast_r args
    if x == call ``Stage.base args then return ← viaLemma z ``Stage.cast_base args
    if x == call ``Stage.m args then return ← viaLemma z ``Stage.cast_m args
    if x == call ``Stage.D args then return ← viaLemma z ``Stage.cast_D args
    if x == call ``Stage.W args then return ← viaLemma z ``Stage.cast_W args
    if let .app f i := x then
      if f == call ``Stage.pow args then return ← viaLemma z ``Stage.cast_pow (args.push i)
      if f == call ``Stage.dy args then return ← viaLemma z ``Stage.cast_dy (args.push i)
    return .unknown z

private def insert (b : Box) : StageM Unit := do
  let x := clean b.x
  let mut b := {b with x}
  if let some old := (← get).hints[x]? then
    b ← old.better b
  modify fun st => {st with hints := st.hints.insert x b}

private def hint (b : Box) : StageM Unit := do
  insert b
  -- One step of propagation from a hint about |x| or -x
  if let some x := abs? b.x then
    insert ⟨x,b.upper x (call ``I.le_abs #[x]),b.upper (negR x) (call ``I.neg_le_abs' #[x])⟩
  if b.x.isAppOfArity ``Neg.neg 3 then
    let x := b.x.appArg!
    insert (Box.via x (call ``I.via_neg #[x]) b.neg)

/-- Accept a hint. Uses bounds from previous hints to obtain new ones,
then invalidates cache of bounds. -/
def accept (c : Claim) (pf : Expr) : StageM Unit := do
  let x := c.x
  let y := c.y
  let a ← parse x
  let b ← parse y
  let p := c.into pf
  if c.cmp == .eq then
    hint (b.via x p)
    hint (a.via y (eqSymm x y p))
  else
    let h := Evidence.le x y ⟨c.cmp,p⟩
    hint ⟨x,b.upper x h,none⟩
    hint ⟨y,none,a.lower y h⟩
  modify fun st => {st with memo := ∅}

end Eval
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
