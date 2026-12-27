module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic

/-!
Low-level expression parsing for `kraces` and `races`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

@[expose] public section
noncomputable section
namespace P

lemma intoNat_le (x y : ℕ) : x ≤ y → (x:ℝ) ≤ y := by simp
lemma outNat_le (x y : ℕ) : (x:ℝ) ≤ y → x ≤ y := by simp
lemma intoNat_lt (x y : ℕ) : x < y → (x:ℝ) < y := by simp
lemma outNat_lt (x y : ℕ) : (x:ℝ) < y → x < y := by simp
lemma intoNat_eq (x y : ℕ) : x = y → (x:ℝ) = y := by simp
lemma outNat_eq (x y : ℕ) : (x:ℝ) = y → x = y := by simp
lemma addNat (x y : ℕ) : ((x+y : ℕ):ℝ) = (x:ℝ)+y := Nat.cast_add _ _
lemma mulNat (x y : ℕ) : ((x*y : ℕ):ℝ) = (x:ℝ)*y := Nat.cast_mul _ _
lemma maxNat (x y : ℕ) : ((max x y : ℕ):ℝ) = max (x:ℝ) y := Nat.cast_max _ _
lemma minNat (x y : ℕ) : ((min x y : ℕ):ℝ) = min (x:ℝ) y := Nat.cast_min _ _
lemma powNat (x : ℕ) (y : ℕ) : ((x^y : ℕ):ℝ) = (x:ℝ)^y := Nat.cast_pow _ _

lemma intoInt_le (x y : ℤ) : x ≤ y → (x:ℝ) ≤ y := by simp
lemma outInt_le (x y : ℤ) : (x:ℝ) ≤ y → x ≤ y := by simp
lemma intoInt_lt (x y : ℤ) : x < y → (x:ℝ) < y := by simp
lemma outInt_lt (x y : ℤ) : (x:ℝ) < y → x < y := by simp
lemma intoInt_eq (x y : ℤ) : x = y → (x:ℝ) = y := by simp
lemma outInt_eq (x y : ℤ) : (x:ℝ) = y → x = y := by simp
lemma addInt (x y : ℤ) : ((x+y : ℤ):ℝ) = (x:ℝ)+y := Int.cast_add _ _
lemma mulInt (x y : ℤ) : ((x*y : ℤ):ℝ) = (x:ℝ)*y := Int.cast_mul _ _
lemma maxInt (x y : ℤ) : ((max x y : ℤ):ℝ) = max (x:ℝ) y := Int.cast_max
lemma minInt (x y : ℤ) : ((min x y : ℤ):ℝ) = min (x:ℝ) y := Int.cast_min
lemma powInt (x : ℤ) (y : ℕ) : ((x^y : ℤ):ℝ) = (x:ℝ)^y := Int.cast_pow _ _

lemma subInt (x y : ℤ) : ((x-y : ℤ):ℝ) = (x:ℝ)-y := Int.cast_sub _ _
lemma negInt (x : ℤ) : ((-x : ℤ):ℝ) = -(x:ℝ) := Int.cast_neg _
lemma natInt (x : ℕ) : ((x : ℤ):ℝ) = (x:ℝ) := Int.cast_natCast _

lemma succNat (x : ℕ) : (x.succ:ℝ) = (x:ℝ)+1 := Nat.cast_succ _

lemma real0 : (0:ℝ) = ((0 : ℕ):ℝ) := (Nat.cast_zero).symm
lemma real1 : (1:ℝ) = ((1 : ℕ):ℝ) := (Nat.cast_one).symm
lemma realOf (x : ℕ) : (x:ℝ) = (x:ℝ) := Eq.refl _


/-- False: nonnegative, true: positive. -/
def Sign (b : Bool) (x : ℝ) := if b then 0 < x else 0 ≤ x

lemma sign_nonstrict (b : Bool) (x : ℝ) (h : Sign b x) : 0 ≤ x := by
  cases b
  · exact h
  · exact (show 0 < x from h).le

lemma litNN (n : ℕ) (x : ℝ) (h : x = (n : ℝ)) : 0 ≤ x := h ▸ Nat.cast_nonneg _
lemma litPos (n : ℕ) (x : ℝ) (h : x = ((n+1 : ℕ) : ℝ)) : 0 < x :=
  h ▸ Nat.cast_pos.mpr (Nat.succ_pos n)

lemma sign_le (b : Bool) (x y : ℝ) (h : Sign b x) (e : x ≤ y) : Sign b y := by
  cases b
  · exact le_trans h e
  · exact lt_of_lt_of_le h e
lemma sign_lt (b : Bool) (x y : ℝ) (h : Sign b x) (e : x < y) : 0 < y :=
  lt_of_le_of_lt (sign_nonstrict _ _ h) e


lemma natNN (x : ℕ) : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
lemma absNN (x : ℝ) : 0 ≤ |x| := abs_nonneg x

end P
end
end

open Lean Meta Qq

public meta section

def call (n : Name) (args : Array Expr) := mkAppN (mkConst n) args
def boolE (b : Bool) := if b then mkConst ``Bool.true else mkConst ``Bool.false
def boolRefl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (boolE true)
def natE := mkRawNatLit
def intE : Int → Expr
  | .ofNat n => call ``Int.ofNat #[natE n]
  | .negSucc n => call ``Int.negSucc #[natE n]
def castN (x : Q(ℕ)) : Expr := q(($x : ℝ))
def castZ (x : Q(ℤ)) : Expr := q(($x : ℝ))
def zeroR : Expr := q((0 : ℝ))
def oneR : Expr := q((1 : ℝ))
def addR (x y : Q(ℝ)) : Expr := q($x+$y)
def mulR (x y : Q(ℝ)) : Expr := q($x*$y)
def negR (x : Q(ℝ)) : Expr := q(-$x)
def subR (x y : Q(ℝ)) : Expr := q($x-$y)
def invR (x : Q(ℝ)) : Expr := q(($x)⁻¹)
def minR (x y : Q(ℝ)) : Expr := q(min $x $y)
def maxR (x y : Q(ℝ)) : Expr := q(max $x $y)
def powRN (x : Q(ℝ)) (y : Q(ℕ)) : Expr := q($x^$y)


inductive Cmp | lt | le | eq
  deriving BEq, Inhabited, Hashable

def Cmp.pick {α : Type} (lt le eq : α) : Cmp → α
  | .lt => lt
  | .le => le
  | .eq => eq

/-- Realification of a claim. -/
structure Claim where
  cmp : Cmp
  x : Expr
  y : Expr
  into : Expr → Expr := id
  out : Expr → Expr := id

/-- Limited head cleaning; no global defeq-based atom classification. -/
def clean (x : Expr) := x.consumeMData.headBeta.consumeMData

def claim? (p : Expr) : Option Claim := do
  let p := clean p
  let mk (c : Cmp) (x y : Expr) : Option Claim :=
    let x := clean x
    let y := clean y
    let via (cast : Expr → Expr) (n m : Name) : Option Claim :=
      some ⟨c, cast x, cast y, fun h => call n #[x,y,h], fun h => call m #[x,y,h]⟩
    let t := p.getArg! 0
    if t.isConstOf ``Real then some ⟨c,x,y,id,id⟩
    else if t.isConstOf ``Nat then via castN
      (c.pick ``P.intoNat_lt ``P.intoNat_le ``P.intoNat_eq)
      (c.pick ``P.outNat_lt ``P.outNat_le ``P.outNat_eq)
    else if t.isConstOf ``Int then via castZ
      (c.pick ``P.intoInt_lt ``P.intoInt_le ``P.intoInt_eq)
      (c.pick ``P.outInt_lt ``P.outInt_le ``P.outInt_eq)
    else none
  let .app (.app _ x) y := p | none
  if p.isAppOfArity ``LE.le 4 then mk .le x y
  else if p.isAppOfArity ``LT.lt 4 then mk .lt x y
  else if p.isAppOfArity ``Eq 3 then mk .eq x y
  else if p.isAppOfArity ``GE.ge 4 then mk .le y x
  else if p.isAppOfArity ``GT.gt 4 then mk .lt y x
  else none

def lit? (x : Expr) : Option Nat :=
  let x := clean x
  if x.isAppOfArity ``OfNat.ofNat 3 then (clean x.appFn!.appArg!).rawNatLit?
  else if x.isConstOf ``Nat.zero then some 0
  else x.rawNatLit?

def natCast? (x : Expr) : Option Expr :=
  if x.isAppOfArity ``Nat.cast 3 || x.isAppOfArity ``NatCast.natCast 3 then
    some x.appArg! else none

def intCast? (x : Expr) : Option Expr :=
  if x.isAppOfArity ``Int.cast 3 || x.isAppOfArity ``IntCast.intCast 3 then
    some x.appArg! else none

/-- On a real expression: recognize numeral (possibly via nat or int cast),
plus proof of equality with nat cast. As elsewhere, assuming standard instances. -/
def litReal? (x : Expr) : Option (Nat × Expr) := do
  let x := clean x
  if let some y := natCast? x then
    let n ← lit? y
    return (n, call ``P.realOf #[natE n])
  if let some y := intCast? x then
    let n ← lit? y
    return (n, call ``P.natInt #[natE n])
  let n ← lit? x
  return (n, if n == 0 then mkConst ``P.real0 else if n == 1 then mkConst ``P.real1
    else call ``P.realOf #[natE n])

inductive Op
  | rewrite (y h : Expr)  -- use y as new input, via h : x=y
  | natSub (a b : Expr)   -- cast of tsub
  | add (x y : Expr)
  | neg (x : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | inv (x : Expr)
  | div (x y : Expr)
  | pow (x n : Expr)
  | zpow (x i : Expr)
  | rpow (x y : Expr)
  | max (x y : Expr)
  | min (x y : Expr)
  | other

/-- One-step operation (or cast-removal rewrite) on input of specified type. -/
private def homogeneous (z : Expr) (nat int : Bool) : Op := Id.run do
  let cast : Expr → Expr := if nat then castN else castZ
  let real := !nat && !int
  if !nat && z.isAppOfArity ``Neg.neg 3 then
    let x := z.appArg!
    if real then return .neg x
    return .rewrite (negR (castZ x)) (call ``P.negInt #[x])
  let .app (.app _ x) y := z | return .other
  let homo (n : Name) (pow := false) :=
    z.isAppOfArity n 6 && z.getArg! 0 == z.getArg! 2 &&
      (pow || z.getArg! 1 == z.getArg! 2)
  let mk (op : Expr → Expr → Op) (f : Expr → Expr → Expr) (n i : Name) : Op :=
    if real then op x y
    else .rewrite (f (cast x) (cast y)) (call (if nat then n else i) #[x,y])
  if homo ``HAdd.hAdd || z.isAppOfArity ``Add.add 4 then
    return mk .add addR ``P.addNat ``P.addInt
  if homo ``HMul.hMul || z.isAppOfArity ``Mul.mul 4 then
    return mk .mul mulR ``P.mulNat ``P.mulInt
  if homo ``HSub.hSub || z.isAppOfArity ``Sub.sub 4 then
    if nat then return .natSub x y
    return mk .sub subR ``P.subInt ``P.subInt
  if real && (homo ``HDiv.hDiv || z.isAppOfArity ``Div.div 4) then
    return .div x y
  if z.isAppOfArity ``Max.max 4 then
    return mk .max maxR ``P.maxNat ``P.maxInt
  if z.isAppOfArity ``Min.min 4 then
    return mk .min minR ``P.minNat ``P.minInt
  if homo ``HPow.hPow true || z.isAppOfArity ``Pow.pow 5 then
    let t := z.getArg! 1
    if t.isConstOf ``Nat then
      if real then return .pow x y
      return .rewrite (powRN (cast x) y) (call (if nat then ``P.powNat else ``P.powInt) #[x,y])
    if real then
      if t.isConstOf ``Real then return .rpow x y
      if t.isConstOf ``Int then return .zpow x y
  return .other


/-- Caller responsible for standard homogeneous instances. -/
def readOp (z : Expr) : Op := Id.run do
  let z := clean z
  if z.isAppOfArity ``Inv.inv 3 then return .inv z.appArg!
  if z.isAppOfArity ``Real.rpow 2 then return .rpow z.appFn!.appArg! z.appArg!
  if let some x := natCast? z then
    let x := clean x
    if x.isAppOfArity ``Nat.succ 1 then
      let a := x.appArg!
      return .rewrite (addR (castN a) oneR) (call ``P.succNat #[a])
    return homogeneous x true false
  if let some x := intCast? z then
    let x := clean x
    if (natCast? x).isSome || x.isAppOfArity ``Int.ofNat 1 then
      let a := x.appArg!
      return .rewrite (castN a) (call ``P.natInt #[a])
    return homogeneous x false true
  return homogeneous z false false

/-- A proof of positivity (`strict`) or nonnegativity (otherwise). -/
structure Sign where
  strict : Bool
  pf : Expr
  deriving Inhabited

def Sign.weaken (x : Expr) (s : Sign) : Expr :=
  if !s.strict then s.pf
  else call ``P.sign_nonstrict #[boolE true,x,s.pf]

def signLit? (x : Expr) : Option Sign := do
  let (n,h) ← litReal? x
  if n == 0 then return ⟨false, call ``P.litNN #[natE n,x,h]⟩
  return ⟨true, call ``P.litPos #[natE (n-1),x,h]⟩

structure PosDB where
  signs : Std.HashMap Expr Sign := ∅
  deriving Inhabited

def PosDB.collect : MetaM PosDB := do
  let mut signs : Std.HashMap Expr Sign := ∅
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    if type.hasExprMVar then continue
    let some c := claim? type | continue
    if c.cmp == .eq then continue
    if signs[c.y]?.any Sign.strict then continue
    let some s := signLit? c.x | continue
    let lt := c.cmp == .lt
    let pf := call (if lt then ``P.sign_lt else ``P.sign_le)
      #[boolE s.strict,c.x,c.y,s.pf,c.into d.toExpr]
    signs := signs.insert c.y ⟨lt || s.strict, pf⟩
  return ⟨signs⟩

/-- Fast syntactic fragment, rather than defeq search through local hyps.
Supports hypotheses in ℝ as well as e.g. `1 ≤ g` for nat g. -/
def PosDB.get? (db : PosDB) (x : Expr) : Option Sign := do
  let x := clean x
  if let some s := signLit? x then return s
  if x.isAppOfArity ``Real.exp 1 then
    return ⟨true, call ``Real.exp_pos #[x.appArg!]⟩
  if let some s := db.signs[x]? then return s
  if let some n := natCast? x then return ⟨false, call ``P.natNN #[n]⟩
  if x.isAppOfArity ``abs 4 then return ⟨false, call ``P.absNN #[x.appArg!]⟩
  none

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
