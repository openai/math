module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.Fraction

/-!
Normalization and comparison engine, for direct knob goals and use by `races`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races

public section
namespace P

lemma fracLT (x y p q : ℝ) (h : Frac (y-x) p q) (g : 0 < p) : x < y :=
  sub_pos.mp <| pos_of_mul_pos_left (h.2.symm ▸ g) h.1.le

lemma fracLE (x y p q : ℝ) (h : Frac (y-x) p q) (g : 0 ≤ p) : x ≤ y :=
  sub_nonneg.mp <| nonneg_of_mul_nonneg_left (h.2.symm ▸ g) h.1

lemma fracEQ (x y q : ℝ) (h : Frac (y-x) 0 q) : x = y :=
  (sub_eq_zero.mp (zero_eq _ _ h)).symm

lemma refl (x : ℝ) : x = x := rfl

lemma same (x y p q : ℝ) (h : Frac x p q) (g : Frac y p q) : x = y :=
  mul_right_cancel₀ h.1.ne' (h.2.trans g.2.symm)

lemma lt_le (x y : ℝ) (h : x < y) : x ≤ y := h.le
lemma eq_le (x y : ℝ) (h : x = y) : x ≤ y := h.le

lemma minLR (x y : ℝ) (h : x ≤ y) : min x y = x := min_eq_left h
lemma minRL (x y : ℝ) (h : y ≤ x) : min x y = y := min_eq_right h
lemma maxLR (x y : ℝ) (h : x ≤ y) : max x y = y := max_eq_right h
lemma maxRL (x y : ℝ) (h : y ≤ x) : max x y = x := max_eq_left h

lemma a (k : Knob) : k.a = 1 * (k.u:ℝ)⁻¹ := div _ _


lemma tsubPos (x y : ℕ) (p q : ℝ)
    (h : Frac ((x:ℝ)-y) p q) (g : 0 ≤ p) :
    Frac ((x-y:ℕ):ℝ) p q := by
  rw [Nat.cast_sub (Nat.cast_le.mp (fracLE _ _ _ _ h g))]
  exact h

lemma tsubZero (k : Knob) (x y : ℕ) (p q r : ℝ)
    (h : Frac ((x:ℝ)-y) p q) (e : -p=r) (g : 0 ≤ r) :
    Frac ((x-y:ℕ):ℝ) 0 (single k 1) := by
  have h' := neg _ _ _ _ h e
  rw [neg_sub] at h'
  apply plain
  rw [Nat.sub_eq_zero_of_le (Nat.cast_le.mp (fracLE _ _ _ _ h' g)), Nat.cast_zero]

end P
end

open Lean Meta Qq

public meta section

initialize registerTraceClass `OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races

structure Evidence where
  cmp : Cmp
  pf : Expr
  deriving Inhabited

def Evidence.le (x y : Expr) (e : Evidence) : Expr :=
  match e.cmp with
  | .le => e.pf
  | .lt => call ``P.lt_le #[x,y,e.pf]
  | .eq => call ``P.eq_le #[x,y,e.pf]

structure ScalarState where
  k : Expr
  db : PosDB
  /-- `eligible c` tests c doesn't depend on k and we may later
  obtain `P.AtLeast k c` (inside abegin). -/
  eligible : Expr → MetaM Bool
  requests : Std.HashMap Expr (Option MVarId) := ∅
  vars : Std.HashMap Expr Var := ∅
  frac : Std.HashMap Expr Frac := ∅
  signs : Std.HashMap Expr (Option Sign) := ∅
  comparisons : Std.HashMap (Expr × Expr) (Option Evidence) := ∅

abbrev ScalarM := StateRefT ScalarState MetaM

namespace Scalar

def ask (c : Expr) : ScalarM (Option Expr) := do
  if let some m? := (← get).requests[c]? then return m?.map mkMVar
  let eligible ← (← get).eligible c
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races] "largeness request: {c} (eligible: {eligible})"
  let m? ← if eligible then do
    let p := call ``P.AtLeast #[(← get).k,c]
    let h ← mkFreshExprMVar (some p) .syntheticOpaque
    pure (some h.mvarId!)
  else pure none
  modify fun s => {s with requests := s.requests.insert c m?}
  return m?.map mkMVar

def sign? (p : Poly) : ScalarM (Option Sign) := do
  if let some s := (← get).signs[p.e]? then return s
  let r ← p.sign? (← get).db ask
  modify fun s => {s with signs := s.signs.insert p.e r}
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races] "poly {p.e}, nonnegative? {r.isSome}, positive? {r.any Sign.strict}"
  return r

def atom (x : Expr) : ScalarM Frac := do
  let k := (← get).k
  if let some v := (← get).vars[x]? then return .atom k v
  let v := { id := (← get).vars.size, e := x }
  modify fun s => {s with vars := s.vars.insert x v}
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races] "atom {x}"
  return .atom k v


def witness? (a b : Frac) : ScalarM (Option Evidence) := do
  if a.p.e == b.p.e && a.q.e == b.q.e then
    return some ⟨.eq,call ``P.same #[a.x,b.x,a.p.e,a.q.e,a.pf,b.pf]⟩
  let some f := b.sub? (← get).k a | return none
  if f.p.isZero then return some ⟨.eq,call ``P.fracEQ #[a.x,b.x,f.q.e,f.pf]⟩
  let some s ← sign? f.p | return none
  let pf := call (if s.strict then ``P.fracLT else ``P.fracLE)
    #[a.x,b.x,f.p.e,f.q.e,f.pf,s.pf]
  return some ⟨if s.strict then .lt else .le, pf⟩

def posNum? (a : Frac) : ScalarM (Option Expr) := do
  if let some ⟨true,h⟩ ← sign? a.p then return some h
  if let some ⟨true,h⟩ := (← get).db.get? a.x then
    return some (call ``P.posNum (a.args ++ #[a.pf,h]))
  return none

def inv? (a : Frac) : ScalarM (Option Frac) := do
  let x := invR a.x
  if a.p.isZero then
    return some ⟨x,.zero,a.q,call ``P.invZero #[a.x,a.q.e,a.pf]⟩
  if let some h ← posNum? a then
    return some ⟨x,a.q,a.p,call ``P.invPos (a.args ++ #[a.pf,h])⟩
  let (r,e) := a.p.neg
  if let some ⟨true,h⟩ ← sign? r then
    let (s,f) := a.q.neg
    return some ⟨x,s,r,call ``P.invNeg (a.args ++ #[r.e,s.e,a.pf,e,f,h])⟩
  return none

def minmax? (z : Expr) (min : Bool) (a b : Frac) : ScalarM (Option Frac) := do
  if let some w ← witness? a b then
    let e := call (if min then ``P.minLR else ``P.maxLR)
      #[a.x,b.x,w.le a.x b.x]
    return some ((if min then a else b).via z e)
  if let some w ← witness? b a then
    let e := call (if min then ``P.minRL else ``P.maxRL)
      #[a.x,b.x,w.le b.x a.x]
    return some ((if min then b else a).via z e)
  return none

def tsub? (z x y : Expr) (a b : Frac) : ScalarM (Option Frac) := do
  let k := (← get).k
  let some f := a.sub? k b | return none
  if let some s ← sign? f.p then
    return some ⟨z,f.p,f.q,
      call ``P.tsubPos #[x,y,f.p.e,f.q.e,f.pf,s.weaken f.p.e]⟩
  let (r,e) := f.p.neg
  if let some s ← sign? r then
    return some ⟨z,.zero,.one k,
      call ``P.tsubZero #[k,x,y,f.p.e,f.q.e,r.e,f.pf,e,s.weaken r.e]⟩
  return none

def powRZ (x : Q(ℝ)) (i : Q(ℤ)) : Expr := q($x ^ $i)


/-- Rewrite zpow over cast, literal, or negated exponent. -/
def zpow? (x i : Expr) : Option (Expr × Expr) := do
  let i := clean i
  if i.isAppOfArity ``Neg.neg 3 then
    return (invR (powRZ x i.appArg!), call ``P.zpowNeg #[x,i.appArg!])
  let n ← if (natCast? i).isSome || i.isAppOfArity ``Int.ofNat 1 then
    some i.appArg!
  else (lit? i).map natE
  return (powRN x n, call ``P.zpowNat #[x,n])

partial def parse (x : Expr) : ScalarM Frac := Core.withIncRecDepth do
  let z := clean x
  if let some f := (← get).frac[z]? then return {f with x := x}
  Core.checkSystem "kraces"
  let f ← match ← go z with
    | some f => pure f
    | none => atom z
  modify fun s => {s with frac := s.frac.insert z f}
  return {f with x := x}
where
  go (z : Expr) : ScalarM (Option Frac) := do
    let k := (← get).k
    if let some f := Frac.literal? k z then return some f
    if let some x := natCast? z then
      if clean x == call ``Knob.u #[k] then return some (.knob k)
    if z == call ``Knob.a #[k] then
      let f ← parse (mulR oneR (invR (castN (call ``Knob.u #[k]))))
      return some (f.via z (call ``P.a #[k]))
    match readOp z with
    | .rewrite y h =>
      return some ((← parse y).via z h)
    | .natSub x y =>
      tsub? z x y (← parse (castN x)) (← parse (castN y))
    | .add x y => return (← parse x).add? k (← parse y)
    | .sub x y => return (← parse x).sub? k (← parse y)
    | .mul x y => return (← parse x).mul? (← parse y)
    | .neg x => return some (← parse x).neg
    | .inv x => inv? (← parse x)
    | .div x y =>
      let f ← parse (mulR x (invR y))
      return some (f.via z (call ``P.div #[x,y]))
    | .pow x n =>
      let some i := lit? n | return none
      return (← parse x).pow? k i
    | .zpow x i =>
      let some (y,h) := zpow? x i | return none
      return some ((← parse y).via z h)
    | .min x y => minmax? z true (← parse x) (← parse y)
    | .max x y => minmax? z false (← parse x) (← parse y)
    | .rpow .. | .other => return none

/-- Try `x ≤ y`, reporting strict inequality/equality if known. -/
def compare? (x y : Expr) : ScalarM (Option Evidence) := do
  if x == y then return some ⟨.eq, call ``P.refl #[x]⟩
  if let some r := (← get).comparisons[(x,y)]? then return r
  let r ← witness? (← parse x) (← parse y)
  modify fun s => {s with comparisons := s.comparisons.insert (x,y) r}
  trace[OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races] "knob comparison {x} ≤ {y}: {label r}"
  return r
where
  label : Option Evidence → String
    | none => "?"
    | some e => e.cmp.pick "<" "≤" "="

def solve (c : Claim) : ScalarM Expr := do
  if let some w ← compare? c.x c.y then
    if w.cmp == c.cmp then return c.out w.pf
    if c.cmp == .le then return c.out (w.le c.x c.y)
  throwError "knob comparison failed (`set_option trace.OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races.races true` for details)"

end Scalar
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Races
