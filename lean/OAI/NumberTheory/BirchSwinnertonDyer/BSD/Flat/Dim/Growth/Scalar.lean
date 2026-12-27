module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Signs
import Mathlib.Tactic.Positivity

/-! Arithmetic over the coefficients for `grow`. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth

namespace P

public section

lemma normPowNum (x : ℚ) (k : ℕ) (a : ℤ) (b : ℕ) (e : ℤ) (f : ℕ)
    (h : x = num a b)
    (p : decide (a^k * (f+1) = e * ((b:ℤ)+1)^k) = true) :
    x^k = num e f := by
  rw [h, num, num, div_pow, div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast of_decide_eq_true p

lemma sciTrue (m k : ℕ) (e : ℤ) (f : ℕ)
    (h : decide ((m:ℤ) * (f+1) = e * 10^k) = true) :
    OfScientific.ofScientific m true k = num e f := by
  rw [_root_.Rat.ofScientific_def_eq_ite, _root_.ite_eq_left rfl, num,
    div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast of_decide_eq_true h

lemma sciFalse (m k e : ℕ) (h : decide (m * 10^k = e) = true) :
    OfScientific.ofScientific m false k = num e 0 := by
  rw [← of_decide_eq_true h]
  simp [_root_.Rat.ofScientific_def_eq_ite, num]

-- Native casts.
lemma ofIntNat (x : ℕ) (a : ℚ) (h : (x:ℚ) = a) :
    ((x:ℤ):ℚ) = a := by simpa using h

lemma ofIntLit (x : ℕ) : ((x:ℤ):ℚ) = num (Int.ofNat x) 0 := by simp [num]

lemma normAddN (x y : ℕ) (a b c : ℚ)
    (h : (x:ℚ)=a) (i : (y:ℚ)=b) (p : a+b=c) :
    ((x+y:ℕ):ℚ)=c := by push_cast; rw [h,i,p]
lemma normMulN (x y : ℕ) (a b c : ℚ)
    (h : (x:ℚ)=a) (i : (y:ℚ)=b) (p : a*b=c) :
    ((x*y:ℕ):ℚ)=c := by push_cast; rw [h,i,p]
lemma normPowN (x : ℕ) (k : ℕ) (c : ℚ)
    (p : (x:ℚ)^k=c) : ((x^k:ℕ):ℚ)=c := by push_cast; rw [p]
lemma normAddZ (x y : ℤ) (a b c : ℚ)
    (h : (x:ℚ)=a) (i : (y:ℚ)=b) (p : a+b=c) :
    ((x+y:ℤ):ℚ)=c := by push_cast; rw [h,i,p]
lemma normMulZ (x y : ℤ) (a b c : ℚ)
    (h : (x:ℚ)=a) (i : (y:ℚ)=b) (p : a*b=c) :
    ((x*y:ℤ):ℚ)=c := by push_cast; rw [h,i,p]
lemma normSubZ (x y : ℤ) (a b c : ℚ)
    (h : (x:ℚ)=a) (i : (y:ℚ)=b) (p : a-b=c) :
    ((x-y:ℤ):ℚ)=c := by push_cast; rw [h,i,p]
lemma normPowZ (x : ℤ) (k : ℕ) (c : ℚ)
    (p : (x:ℚ)^k=c) : ((x^k:ℤ):ℚ)=c := by push_cast; rw [p]
lemma normNegZ (x : ℤ) (a b : ℚ) (h : (x:ℚ)=a) (p : -a=b) :
    ((-x:ℤ):ℚ)=b := by push_cast; rw [h,p]

-- Coerce comparisons; strengthen strict inequalities on ℕ/ℤ.
lemma hyp (x y a b c : ℚ) (h : x=a) (i : y=b) (p : b-a=c) (e : x ≤ y) :
    Sign false c := by
  change 0 ≤ _
  rw [← p,← h,← i]
  exact sub_nonneg.mpr e

lemma hypS (x y a b c : ℚ) (h : x=a) (i : y=b) (p : b-a=c) (e : x < y) :
    Sign true c := by
  change 0 < _
  rw [← p,← h,← i]
  exact sub_pos.mpr e
lemma eqLN (x y : ℕ) (e : x=y) : (x:ℚ) ≤ y := by rw [e]
lemma eqRN (x y : ℕ) (e : x=y) : (y:ℚ) ≤ x := by rw [e]
lemma leN (x y : ℕ) (e : x≤y) : (x:ℚ) ≤ y := by exact_mod_cast e
lemma ltN (x y : ℕ) (a b c d : ℚ)
    (h : (x:ℚ)=a) (i : (y:ℚ)=b) (p : b-a=c) (q : c-num 1 0=d) (e : x<y) :
    Sign false d := by
  change 0 ≤ _
  rw [← q,← p,← h,← i,num_one, sub_nonneg, le_sub_iff_add_le']
  exact_mod_cast (show x+1≤y by omega)
lemma eqLZ (x y : ℤ) (e : x=y) : (x:ℚ) ≤ y := by rw [e]
lemma eqRZ (x y : ℤ) (e : x=y) : (y:ℚ) ≤ x := by rw [e]
lemma leZ (x y : ℤ) (e : x≤y) : (x:ℚ) ≤ y := by exact_mod_cast e
lemma ltZ (x y : ℤ) (a b c d : ℚ)
    (h : (x:ℚ)=a) (i : (y:ℚ)=b) (p : b-a=c) (q : c-num 1 0=d) (e : x<y) :
    Sign false d := by
  change 0 ≤ _
  rw [← q,← p,← h,← i,num_one, sub_nonneg, le_sub_iff_add_le']
  exact_mod_cast (show x+1≤y by omega)
lemma eqLQ (x y : ℚ) (e : x=y) : (x:ℚ) ≤ y := by rw [e]
lemma eqRQ (x y : ℚ) (e : x=y) : (y:ℚ) ≤ x := by rw [e]

lemma nonnegN (x : ℕ) (a : ℚ) (h : (x:ℚ)=a) : Sign false a := by
  change 0 ≤ _
  rw [← h]; positivity

lemma one_le_powN (x k : ℕ) (a b : ℚ) (h : ((x^k:ℕ):ℚ)=a)
    (p : a-num 1 0=b) (e : decide (0<x) = true) :
    Sign false b := by
  change 0 ≤ _
  rw [← p,num_one,← h,sub_nonneg]
  exact_mod_cast Nat.one_le_pow _ _ (of_decide_eq_true e)

-- Scalar constructors needed in the asymptotic solver.
@[expose] def maxQ := max (α := ℚ)
@[expose] def invQ (x : ℚ) := x⁻¹

lemma maxL (x y a b : ℚ) (h : maxQ x y = a) (p : a-x=b) : Sign false b :=
  (show 0 ≤ b by rw [← p, ← h]; exact sub_nonneg.mpr (le_max_left ..))
lemma maxR (x y a b : ℚ) (h : maxQ x y = a) (p : a-y=b) : Sign false b :=
  (show 0 ≤ b by rw [← p, ← h]; exact sub_nonneg.mpr (le_max_right ..))

@[expose] def castN (x : ℕ) : ℚ := x
@[expose] def castZ (x : ℤ) : ℚ := x

end
end P

open Lean

public meta section

inductive SortTag | nat | int | rat
  deriving BEq, Hashable, Inhabited

def SortTag.cast (x : Expr) : SortTag → Expr
 | .nat => call ``P.castN #[x]
 | .int => call ``P.castZ #[x]
 | .rat => x

def SortTag.of? (α : Expr) : Option SortTag :=
  if α.isConstOf ``Nat then some .nat
  else if α.isConstOf ``Int then some .int
  else if α.isConstOf ``Rat then some .rat
  else none

def SortTag.pick (qn zn nn : Name) : SortTag → Name
 | .nat => nn
 | .int => zn
 | .rat => qn

structure Scalars where
  atoms : Std.HashMap Expr Var := {}
  signs : Signs := {}
  cache : Std.HashMap (SortTag × Expr) (Poly × Expr) := {}

abbrev ScalarM := StateRefT Scalars MetaM

def atom (x : Expr) : ScalarM (Poly × Expr) := do
  if let some v := (← get).atoms[x]? then return Poly.ofVar v
  let v := { idx := (← get).atoms.size, e := x }
  modify fun s => {s with atoms := s.atoms.insert x v}
  return Poly.ofVar v

def addRow (r : Row) : ScalarM Unit :=
  modify fun s => {s with signs := s.signs.add r}

def sign? (p : Poly) (strict : Bool) : ScalarM (Option Expr) := do
  let (r, signs) ← (← get).signs.lookup p strict
  modify fun s => {s with signs}
  return r

/-- max overbound; `x ≤ result, y ≤ result` retrievable by sign solver. -/
def polyMax (x y : Poly) : ScalarM Poly := do
  if (← sign? (x.sub y).1 false).isSome then return x
  if (← sign? (y.sub x).1 false).isSome then return y
  let (a,h) ← atom (call ``P.maxQ #[x.e,y.e])
  for (z,n) in [(x,``P.maxL),(y,``P.maxR)] do
    let (b,p) := a.sub z
    addRow ⟨b,false,call n #[x.e,y.e,a.e,b.e,h,p]⟩
  return a

def polyInv (x : Poly) : ScalarM (Poly × Expr) := do
  if let some c := x.val? then return (.cn c⁻¹, Poly.invNum c)
  atom (call ``P.invQ #[x.e])


def lit? (x : Expr) : Option Nat :=
  if x.isAppOfArity ``OfNat.ofNat 3 then x.appFn!.appArg!.rawNatLit?
  else if x.isConstOf ``Nat.zero then some 0
  else x.rawNatLit?

def powArgs? (x : Expr) : Option (Expr × Expr) :=
  if (x.isAppOfArity ``HPow.hPow 6 || x.isAppOfArity ``Pow.pow 5) &&
      (x.getArg! 1).isConstOf ``Nat then some (x.appFn!.appArg!, x.appArg!)
  else none

private def powNum? (u : SortTag) (x k : Expr) (a : Poly) (h : Expr) :
    Option (Poly × Expr) := do
  let n ← lit? k
  guard (n ≤ 1024)
  let q ← a.val?
  guard (n * (max q.num.natAbs q.den).log2 < 8192)
  let r := q ^ n
  let pf := call ``P.normPowNum
    (#[u.cast x,k] ++ numArgs q ++ numArgs r ++ #[h,boolProof])
  if u == .rat then return (.cn r, pf)
  return (.cn r, call (if u == .nat then ``P.normPowN else ``P.normPowZ)
    #[x,k,num r,pf])

private def parseInv (x : Expr) (a : Poly) (h : Expr) : ScalarM (Poly × Expr) := do
  let (b,k) ← polyInv a
  return (b, call ``P.normInv #[x,a.e,b.e,h,k])

/--
Parse coefficients. Assumes standard operations, instances & argument types.
Prefer syntactically visible arithmetic. Unrecognized subexpressions are atoms.
-/
partial def parseScalar (u : SortTag) (z : Expr) : ScalarM (Poly × Expr) :=
  Core.withIncRecDepth do
  if let some r := (← get).cache[(u,z)]? then return r
  Core.checkSystem "grow scalar"
  let r ← go
  let (p,h) ← if r.1.reasonable then pure r else atom (u.cast z)
  modify fun s => {s with cache := s.cache.insert (u,z) (p,h)}
  if u == .nat && p.val?.isNone then
    addRow ⟨p,false,call ``P.nonnegN #[z,p.e,h]⟩
    if let some (x,k) := powArgs? z then
      if let some n := lit? x then
        if n != 0 then
          let (q,e) := p.sub 1
          addRow ⟨q,false,call ``P.one_le_powN #[x,k,p.e,q.e,h,e,boolProof]⟩
  return (p,h)
where
  go : ScalarM (Poly × Expr) := do
    if let some n := lit? z then
      return (.cn n, call (if u == .int then ``P.ofIntLit else ``P.ofNat) #[mkRawNatLit n])
    let natCast := z.isAppOfArity ``Nat.cast 3 || z.isAppOfArity ``NatCast.natCast 3
    if u == .rat then
      if natCast then return ← parseScalar .nat z.appArg!
      if z.isAppOfArity ``Int.cast 3 || z.isAppOfArity ``IntCast.intCast 3 then
        return ← parseScalar .int z.appArg!
      if z.isAppOfArity ``OfScientific.ofScientific 5 then
        let m := z.getArg! 2
        let b := z.getArg! 3
        let k := z.getArg! 4
        if let (some x, some n) := (lit? m, lit? k) then
          if n ≤ 1024 && b.isConstOf ``Bool.true then
            let q : Rat := x / 10^n
            return (.cn q, call ``P.sciTrue (#[m,k] ++ numArgs q ++ #[boolProof]))
          if n ≤ 1024 && b.isConstOf ``Bool.false then
            let y := x * Nat.pow 10 n
            return (.cn y, call ``P.sciFalse #[m,k,mkRawNatLit y,boolProof])
    if u == .int && (natCast || z.isAppOfArity ``Int.ofNat 1) then
      let x := z.appArg!
      let (a,h) ← parseScalar .nat x
      return (a, call ``P.ofIntNat #[x,a.e,h])
    if let some (x,k) := powArgs? z then
      if (lit? k).isSome then
        let (a,h) ← parseScalar u x
        if let some r := powNum? u x k a h then return r
    if u != .nat && z.isAppOfArity ``Neg.neg 3 then
      let x := z.appArg!
      let (a,h) ← parseScalar u x
      let (b,p) := a.neg
      let n := if u == .rat then ``P.normNeg else ``P.normNegZ
      return (b, call n #[x,a.e,b.e,h,p])
    if u == .rat && z.isAppOfArity ``Inv.inv 3 then
      let x := z.appArg!
      let (a,h) ← parseScalar u x
      return ← parseInv x a h
    let add := z.isAppOfArity ``HAdd.hAdd 6
    let sub := u != .nat && z.isAppOfArity ``HSub.hSub 6
    let mul := z.isAppOfArity ``HMul.hMul 6
    let div := u == .rat && z.isAppOfArity ``HDiv.hDiv 6
    if add || sub || mul || div then
      let x := z.appFn!.appArg!
      let y := z.appArg!
      let (a,h) ← parseScalar u x
      let (b,k) ← parseScalar u y
      let (b,k) ← if div then parseInv y b k else pure (b,k)
      if add || sub || a.terms.length * b.terms.length ≤ 128 then
        let (c,p) := if add then a.add b else if sub then a.sub b else a.mul b
        let n := if add then u.pick ``P.normAdd ``P.normAddZ ``P.normAddN
                 else if mul then u.pick ``P.normMul ``P.normMulZ ``P.normMulN
                 else if div then ``P.normDiv
                 else if u == .int then ``P.normSubZ else ``P.normSub
        return (c, call n #[x,y,a.e,b.e,c.e,h,k,p])
    atom (u.cast z)

/-- Register comparison hypothesis. `eq` means equality, else `strict`
means < and otherwise ≤. -/
def hypScalar (u : SortTag) (x y : Expr) (eq strict : Bool) (pf : Expr) :
    ScalarM Unit := do
  let (a,h) ← parseScalar u x
  let (b,i) ← parseScalar u y
  let (c,p) := b.sub a
  let args := #[u.cast x,u.cast y,a.e,b.e,c.e,h,i,p]
  if eq then
    let l := call (u.pick ``P.eqLQ ``P.eqLZ ``P.eqLN) #[x,y,pf]
    addRow ⟨c,false,call ``P.hyp (args.push l)⟩
    let r := call (u.pick ``P.eqRQ ``P.eqRZ ``P.eqRN) #[x,y,pf]
    let (d,k) := a.sub b
    addRow ⟨d,false,call ``P.hyp #[u.cast y,u.cast x,b.e,a.e,d.e,i,h,k,r]⟩
  else if !strict then
    let l := if u == .rat then pf else
      call (if u == .nat then ``P.leN else ``P.leZ) #[x,y,pf]
    addRow ⟨c,false,call ``P.hyp (args.push l)⟩
  else if u == .rat then
    addRow ⟨c,true,call ``P.hypS (args.push pf)⟩
  else
    let n := if u == .nat then ``P.ltN else ``P.ltZ
    let (d,q) := c.sub 1
    addRow ⟨d,false,call n #[x,y,a.e,b.e,c.e,d.e,h,i,p,q,pf]⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth
