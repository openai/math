module

public import OAI.NumberTheory.Beal.Numerics.Exp
public meta import OAI.NumberTheory.Beal.Numerics.Exp

/-!
`beal_num`: small numerical inequalities in ℝ via interval certificates.
-/

public meta section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Numerics

open Lean Meta

private structure Res where
  iv : I
  pf : Expr

private def quoteInt : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

private def quoteQ (a : Q) : Expr :=
  mkApp2 (mkConst ``Q.mk) (quoteInt a.n) (mkRawNatLit a.d)

private def quoteI (a : I) : Expr :=
  mkApp2 (mkConst ``I.mk) (quoteQ a.l) (quoteQ a.u)

private def truePf : Expr :=
  mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- We use 72 squarings, enough for typical 12-decimal goals. -/
private def steps : Nat := 72

private def precision (size : Nat) : MetaM Nat := do
  if size > 2048 then throwError "beal_num: exp/log argument too extreme"
  return 2 ^ (170 + 2*size) - 1

private def magnitude (a : Q) : Nat := a.n.natAbs / a.den + 1
private def logMagnitude (a : Q) : Nat :=
  ((a.n.natAbs.log2 : Int) - a.den.log2).natAbs + 2

private def doExp (x : Expr) (r : Res) : MetaM Res := do
  let a := r.iv
  let p ← precision (max (magnitude a.l) (magnitude a.u))
  unless a.expOK steps p do throwError "beal_num: exp inversion failed"
  return ⟨a.exp steps p, mkAppN (mkConst ``P.exp)
    #[quoteI a, x, r.pf, mkRawNatLit steps, mkRawNatLit p, truePf]⟩

private def bisectLog (size : Nat) (test : Q → Bool) (left : Bool) : Q := Id.run do
  let d := 2^70
  let mut l : Int := -(size*d : Nat)
  let mut r : Int := (size*d : Nat)
  for _ in [:84] do
    let m := (l+r)/2
    if test ⟨m,d⟩ == left then l := m else r := m
  return ⟨if left then l else r, d⟩

private def doLog (x : Expr) (r : Res) : MetaM Res := do
  let a := r.iv
  unless Q.zero.lt a.l do throwError "beal_num: log requires a positive interval"
  let size := max (logMagnitude a.l) (logMagnitude a.u)
  let p ← precision size
  let l := bisectLog size (fun q =>
    Q.one.ble ((q.neg.expLower steps p).mul a.l)) true
  let u := bisectLog size (fun q => a.u.ble (q.expLower steps p)) false
  let b : I := ⟨l,u⟩
  unless a.logOK steps p b do throwError "beal_num: log bounds failed"
  return ⟨b, mkAppN (mkConst ``P.log)
    #[quoteI a, x, r.pf, mkRawNatLit steps, mkRawNatLit p, quoteI b, truePf]⟩

private def sqrtEndpoint (a : Q) (upper : Bool) : Q :=
  if a.n ≤ 0 then Q.zero else
  let d := 2^(100 + min 10000 (a.den.log2 - a.n.natAbs.log2) / 2)
  let m := Nat.sqrt (a.floorScaled (d*d))
  let q : Q := ⟨m,d⟩
  if !upper || a.ble (q.pow 2) then q else ⟨(m+1 : Nat),d⟩

private def doSqrt (x : Expr) (r : Res) : MetaM Res := do
  let a := r.iv
  let b : I := ⟨sqrtEndpoint a.l false, sqrtEndpoint a.u true⟩
  unless a.sqrtOK b do throwError "beal_num: sqrt bounds failed"
  return ⟨b, mkAppN (mkConst ``P.sqrt) #[quoteI a, x, r.pf, quoteI b, truePf]⟩

private def unPf (x : Expr) (r : Res) (name : Name) : Expr :=
  mkAppN (mkConst name) #[x, quoteI r.iv, r.pf]

private def binPf (x y : Expr) (r s : Res) (name : Name) : Expr :=
  mkAppN (mkConst name) #[x, y, quoteI r.iv, quoteI s.iv, r.pf, s.pf]

private def doRpow (x y : Expr) (r s : Res) : MetaM Res := do
  let rx ← doLog x r
  let lx := mkApp (mkConst ``Real.log) x
  let t : Res := ⟨rx.iv.mul s.iv, binPf lx y rx s ``P.mul⟩
  let u ← doExp (← mkAppM ``HMul.hMul #[lx,y]) t
  return ⟨u.iv, mkAppN (mkConst ``P.rpow)
    #[quoteI r.iv, x, r.pf, y, quoteI u.iv, truePf, u.pf]⟩

private def natLit (e : Expr) : MetaM Nat := do
  if let some n ← getNatValue? e then return n
  if let some n ← getNatValue? (← whnf e) then return n
  throwError "beal_num: expected natural literal, got {e}"

private def bitsQ (a : Q) : Nat := max a.n.natAbs.log2 a.den.log2 + 1
private def bitsI (a : I) : Nat := max (bitsQ a.l) (bitsQ a.u)

private def synthNode (recCall : Expr → MetaM Res) (e : Expr) : MetaM Res := do
  let e := e.headBeta.consumeMData
  match_expr e with
  | OfNat.ofNat _ n _ =>
      let n ← natLit n
      let pf := if n == 0 then mkConst ``P.zero else if n == 1 then mkConst ``P.one
        else mkApp (mkConst ``P.natCast) (mkRawNatLit n)
      return ⟨I.exact (Q.nat n), pf⟩
  | OfScientific.ofScientific _ _ n s k =>
      let n ← natLit n
      let k ← natLit k
      if k > 4000 then throwError "beal_num: scientific exponent too large"
      let s ← whnf s
      unless s.isConstOf ``Bool.true || s.isConstOf ``Bool.false do
        throwError "beal_num: expected Boolean literal"
      return ⟨I.exact (Q.sci n (s.isConstOf ``Bool.true) k),
        mkApp3 (mkConst ``P.sci) (mkRawNatLit n) s (mkRawNatLit k)⟩
  | Nat.cast _ _ n =>
      let n ← natLit n
      return ⟨I.exact (Q.nat n), mkApp (mkConst ``P.natCast) (mkRawNatLit n)⟩
  | Int.cast _ _ n =>
      let some n ← getIntValue? n | throwError "beal_num: expected integer literal"
      return ⟨I.exact (Q.int n), mkApp (mkConst ``P.intCast) (quoteInt n)⟩
  | Real.log x => doLog x (← recCall x)
  | Real.exp x => doExp x (← recCall x)
  | Real.sqrt x => doSqrt x (← recCall x)
  | Neg.neg _ _ x =>
      let r ← recCall x
      return ⟨r.iv.neg, unPf x r ``P.neg⟩
  | Inv.inv _ _ x =>
      let r ← recCall x
      unless r.iv.away do throwError "beal_num: cannot invert interval through zero"
      return ⟨r.iv.inv, mkApp (unPf x r ``P.inv) truePf⟩
  | abs _ _ _ x =>
      let r ← recCall x
      return ⟨r.iv.abs, unPf x r ``P.abs⟩
  | HAdd.hAdd _ _ _ _ x y =>
      let r ← recCall x
      let s ← recCall y
      return ⟨r.iv.add s.iv, binPf x y r s ``P.add⟩
  | HSub.hSub _ _ _ _ x y =>
      let r ← recCall x
      let s ← recCall y
      return ⟨r.iv.sub s.iv, binPf x y r s ``P.sub⟩
  | HMul.hMul _ _ _ _ x y =>
      let r ← recCall x
      let s ← recCall y
      return ⟨r.iv.mul s.iv, binPf x y r s ``P.mul⟩
  | Min.min _ _ x y =>
      let r ← recCall x
      let s ← recCall y
      return ⟨r.iv.min s.iv, binPf x y r s ``P.min⟩
  | Max.max _ _ x y =>
      let r ← recCall x
      let s ← recCall y
      return ⟨r.iv.max s.iv, binPf x y r s ``P.max⟩
  | HDiv.hDiv _ _ _ _ x y =>
      let r ← recCall x
      let s ← recCall y
      unless s.iv.away do throwError "beal_num: cannot invert interval through zero"
      return ⟨r.iv.div s.iv, mkApp (binPf x y r s ``P.div) truePf⟩
  | HPow.hPow _ t _ _ x y =>
      let r ← recCall x
      if ← isDefEq t (mkConst ``Nat) then
        let n ← natLit y
        if n > 4096 || n * bitsI r.iv > 100000 then throwError "beal_num: power too large"
        return ⟨r.iv.pow n, mkApp (unPf x r ``P.pow) (mkRawNatLit n)⟩
      else if ← isDefEq t (mkConst ``Real) then
        doRpow x y r (← recCall y)
      else throwError "beal_num: expected ℕ or ℝ exponent"
  | _ => throwError "beal_num: unsupported expression {e}"

private def synth : Nat → Expr → MetaM Res
  | 0, _ => throwError "beal_num: expression too deep"
  | k+1, e => do
      unless ← isDefEq (← inferType e) (mkConst ``Real) do
        throwError "beal_num: expected ℝ"
      let r ← synthNode (synth k) e
      if bitsI r.iv > 100000 then throwError "beal_num: interval endpoints too large"
      return r

open Lean.Elab Tactic

/-- For ≤, < on ℝ, certify by rational interval arithmetic.
Supports numerals (including scientific), basic arithmetic, Nat and positive-base real powers,
min, max, abs, exp, log (positive interval), sqrt, simple casts.
Unfold your own definitions first. Uses exact rational endpoints except for
exp/log/sqrt estimates (typically at least 12-digit accuracy). Size limits
on powers, intervals, and exp/log inputs.

Builds proof terms directly, relying on the kernel to check, so non-standard
instances or non-standard encoding of numerals etc. may cause a kernel type
error rather than a tactic failure.
-/
elab "beal_num" : tactic => liftMetaTactic fun g => g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.hasExprMVar then throwError "beal_num: unexpected metavariables"
  let (x,y,strict) ← match_expr t with
  | LE.le _ _ x y => pure (x,y,false)
  | LT.lt _ _ x y => pure (x,y,true)
  | _ => throwError "beal_num: expected ≤ or <"
  let r ← synth 120 x
  let s ← synth 120 y
  let ok := if strict then r.iv.u.lt s.iv.l else r.iv.u.ble s.iv.l
  unless ok do throwError "beal_num: inequality not certified"
  let pf := mkApp (binPf x y r s (if strict then ``P.lt else ``P.le)) truePf
  g.assignIfDefEq pf
  return []

end OAI.NumberTheory.Beal.Numerics
