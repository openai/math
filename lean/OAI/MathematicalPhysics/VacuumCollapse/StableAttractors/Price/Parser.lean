module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Basis
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Price input normalization

We work on both the **terms** (arithmetic expressions) and the **formulas**
(propositions). `norm` on a real term returns a polynomial normal form, plus an
optional logarithm witness. `parse` on a proposition exposes the constraints it gives
as a positive combination of inequalities in normal form. Both simultaneously
construct (often lazily) the corresponding proofs. We assume canonical operations
and instances throughout.

In the process we enqueue derived facts, e.g. `0 ≤ √x`, for subsequent parsing.
Memoization at the term level means such a fact can mention its trigger.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

set_option autoImplicit false

public meta section

open Lean Meta Qq

structure ParseConfig where
  props : Bool := false
  logs : Bool := false
  defeq : Bool := false
  zeta : Bool := false
  unfoldTags : Bool := true
  /-- Threshold for expanding a product (number of term pairs). -/
  maxProduct : Nat := 120

structure Parsed extends Normal where
  /-- Meaningful if logs enabled. -/
  witness : Witness
  deriving Inhabited

structure ParseState where
  cfg : ParseConfig := {}
  memo : Std.HashMap Expr Parsed := {}
  -- First log witness found for each normal form. Push constraints to relate
  -- later witnesses to it (`agree`).
  first : Std.HashMap Poly Witness := {}
  rules : Array Rule := #[]
  -- For solver heuristics. `(p,q,r)` means `p+q=r` in links; `p*q=r` in products.
  links : Array (Poly × Poly × Poly) := #[]
  products : Array (Poly × Poly × Poly) := #[]
  atoms : Array Atom := #[]
  terms : Array Poly := #[]
  byExpr : Std.HashMap Expr Atom := {}
  nodes : Nat := 0 -- formula parsing steps
  queue : Array Expr := #[]

abbrev ParseM := StateRefT ParseState MetaM

private def enqueue (h : Expr) : ParseM Unit := modify fun s => {s with queue := s.queue.push h}

private def mk1 (n : Name) (a : Expr) := mkApp (mkConst n) a
private def mk2 (n : Name) (a b : Expr) := mkApp2 (mkConst n) a b

-- Intern the fallback variable for a term we don't normalize further.
-- Usually syntactic unless `+defeq`. For norms and distances try defeq too
-- on terms with matching arguments (the instances may look different; useful
-- for the nonnegativity facts).

private def atom (e : Expr) : ParseM Normal := do
  let s ← get
  let ret (a : Atom) : Normal :=
    ⟨[([(a, 1)], 1)], Thunk.mk fun _ => mk1 ``K.N.atom e⟩
  if let some a := s.byExpr[e]? then return ret a
  let key (e : Expr) : Option (Expr × Option Expr) :=
    if e.isAppOf ``Norm.norm then some (e.appArg!, none)
    else if e.isAppOf ``Dist.dist then some (e.appArg!, some e.appFn!.appArg!)
    else none
  let k := key e
  if s.cfg.defeq || k.isSome then
    for a in s.atoms do
      if !s.cfg.defeq && key a.e != k then continue
      if ← withNewMCtxDepth (withImplicit (isDefEq e a.e)) then return ret a
  let a := ⟨s.atoms.size, e⟩
  modify fun s => {s with atoms := s.atoms.push a, byExpr := s.byExpr.insert e a}
  return ret a

private partial def expose (e : Expr) : ParseM Expr := withIncRecDepth do
  let e := e.cleanupAnnotations.headBeta.cleanupAnnotations
  match e.getAppFn with
  | .mdata _ f => return ← expose (mkAppN f e.getAppArgs)
  | .letE _ _ v b _ => return ← expose (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .const n us =>
    if (← get).cfg.unfoldTags && unfoldAttr.hasTag (← getEnv) n then
      if let .defnInfo c ← getConstInfo n then
        return ← expose ((c.value.instantiateLevelParams c.levelParams us).beta e.getAppArgs)
  | .fvar i =>
    if (← get).cfg.zeta then
      if let some v := (← i.getDecl).value? then
        return ← expose (mkAppN (← instantiateMVars v) e.getAppArgs)
  | _ => pure ()
  return e

/-! ## Normalization steps on real terms -/

private def canMul (cfg : ParseConfig) (a b : Poly) : Bool :=
  a.length * b.length ≤ cfg.maxProduct &&
    -- avoid unbounded bit growth e.g. nested powers
    a.all (short ·.2) && b.all (short ·.2)
where
  short (r : Rat) := r.num.natAbs.log2 < 4096 && r.den.log2 < 4096

private partial def pow? (cfg : ParseConfig) (x : Expr) (a : Normal) (n : Nat) :
    Option Normal := do
  if n == 0 then
    return ⟨Poly.const 1, Thunk.mk fun _ => mk1 ``K.N.powZero x⟩
  if let [([(u, 1)], c)] := a.p then
    if c == 1 && u.e == x then
      return ⟨[([(u, n)], 1)], Thunk.mk fun _ => mk2 ``K.N.powAtom x (nE n)⟩
  if n.log2 > 20 then return ← none
  if n == 1 then
    return ⟨a.p, Thunk.mk fun _ =>
      mkApp3 (mkConst ``K.N.powOne) x a.p.expr a.proof.get⟩
  if n % 2 == 0 then
    let i := n / 2; let b ← pow? cfg x a i
    guard (canMul cfg b.p b.p)
    let c := b.p.mul b.p
    return ⟨c, Thunk.mk fun _ =>
      let r := mulsCert b.p b.p
      mkApp6 (mkConst ``K.N.powDouble) x r.x r.z (nE i) b.proof.get r.proof⟩
  else
    let i := n - 1; let b ← pow? cfg x a i
    guard (canMul cfg b.p a.p)
    let c := b.p.mul a.p
    return ⟨c, Thunk.mk fun _ =>
      let r := mulsCert b.p a.p
      mkApp8 (mkConst ``K.N.powSucc) x r.y r.x r.z (nE i) a.proof.get b.proof.get r.proof⟩

private def inv? (x : Expr) (a : Normal) : Option Normal := do
  let c ← a.p.const?
  if c == 0 then
    return ⟨[], Thunk.mk fun _ => mk2 ``K.N.invZero x a.proof.get⟩
  return ⟨Poly.const c⁻¹, Thunk.mk fun _ =>
    mkApp5 (mkConst ``K.N.inv) x (coE c) (coE c⁻¹) a.proof.get yesE⟩

private def natNorm (n : Nat) : Normal :=
  ⟨Poly.const n, Thunk.mk fun _ =>
    if n == 0 then mkConst ``K.N.castZero else mk1 ``K.N.castNat (nE n)⟩

private def rNatNorm : Nat → Normal
  | 0 => ⟨[], Thunk.mk fun _ => mkConst ``K.N.zero⟩
  | 1 => ⟨Poly.const 1, Thunk.mk fun _ => mkConst ``K.N.one⟩
  | n => natNorm n

-- Heads for overloaded binary operations. Require canonical arithmetic types.

private def ty (x : Expr) (n : Name) := x.consumeMData.isConstOf n

private inductive Op where
  | lit (n : Nat)
  | add (x y : Expr)
  | mul (x y : Expr)
  | neg (x : Expr)
  | sub (x y : Expr)
  | div (x y : Expr)
  | inv (x : Expr)
  | pow (x y : Expr)
  | min (x y : Expr)
  | max (x y : Expr)
  | abs (x : Expr)
  | nat (x : Expr)
  | int (x : Expr)
  | other

private def op (n : Name) (e : Expr) : Op :=
  let hom (a b : Expr) (o : Op) := if ty a n && ty b n then o else Op.other
  match_expr e with
  | OfNat.ofNat _ k _ => ((k.consumeMData.rawNatLit?).map Op.lit).getD .other
  | HAdd.hAdd a b _ _ x y => hom a b (.add x y)
  | HSub.hSub a b _ _ x y => hom a b (.sub x y)
  | HMul.hMul a b _ _ x y => hom a b (.mul x y)
  | HDiv.hDiv a b _ _ x y => hom a b (.div x y)
  | HPow.hPow a b _ _ x y => if ty a n && ty b ``Nat then .pow x y else .other
  | Add.add _ _ x y => .add x y
  | Sub.sub _ _ x y => .sub x y
  | Mul.mul _ _ x y => .mul x y
  | Neg.neg _ _ x => .neg x
  | Inv.inv _ _ x => .inv x
  | Min.min _ _ x y => .min x y
  | Max.max _ _ x y => .max x y
  | abs _ _ _ x => .abs x
  | Nat.cast _ _ x => .nat x
  | NatCast.natCast _ _ x => .nat x
  | Int.cast _ _ x => .int x
  | IntCast.intCast _ _ x => .int x
  | _ => if let some k := e.rawNatLit? then .lit k else .other

private def natCast (v : Q(ℕ)) : Expr := q(($v : ℝ))
private def intCast (v : Q(ℤ)) : Expr := q(($v : ℝ))

-- Result of one step on a real term `e`.

private inductive Step where
  | done (a : Normal)
  | rewrite (h : Expr)  -- proof of `e = x`; continue with `x`
  | atom (x : Expr) -- treat as atomic (`x` defeq `e`)

-- Cast of natural `v` (and similarly integer casts).

private def nat (v : Expr) : ParseM Step := do
  let v ← expose v
  let neu (g : Option Expr := none) : ParseM Step := do
    if let some h := g then enqueue h
    enqueue (mk1 ``K.natNN v)
    return .atom (natCast v)
  match op ``Nat v with
  | .lit n => return .done (natNorm n)
  | .add x y => return .rewrite (mk2 ``K.natAdd x y)
  | .mul x y => return .rewrite (mk2 ``K.natMul x y)
  | .sub x y => return .rewrite (mk2 ``K.natSub x y)
  | .div x y => neu (mk2 ``K.natDiv x y)
  | .pow x y => return .rewrite (mk2 ``K.natPow x y)
  | .min x y => return .rewrite (mk2 ``K.natMin x y)
  | .max x y => return .rewrite (mk2 ``K.natMax x y)
  | _ =>
    match_expr (meta := false) v with
    | Nat.zero => return .done (natNorm 0)
    | Nat.succ x => return .rewrite (mk1 ``K.natSucc x)
    | Int.toNat x => return .rewrite (mk1 ``K.toNat x)
    | HMod.hMod a b _ _ x y =>
      if ty a ``Nat && ty b ``Nat then return .rewrite (mk2 ``K.natMod x y) else neu
    | Nat.floor a _ _ _ x => if ty a ``Real then neu (mk1 ``K.natFloorF x) else neu
    | Nat.ceil a _ _ _ x => if ty a ``Real then neu (mk1 ``K.natCeilF x) else neu
    | _ => neu

private def int (v : Expr) : ParseM Step := do
  let v ← expose v
  match op ``Int v with
  | .lit n => return .rewrite (mk1 ``K.intNat (nE n))
  | .add x y => return .rewrite (mk2 ``K.intAdd x y)
  | .mul x y => return .rewrite (mk2 ``K.intMul x y)
  | .neg x => return .rewrite (mk1 ``K.intNeg x)
  | .sub x y => return .rewrite (mk2 ``K.intSub x y)
  | .pow x y => return .rewrite (mk2 ``K.intPow x y)
  | .min x y => return .rewrite (mk2 ``K.intMin x y)
  | .max x y => return .rewrite (mk2 ``K.intMax x y)
  | .abs x => return .rewrite (mk1 ``K.intAbs x)
  | .nat x => return .rewrite (mk1 ``K.intNat x)
  | _ =>
    if (v.isAppOf ``Int.floor || v.isAppOf ``Int.ceil) && ty (v.getArg! 0) ``Real then
      enqueue (mk1 (if v.isAppOf ``Int.floor then ``K.floorF else ``K.ceilF) v.appArg!)
    return .atom (intCast v)

private def extras (e : Expr) : ParseM Step := do
  match_expr (meta := false) e with
  | Real.exp x =>
    enqueue (mk1 ``Real.exp_pos x)
    return .atom e
  | Real.sqrt x =>
    enqueue (mk1 ``K.sqrtF x)
    return .atom e
  | HPow.hPow a b _ _ x y =>
    if ty a ``Real then
      if ty b ``Real then enqueue (mk2 ``K.rpowF x y)
      if ty b ``Int then
        match op ``Int (← expose y) with
        | .lit n => return .rewrite (mk2 ``K.zpowN x (nE n))
        | .nat n => return .rewrite (mk2 ``K.zpowN x n)
        | .neg n => return .rewrite (mk2 ``K.zpowNeg x n)
        | _ => enqueue (mk2 ``K.zpowF x y)
    return .atom e
  | Real.rpow x y => return .rewrite (mk2 ``K.rpowRaw x y)
  | HSMul.hSMul a b _ _ x y =>
    if ty b ``Real then
      if ty a ``Real then return .rewrite (mk2 ``K.smul x y)
      if ty a ``Nat then return .rewrite (mk2 ``K.nsmul x y)
      if ty a ``Int then return .rewrite (mk2 ``K.zsmul x y)
    return .atom e
  | Dist.dist a _ x y =>
    if ty a ``Real then return .rewrite (mk2 ``Real.dist_eq x y)
    else
      if let some h ← liftM (observing? (withNewMCtxDepth (
          mkAppOptM ``dist_nonneg #[a, none, x, y]))) then
        enqueue h
      return .atom e
  | Norm.norm a _ x =>
    if ty a ``Real then return .rewrite (mk1 ``K.normR x)
    else
      if let some h ← liftM (observing? (withNewMCtxDepth (mkAppM ``norm_nonneg #[x]))) then
        enqueue h
      return .atom e
  | OfScientific.ofScientific _ _ m b d =>
    if b.isConstOf ``Bool.true then return .rewrite (mk2 ``K.sciTrue m d)
    else if b.isConstOf ``Bool.false then return .rewrite (mk2 ``K.sciFalse m d)
    else return .atom e
  | _ => return .atom e

private def invRaw (x : Q(ℝ)) : Expr := q($x⁻¹)

private def normStep (norm : Expr → ParseM Normal) (e : Expr) : ParseM Step := do
  match op ``Real e with
  | .lit n => return .done (rNatNorm n)
  | .add x y =>
    let a ← norm x; let b ← norm y
    return .done ⟨a.p.add b.p, Thunk.mk fun _ =>
      let r := addsCert a.p b.p
      mkApp8 (mkConst ``K.N.add) x y r.x r.y r.z a.proof.get b.proof.get r.proof⟩
  | .sub x y =>
    let a ← norm x; let b ← norm y
    let c := a.p.add b.p.neg
    return .done ⟨c, Thunk.mk fun _ =>
      let r := addsCert b.p c
      mkApp8 (mkConst ``K.N.sub) x y r.z r.x r.y a.proof.get b.proof.get r.proof⟩
  | .mul x y =>
    let a ← norm x; let b ← norm y
    if !canMul (← get).cfg a.p b.p then return .atom e
    let c := a.p.mul b.p
    unless a.p.const?.isSome || b.p.const?.isSome do
      modify fun s => {s with products := s.products.push (a.p, b.p, c)}
    return .done ⟨c, Thunk.mk fun _ =>
      let r := mulsCert a.p b.p
      mkApp8 (mkConst ``K.N.mul) x y r.x r.y r.z a.proof.get b.proof.get r.proof⟩
  | .neg x =>
    let a ← norm x
    let b := a.p.neg
    return .done ⟨b, Thunk.mk fun _ =>
      let r := addsCert a.p b
      mkApp5 (mkConst ``K.N.neg) x r.x r.y a.proof.get r.proof⟩
  | .div x y => return .rewrite (mk2 ``K.divR x y)
  | .inv x =>
    let x ← expose x
    match op ``Real x with
    | .neg a => return .rewrite (mk1 ``K.invNeg a)
    | .inv a => return .rewrite (mk1 ``K.invInv a)
    | .mul a b => return .rewrite (mk2 ``K.invMul a b)
    | .div a b => return .rewrite (mk2 ``K.invDiv a b)
    | .pow a b => return .rewrite (mk2 ``K.invPow a b)
    | _ =>
      if let some r := inv? x (← norm x) then return .done r
      enqueue (mk1 ``K.invF x)
      enqueue (mk1 ``K.invSign x)
      return .atom (invRaw x)
  | .pow x y =>
    if let .lit n := op ``Nat (← expose y) then
      let r? := pow? (← get).cfg x (← norm x) n
      if n ≥ 2 && (r?.bind (·.p.const?)).isNone then
        if n % 2 == 0 then
          enqueue (mkApp4 (mkConst ``K.powEven) x y q((rfl : (0 : ℕ) = 0)) yesE)
        else
          enqueue (mkApp3 (mkConst ``K.powOdd) x y q((rfl : (1 : ℕ) = 1)))
      if let some r := r? then return .done r
      return .atom e
    enqueue (mk2 ``K.powF x y)
    return .atom e
  | .min x y => return .rewrite (mk2 ``K.minR x y)
  | .max x y =>
    enqueue (mk2 ``K.maxF x y)
    return .atom e
  | .abs x =>
    let x ← expose x
    match op ``Real x with
    | .mul a b => enqueue (mk2 ``K.absMul a b)
    | .div a b => enqueue (mk2 ``K.absDiv a b)
    | .inv a => enqueue (mk1 ``K.absInv a)
    | _ => pure ()
    enqueue (mk1 ``K.absNN x)
    return .rewrite (mk1 ``K.absR x)
  | .nat v => nat v
  | .int v => int v
  | .other => extras e

/-! ## Logarithmic coordinates -/

-- Two rules: transport the comparison into log coordinates in either of the two
-- like-sign cases.

private def bridge (a b : Poly) (v w : Witness) (strict : Bool) : ParseM Unit := do
  if a.isEmpty || b.isEmpty || (!strict && v.l == w.l) then return
  modify fun s => {s with
    rules := (s.rules.push (Witness.cmp strict a b v w)).push
      (Witness.cmp strict b.neg a.neg (w.flipped b) (v.flipped a))}

private def agree (a : Poly) (v w : Witness) : ParseM Unit := do
  bridge a a v w false
  bridge a a w v false

-- Relate the sign of a log to a comparison of the base with 1 (positive-base side).

private def compareOne (x : Expr) (u : Parsed) : ParseM Unit := do
  if u.p.isEmpty then return
  let one := Poly.const 1
  let v := u.witness.normalize x u.toNormal
  let w := Witness.one.normalize oneE (rNatNorm 1)
  for strict in #[true, false] do
    modify fun s => {s with rules := s.rules.push (Witness.cmp strict one u.p w v)}
    modify fun s => {s with rules := s.rules.push (Witness.cmp strict u.p one v w)}

private def logStep (norm : Expr → ParseM Parsed) (e : Expr) (a : Normal)
    (viaRewrite : Option Witness) : ParseM Witness := do
  let fresh := do pure (Witness.atom e (← atom (mk1 ``Real.log e)))
  -- On rewrites generally use the witness from after rewriting.
  -- But with `|x|` (rewrite to a max), keep the original argument's witness.
  let o := op ``Real e
  if let .abs x := o then
    return .negOrAbs ``K.Log.absVal x (← norm x).witness
  if let some w := viaRewrite then return w
  match o with
  | .lit 1 => return .one
  | .mul x y => return .mul x y (← norm x).witness (← norm y).witness
  | .neg x => return .negOrAbs ``K.Log.neg x (← norm x).witness
  | .inv x => return .inv x (← norm x).witness
  | _ =>
    match_expr (meta := false) e with
    | Real.exp x => return .exp x (← norm x).toNormal
    | Real.sqrt x => return .sqrt x (← norm x).witness
    | Real.log x =>
      -- Explicit log: `a` itself now gives a witness for `x`.
      enqueue (mk1 ``K.logF x)
      let u ← norm x
      compareOne x u
      agree u.p (u.witness.normalize x u.toNormal) ((Witness.atom x a).normalize x u.toNormal)
      fresh
    | HPow.hPow t s _ _ x y =>
      unless ty t ``Real do return ← fresh
      if ty s ``Real then
        let u ← norm x
        compareOne x u
        let b ← norm y
        if !canMul (← get).cfg b.p u.witness.l then return ← fresh
        return .rpow x y u.witness u.toNormal b.toNormal (mkFVar ⟨← mkFreshId⟩)
      else
        unless ty s ``Int || ty s ``Nat do return ← fresh
        let nat := ty s ``Nat
        let u ← norm x
        compareOne x u
        let b ← norm (if nat then natCast y else intCast y)
        if !canMul (← get).cfg b.p u.witness.l then return ← fresh
        return .pow (if nat then ``K.Log.pow else ``K.Log.zpow) x y u.witness b.toNormal
    | _ => fresh

/-! ## Recursive term normalizer -/

private def checkSize (p : Poly) : ParseM Unit := do
  if p.length > 2048 ||
      p.any (fun t => t.2.num.natAbs.log2 > 65536 || t.2.den.log2 > 65536) then
    throwError "price: huge polynomial"

private partial def norm (e : Expr) : ParseM Parsed := withIncRecDepth do
  Core.checkSystem "price"
  let e ← expose e
  if let some a := (← get).memo[e]? then return a
  let step ← normStep (fun x => do return (← norm x).toNormal) e
  let logs := (← get).cfg.logs
  let (a, viaRewrite) ← match step with
    | .done a => pure (a, none)
    | .atom x => pure (← atom x, none)
    | .rewrite h =>
      let x := (← inferType h).appArg!
      let b ← norm x
      let a := ⟨b.p, Thunk.mk fun _ =>
        mkApp5 (mkConst ``K.N.rewrite) e x b.p.expr h b.proof.get⟩
      pure (a, if logs then some (Witness.rewrite e x h b.witness) else none)
  checkSize a.p
  let mut witness := default
  if logs then
    witness ← logStep norm e a viaRewrite
    checkSize witness.l
    let w := witness.normalize e a
    if let some v := (← get).first[a.p]? then agree a.p v w
    else modify fun s => {s with first := s.first.insert a.p w}
  let out := ⟨a, witness⟩
  modify fun s => {s with memo := s.memo.insert e out, terms := s.terms.push a.p}
  return out

/-! ## Parsing formulas -/

private inductive Rel where
  | le | lt | eq

private def parseReal (raw x y : Expr) (strict : Bool) : ParseM Form := do
  let a ← norm x; let b ← norm y
  if (← get).cfg.logs then
    bridge a.p b.p (a.witness.normalize x a.toNormal) (b.witness.normalize y b.toNormal) strict
  let p := b.p.add a.p.neg
  unless a.p.isEmpty || b.p.isEmpty || p.isEmpty do
    modify fun s => {s with links := s.links.push (a.p, p, b.p)}
  return .leaf raw ⟨p, strict⟩ fun h =>
    let r := addsCert a.p p
    mkApp9 (mkConst (if strict then ``K.Pos.lt else ``K.Pos.le))
      x y r.x r.z r.y a.proof.get b.proof.get r.proof h

private structure CmpLemmas where
  notLe : Name
  notLt : Name
  eq : Name
  ne : Name
  cast? : Option (Name × Name)

private def cmpLemmas (t : Expr) : Option CmpLemmas :=
  if ty t ``Real then some ⟨``K.notLeR, ``K.notLtR, ``K.eqR, ``K.neR, none⟩
  else if ty t ``Nat then some ⟨``K.notLeN, ``K.notLtN, ``K.eqN, ``K.neN, some (``K.leN, ``K.ltN)⟩
  else if ty t ``Int then some ⟨``K.notLeI, ``K.notLtI, ``K.eqI, ``K.neI, some (``K.leI, ``K.ltI)⟩
  else none

-- These equivalences are definitional.

private def membership? (α s x : Expr) : Option Expr := do
  let .const n us := s.getAppFn | none
  let args := s.getAppArgs
  guard (args[0]? == some α)
  if n == ``Metric.ball || n == ``Metric.closedBall then
    guard (args.size == 4)
    let thm := if n == ``Metric.ball then ``Metric.mem_ball else ``Metric.mem_closedBall
    return mkApp5 (mkConst thm us) α args[1]! args[2]! x args[3]!
  for (m, k, h) in [
      (``Set.Icc, 4, ``Set.mem_Icc),
      (``Set.Ioo, 4, ``Set.mem_Ioo),
      (``Set.Ioc, 4, ``Set.mem_Ioc),
      (``Set.Ico, 4, ``Set.mem_Ico),
      (``Set.Ici, 3, ``Set.mem_Ici),
      (``Set.Iic, 3, ``Set.mem_Iic),
      (``Set.Ioi, 3, ``Set.mem_Ioi),
      (``Set.Iio, 3, ``Set.mem_Iio)] do
    if n == m && args.size == k then return mkAppN (mkConst h us) (args.push x)
  none

/-- Encode a proposition (expects metavariables instantiated). -/
partial def parse (raw : Expr) : ParseM Form := withIncRecDepth do
  Core.checkSystem "price"
  if (← get).nodes > 16384 then throwError "price: too many formulas"
  modify fun s => {s with nodes := s.nodes + 1}
  -- Reduce to parsing `q` along a lemma `raw → q`.
  let step := fun (pf : Expr) => do
    let q := (← inferType pf).bindingBody!
    return Form.step raw (← parse q) (mkApp pf)
  -- Strip one negation if present. Use the same recognition both times;
  -- `Not` below is therefore the double-negation case.
  let e ← expose raw
  let (p, neg) ← match_expr (meta := false) e with
    | Not a => pure (← expose a, true)
    | _ => pure (e, false)
  let props := (← get).cfg.props
  -- Optionally proxy opaque propositions by numerical indicators.
  let atomProp := fun p neg => do
    if props then step (mk1 (if neg then ``K.fails else ``K.holds) p)
    else return Form.skip raw
  let cmp := fun (rel : Rel) (t x y : Expr) (neg : Bool) => do
    let some l := cmpLemmas t | atomProp p neg
    match rel with
    | .eq => step (mk2 (if neg then l.ne else l.eq) x y)
    | .lt =>
      if neg then step (mk2 l.notLt x y)
      else if let some (_, lt) := l.cast? then step (mk2 lt x y)
      else parseReal raw x y true
    | .le =>
      if neg then step (mk2 l.notLe x y)
      else if let some (le, _) := l.cast? then step (mk2 le x y)
      else parseReal raw x y false
  match_expr (meta := false) p with
  | LE.le t _ x y => cmp .le t x y neg
  | LT.lt t _ x y => cmp .lt t x y neg
  | GE.ge t _ x y => cmp .le t y x neg
  | GT.gt t _ x y => cmp .lt t y x neg
  | Eq t x y => cmp .eq t x y neg
  | head@Ne t x y =>
    let q := mkAppN (mkConst ``Eq head.constLevels!) #[t, x, y]
    if neg then step (mk1 ``K.dbl q)
    else if (cmpLemmas t).isSome then cmp .eq t x y true
    else atomProp q true
  | And a b =>
    if neg then step (mk2 ``K.notAnd a b)
    else return .both raw (← parse a) (← parse b)
  | Or a b =>
    if neg then step (mk2 ``K.notOr a b)
    else return .either raw (← parse a) (← parse b)
  | Not a => step (mk1 ``K.dbl a)
  | Membership.mem α _ _ s x =>
    if let some h := membership? α (← expose s) x then
      let q := (← inferType h).appArg!
      parse (if neg then mk1 ``Not q else q)
    else atomProp p neg
  | False => if neg then return .skip raw else step (mkConst ``K.absurdE)
  | True => if neg then step (mkConst ``K.notTrue) else return .skip raw
  | Iff a b =>
    if props then step (mk2 (if neg then ``K.notIff else ``K.iffElim) a b) else return .skip raw
  | _ =>
    if props then
      if let .forallE _ a b _ := p then
        if !b.hasLooseBVars then
          if ← isProp a then
            return ← step (mk2 (if neg then ``K.notImp else ``K.imp) a b)
    atomProp p neg

def parseAll (pairs : Array (Expr × Expr)) : ParseM (Array Assertion) := do
  let mut out := #[]
  for (p, h) in pairs do
    if ← isProp p then
      out := out.push ⟨← parse p, h⟩
  let mut i := 0
  while true do
    let some h := (← get).queue[i]? | break
    if i > 4096 then throwError "price: too many formulas"
    out := out.push ⟨← parse (← inferType h), h⟩
    i := i + 1
  return out

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
