module
public meta import OAI.NumberTheory.BSD.RADCOM.Chase.Attrs
public meta import OAI.NumberTheory.BSD.RADCOM.Chase.Diagram

/-!
# Discovering terms, facts, and signatures
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase
open Lean Meta
open Triggers (same)

initialize registerTraceClass `OAI.NumberTheory.BSD.RADCOM.chase

/-- See the tactic documentation. -/
structure Config where
  steps : Nat := 20000
  vars : Nat := 250
  delay : Nat := 64
  nodes : Nat := 1200
  zeta : Bool := true
  unify : Bool := true
  typing : Bool := false
  biproducts : Bool := false
  projections : Bool := false

structure Premise where
  type : Expr
  proof : Expr

abbrev NormBatch :=
  (facts : Array Premise) → Array Expr → MetaM (Array (Expr × Option Expr))

namespace Parse

structure Params where
  cfg : Config

structure Shape where
  out : Kind
  ins : List Kind
  deriving BEq, Hashable

def Shape.type (s : Shape) (c : Ctx) : Expr :=
  s.ins.foldr (fun k => mkForall `x .default (c.ty k)) (c.ty s.out)

structure State where
  /-- Once a sheet has been chosen, the diagram. -/
  d : Diagram := { c := default }
  ready : Bool := false
  /-- Next node to process. -/
  cursor : Nat := 0
  templates : NameMap Expr := {}
  /-- For interning opaque operations. -/
  fns : Std.HashMap (Shape × Expr) (List Expr) := {}
  canonical : Std.HashMap (Shape × Expr) Expr := {}
  /-- Object candidates for asking the normalizer. -/
  norm : Array Idx := #[]
  props : Nat := 0
  /-- Already-used hypotheses. -/
  used : Std.HashSet Expr := {}

abbrev M := ReaderT Params (StateRefT State MetaM)

def ctx : M Ctx := return (← get).d.c

private def choose (sheet : Expr) : M Bool := do
  if (← get).ready then
    same (← ctx).sheet sheet
  else
    modify fun s => { s with ready := true, d := { c := ⟨sheet⟩ } }
    trace[OAI.NumberTheory.BSD.RADCOM.chase] "sheet: {sheet}"
    return true

def addNode (k : Kind) (e : Expr) : M Idx := do
  let n := Node.mk k e
  if let some i := (← get).d.index[n]? then return i
  let i := (← get).d.nodes.size
  if i >= (← read).cfg.nodes then throwError "chase node limit"
  modify fun s => { s with d.nodes := s.d.nodes.push n, d.index := s.d.index.insert n i }
  return i

def addEq (i j : Idx) (p : Path) : M Unit :=
  if i == j then pure ()
  else modify fun s => { s with d.eqs := s.d.eqs.push (i,j,p) }

private def addHyp (h : Hyp) : M Unit :=
  modify fun s => { s with d.hyps := s.d.hyps.push h }

def addSig (s : Signature) : M Unit :=
  modify fun st => { st with d.signatures := st.d.signatures.push s }

/-- Canonical head for a typeclass operation. -/
def template (n : Name) : M Expr := do
  if let some f := (← get).templates.find? n then return f
  let some (.lam _ _ body _) := (← getConstInfo (`OAI.NumberTheory.BSD.RADCOM.Chase.Cert ++ n)).value?
    | throwError "chase: missing template {n}"
  let f := body.instantiate1 (← ctx).sheet
  modify fun s => { s with templates := s.templates.insert n f }
  return f

private def localVal? (f : FVarId) : MetaM (Option Expr) := do
  let some v := (← f.getDecl).value? | return none
  if (← read).trackZetaDelta then addZetaDeltaFVarId f
  return some (← instantiateMVars v)

/-- Reveal the head (keeping projections, not unfolding definitions). -/
def reveal (e : Expr) : M Expr :=
  go 64 e
where
  go : Nat → Expr → M Expr
    | 0, e => return e
    | n+1, e => do
      match e.getAppFn with
      | .fvar f =>
        if (← read).cfg.zeta then
          if let some v ← localVal? f then return ← go n (mkAppN v e.getAppArgs)
        return e
      | .lam .. =>
        if e.isApp then go n e.headBeta else return e
      | .letE _ _ v b _ => go n (mkAppN (b.instantiate1 v) e.getAppArgs)
      | .mdata _ b => go n (mkAppN b e.getAppArgs)
      | _ =>
        let e' := e.consumeTypeAnnotations
        if e' == e then return e else go n e'

def kind? (ty : Expr) : M (Option Kind) := do
  let ty ← reveal ty
  let .app (.const n _) sheet := ty | return none
  let some k := ([.ob, .cut, .arr, .el] : List Kind).find? (fun k => k.name == n)
    | return none
  if ← choose sheet then return some k
  trace[OAI.NumberTheory.BSD.RADCOM.chase] "other sheet: {sheet}"
  return none

private def compatible (f g : Expr) : MetaM Bool := do
  if f == g then return true
  unless ← same (← inferType f) (← inferType g) do return false
  same f g

/-! ## Propositions -/

private inductive Canon where
  | eq (a b : Idx) (k : Kind)
  | ne (x y : Idx)
  | le (u v : Idx)
  | mem (x u : Idx)

/-- One step of proposition parsing. -/
private inductive View where
  | atom (a : Canon) (toCanon fromCanon : Expr → Expr := id)
  | and (p q : Expr)
  | iff (p q : Expr) (proof : Expr)
  | true
  | other

private def relView (mem ge : Bool) (ty : Expr) : M View := do
  let .app (.app r u) v := ty | return .other
  -- Look at the domain type argument for the cut.
  let some cut := r.getAppArgs[if mem then 1 else 0]? | return .other
  let some .cut ← kind? cut | return .other
  let canonical ← template (if mem then `cutMem else if ge then `cutGE else `cutLE)
  unless ← compatible r canonical do return .other
  let k := if mem then .el else .cut
  let i ← addNode .cut u
  let j ← addNode k v
  let a := if mem then Canon.mem j i else if ge then .le j i else .le i j
  let c ← ctx
  let sig := mkForall `u .default (c.ty .cut) (mkForall `v .default (c.ty k) (.sort .zero))
  let cast (n : Name) (h : Expr) := c.cert n #[r, eqRefl sig r, u, v, h]
  return .atom a
    (cast (if mem then `mem_in else if ge then `ge_in else `le_in))
    (cast (if mem then `mem_out else if ge then `ge_out else `le_out))

private def view (p : Expr) : M View := do
  if (← get).props > 8 * (← read).cfg.nodes then throwError "chase: too many propositions"
  modify fun s => { s with props := s.props + 1 }
  let some head := p.getAppFn.constName? | return .other
  if p.isAppOfArity ``Eq 3 || p.isAppOfArity ``Ne 3 then
    let #[t, x, y] := p.getAppArgs | return .other
    let some k ← kind? t | return .other
    if head == ``Eq then return .atom (.eq (← addNode k x) (← addNode k y) k)
    if k == .ob then return .atom (.ne (← addNode k x) (← addNode k y))
    return .other
  if p.isAppOfArity ``Not 1 then
    if p.appArg!.isAppOfArity ``Eq 3 then
      let #[t, x, y] := p.appArg!.getAppArgs | return .other
      if let some .ob ← kind? t then
        return .atom (.ne (← addNode .ob x) (← addNode .ob y))
    return .other
  if p.isAppOfArity ``LE.le 4 then return ← relView false false p
  if p.isAppOfArity ``GE.ge 4 then return ← relView false true p
  if p.isAppOfArity ``Membership.mem 5 then return ← relView true false p
  if p.isAppOfArity ``And 2 then return .and p.appFn!.appArg! p.appArg!
  if p.isConstOf ``True then return .true
  for name in (← liftM (m := CoreM) (Triggers.rules true head)) do
    if let some (q, proof) ← Triggers.fire? true name p then
      return .iff q.appFn!.appArg! q.appArg! proof
  return .other

def hypothesis (p h : Expr) : M Unit := go 48 p h
where
  go : Nat → Expr → Expr → M Unit
  | 0, _, _ => return ()
  | n+1, p₀, h => do
    let p ← reveal p₀
    if (← get).used.contains p then return
    modify fun s => { s with used := s.used.insert p }
    match ← view p with
    | .atom a f _ =>
      let h := f h
      match a with
      | .eq i j k =>
        let t := (← ctx).ty k
        let x := (← get).d.e i
        let y := (← get).d.e j
        let pf := if p₀ == mkApp3 (eqConst ``Eq) t x y then h else castEqProof t x y h
        addEq i j (.ofProof t x y pf)
      | .ne i j => addHyp (.ne i j h)
      | .le i j => addHyp (.le i j h)
      | .mem i j => addHyp (.mem i j h)
    | .and a b =>
      go n a (mkApp3 (mkConst ``And.left) a b h)
      go n b (mkApp3 (mkConst ``And.right) a b h)
    | .iff a b e =>
      go n b (mkApp4 (mkConst ``Iff.mp) a b e h)
    | .true => return
    | .other =>
      trace[OAI.NumberTheory.BSD.RADCOM.chase] "omitting hypothesis or variable of type {p}"

def goal (p : Expr) : M Goal := go 48 p
where
  go : Nat → Expr → M Goal
  | 0, _ => throwError "chase: goal too deeply nested"
  | n+1, p => do
    match ← view (← reveal p) with
    | .atom a _ f =>
      match a with
      | .eq i j _ => return .mk1 (.eq i j) f
      | .le i j => return .mk1 (.le i j) f
      | .mem i j => return .mk1 (.mem i j) f
      | .ne .. => throwError "chase: not supporting disequality goals"
    | .and a b =>
      return .mk2 (← go n a) (← go n b) (mkApp4 (mkConst ``And.intro) a b)
    | .iff a b e =>
      return .mk1 (← go n b) (mkApp4 (mkConst ``Iff.mpr) a b e)
    | .true => return .done (mkConst ``True.intro)
    | .other => throwError "chase: unsupported goal (also check it's a single sheet):{indentExpr p}"

/-! ## Term recognition -/

private structure Symbol where
  op : Op
  ins : List Kind
  /-- None: regular Sheet operation. Some: overloaded. -/
  template? : Option Name
  /-- Built-in rule for the overloaded case. -/
  rule? : Option Name := none

private def lexicon : Std.HashMap (Kind × Name) Symbol :=
  let plain (k : Kind) (n : Name) (args : List Kind) (op : Op) :=
    ((k, `OAI.NumberTheory.BSD.RADCOM.Sheet ++ n), Symbol.mk op args none none)
  let over (k : Kind) (n temp : Name) (args : List Kind) (op : Op) (rule : Option Name) :=
    ((k, n), Symbol.mk op args (some temp) rule)
  .ofList [
    plain .ob `Arr.src [.arr] .other,
    plain .ob `Arr.tgt [.arr] .other,
    over .ob `OfNat.ofNat `obZero [] .other (some `zero_ob),
    over .ob `OAI.NumberTheory.BSD.RADCOM.Sheet.HasPlus.plus `obPlus [.ob, .ob] .plus none,

    plain .cut `Ob.full [.ob] .full,
    plain .cut `Arr.map [.arr, .cut] .map,
    plain .cut `Arr.comap [.arr, .cut] .comap,
    over .cut `Bot.bot `cutBot [] .bot none,
    over .cut `Min.min `cutInf [.cut, .cut] .inf none,
    over .cut `Max.max `cutSup [.cut, .cut] .sup none,

    plain .arr `Ob.fst [.ob, .ob] .fst,
    plain .arr `Ob.snd [.ob, .ob] .snd,
    plain .arr `Ob.inl [.ob, .ob] .inl,
    plain .arr `Ob.inr [.ob, .ob] .inr,
    plain .arr `Ob.id [.ob] .id,
    plain .arr `Ob.zero [.ob, .ob] .zero,
    plain .arr `Arr.comp [.arr, .arr] .comp,
    over .arr `Neg.neg `arrNeg [.arr] .neg (some `neg_on),
    over .arr `HAdd.hAdd `arrAdd [.arr, .arr] .add (some `add_on),
    over .arr `HSub.hSub `arrSub [.arr, .arr] .other (some `expand_sub),
    over .arr `OAI.NumberTheory.BSD.RADCOM.Sheet.HasPlus.plus `arrPlus [.arr, .arr] .other (some `expand_plus),

    over .el `OfNat.ofNat `elZero [] .eZero none,
    over .el `Neg.neg `elNeg [.el] .eNeg none,
    over .el `HAdd.hAdd `elAdd [.el, .el] .eAdd none,
    over .el `HSub.hSub `elSub [.el, .el] .eSub none]

private structure App where
  args : List Node
  fn : Expr
  canonical : Expr
  op : Op
  rule? : Option Name := none
  opaqueTerm : Bool := false

private def splitApp? : Expr → List Kind → List Node → Option (Expr × List Node)
  | e, [], args => some (e, args)
  | .app f x, k :: ks, args => splitApp? f ks (⟨k,x⟩ :: args)
  | _, _, _ => none

/-- Recognize the form of `f x`. Even here we can use congruence to not have
to rely on defeq under projections (`DFunLike.coe`), only at lambda level. -/
private def asApply? (e : Expr) : M (Option App) := do
  let .app (.app fn r) x := e | return none
  unless r.isAppOfArity `OAI.NumberTheory.BSD.RADCOM.Sheet.Arr.run 2 do return none
  let canonical ← template `runHom
  let c ← ctx
  unless ← same r.appFn!.appArg! c.sheet do return none
  unless ← compatible fn canonical do return none
  let lam (f run : Expr) :=
    mkLambda `f .default (c.ty .arr) (mkApp f (mkApp run (.bvar 0)))
  return some {
    args := [⟨.arr, r.appArg!⟩, ⟨.el, x⟩]
    fn := lam fn r.appFn!
    canonical := lam canonical (c.fn `Arr.run)
    op := .apply }

private def knownApp? (k : Kind) (e : Expr) : M (Option App) := do
  let some n := e.getAppFn.constName? | return none
  if k == .el && n == `DFunLike.coe then return ← asApply? e
  let some s := lexicon[(k,n)]? | return none
  let some (fn, args) := splitApp? e s.ins.reverse [] | return none
  if let some t := s.template? then
    let canonical ← template t
    unless ← compatible fn canonical do return none
    let rule? := s.rule?
    return some { args, fn, canonical, op := s.op, rule? }
  else
    let c ← ctx
    let .app head sheet := fn | return none
    unless head.isConstOf n && (← same sheet c.sheet) do return none
    return some { args, fn, canonical := mkApp head c.sheet, op := s.op }

/-- Intern opaque functions modulo definitional equality in each argument
of a common head. -/
private def intern (s : Shape) (f : Expr) : M Expr := do
  if !(← read).cfg.unify then return f
  if let some g := (← get).canonical[(s,f)]? then return g
  let key := (s,f.getAppFn)
  let fs := (← get).fns.getD key []
  for g in fs do
    if ← agree f g then
      modify fun st => { st with canonical := st.canonical.insert (s,f) g }
      return g
  modify fun st =>
    { st with
      fns := st.fns.insert key (f :: fs)
      canonical := st.canonical.insert (s,f) f }
  return f
where
  agree (f g : Expr) : MetaM Bool := do
    let xs := f.getAppArgs
    let ys := g.getAppArgs
    if xs.size != ys.size then return false
    for x in xs, y in ys do
      unless ← same x y do return false
    return true

/-- Opaque applications can still be useful for congruence. Extract a
suffix of nondependent arguments of sheet sorts. -/
private def opaqueApp (k : Kind) (e : Expr) : M App := do
  let (fn,args) ← split 8 e []
  let canonical ← intern ⟨k,args.map Node.kind⟩ fn
  return { args, fn, canonical, op := .other, opaqueTerm := true }
where
  split : Nat → Expr → List Node → M (Expr × List Node)
  | 0, e, args => return (e,args)
  | n+1, e, args => do
    let .app f x := e | return (e,args)
    let ty ← instantiateMVars (← inferType f)
    let .forallE _ d b _ ← reveal ty | return (e,args)
    if b.hasLooseBVars then return (e,args)
    let some k ← kind? d | return (e,args)
    split n f (⟨k,x⟩ :: args)

private def scheduleNorm (i : Idx) : M Unit :=
  modify fun s => { s with norm := s.norm.push i }

private def addApp (i : Idx) (k : Kind) (e : Expr) (a : App) : M Unit := do
  let c ← ctx
  let args ← a.args.mapM fun x => addNode x.kind x.e
  let types : Shape := ⟨k, a.args.map Node.kind⟩
  let path := Path.congList (c.ty k)
    (.conv (types.type c) a.fn a.canonical)
    (a.args.map fun x => .refl (c.ty x.kind) x.e)
  -- Usually syntactic; for DFunLike.coe the conversion is beta reduction.
  let path := (Path.conv (c.ty k) e path.lhs).trans path
  addSig ⟨i, ⟨a.op,k,a.canonical,args⟩, path⟩

  if let some name := a.rule? then
    let h := c.cert name (a.args.map Node.e).toArray
    hypothesis (← inferType h) h

  -- Bring the whole biproduct structure into play.
  let cfg := (← read).cfg
  let biprod := match a.op with
    | .plus => cfg.biproducts
    | .fst | .snd | .inl | .inr => true
    | _ => false
  if biprod then
    if let [x,y] := a.args then
      for n in [`Ob.fst, `Ob.snd, `Ob.inl, `Ob.inr] do
        discard <| addNode .arr (mkApp2 (c.fn n) x.e y.e)

  if a.opaqueTerm then
    if k == .ob then scheduleNorm i
    if k == .arr then
      scheduleNorm (← addNode .ob (c.src e))
      scheduleNorm (← addNode .ob (c.tgt e))

private def discoverNode (i : Idx) (k : Kind) (e : Expr) : M Unit := do
  let c ← ctx
  trace[OAI.NumberTheory.BSD.RADCOM.chase] "#{i}: {e}"
  if k == .arr then
    discard <| addNode .ob (c.src e)
    discard <| addNode .ob (c.tgt e)
  let e' ← reveal e
  if e != e' then
    addEq i (← addNode k e') (.conv (c.ty k) e e')
    return

  if let some a ← knownApp? k e then
    addApp i k e a
  else
    addApp i k e (← opaqueApp k e)

  if let some head := e.getAppFn.constName? then
    for name in (← liftM (m := CoreM) (Triggers.rules false head)) do
      if let some (p,h) ← Triggers.fire? false name e then
        trace[OAI.NumberTheory.BSD.RADCOM.chase] "rule: {name} on #{i}"
        hypothesis p h
      else
        trace[OAI.NumberTheory.BSD.RADCOM.chase] "rule: {name} did not apply on #{i}"

private def discover : M Unit := do
  for _ in [:(← read).cfg.nodes] do
    let i := (← get).cursor
    let some n := (← get).d.nodes[i]? | break
    modify fun s => { s with cursor := i+1 }
    checkSystem "chase terms"
    discoverNode i n.kind n.e

private def parse (norm : NormBatch) (p : Expr) (facts : Array Premise) :
    M (Goal × Diagram) := do
  let g ← goal p
  unless (← get).ready do throwError "chase: no sheet found"
  for f in facts do hypothesis f.type f.proof
  discover

  if (← read).cfg.typing then
    let ids := (← get).norm
    unless ids.isEmpty do
      let xs := ids.map (← get).d.e
      let ys ← norm facts xs
      let t := (← ctx).ty .ob
      for i in ids, x in xs, (y, proof?) in ys do
        if x == y then continue
        trace[OAI.NumberTheory.BSD.RADCOM.chase] "typing: #{i} -> {y}"
        let j ← addNode .ob y
        match proof? with
        | some h => addEq i j (.ofProof t x y (castEqProof t x y h))
        | none => addEq i j (.conv t x y)
      discover

  return (g, (← get).d)

/-- Run the front end. Terms assumed instantiated and rigid. -/
def run (norm : NormBatch) (p : Expr) (facts : Array Premise) (cfg : Config) :
    MetaM (Goal × Diagram) :=
  ((parse norm p facts).run { cfg }).run' {}

end Parse
end OAI.NumberTheory.BSD.RADCOM.Chase
