module

public import OAI.NumberTheory.BSD.Cat.Wire.Solver
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Closure
public meta import Lean.Meta.SynthInstance

/-!
# Parsing string diagram goals

Shared by the Stage and SMC tactics. Reason at the most abstract
level: prove equality of diagrams in a variable ambient category, on
variable atomic object, hom and iso inputs; apply this lemma to the
goal. This avoids reductions inside complex concrete instances.
-/

public meta section

namespace OAI.NumberTheory.BSD.Cat.Wire.Parse
open Lean Meta Elab Tactic Solver


/- Category-specific dictionary, for the common shape of the two APIs. -/

structure Dict where
  category : Name
  tensorInst : Name
  obj : Name
  pair : Name
  pair' : Name
  unit : Name
  unit' : Name
  hom : Name
  iso : Name
  id : Name
  comp : Name
  tensor : Name
  tensor' : Name
  iHom : Name
  iInv? : Option Name
  symm : Name
  refl : Name
  trans : Name
  iTensor : Name
  assoc : Name
  assoc' : Name
  braid : Name
  braid' : Name
  left : Name
  left' : Name
  right : Name
  right' : Name
  u : List Level → Level
  v : List Level → Level
  bridgeCat : Name
  bridgeMon : Name
  bridgeSym : Name
  -- lemmas
  ext : Name
  undo : Bool → Name
  eComp : Name
  eTensor : Name
  eSymm : Bool → Option Name
  eRefl : Bool → Name
  eTrans : Bool → Name
  eITensor : Bool → Name

private structure Ctx extends Dict where
  us : List Level
  categoryVal : Expr
  tensorVal : Expr
  c : Expr
  t : Expr
  merge : Bool

private def Ctx.call (d : Ctx) (n : Name) (xs : Array Expr) : Expr :=
  mkAppN (mkApp (mkConst n d.us) d.c) xs

private def Ctx.ten (d : Ctx) (n : Name) (xs : Array Expr) : Expr :=
  mkAppN (d.call n #[d.t]) xs

private def Ctx.ambient (d : Ctx) : Ambient where
  levels := [d.v d.us, d.u d.us]
  args := #[d.call d.obj #[], d.call d.bridgeCat #[], d.ten d.bridgeMon #[], d.ten d.bridgeSym #[]]
  pair x y := d.ten d.pair #[x,y]
  unit := d.ten d.unit #[]

private structure Binder where
  name : Name
  formal : Expr
  type : Expr
  actual : Expr

private structure Obj where
  formal : Expr
  wires : Wires Expr
  size : Nat

private structure Parsed where
  binders : Array Binder := #[]
  atoms : Std.HashMap (Expr × Expr) Expr := {}
  objs : Std.HashMap Expr Obj := {}
  nodes : Nat := 0
  width : Nat := 0
  boxes : Nat := 0

private abbrev M := StateT Parsed MetaM

/-! ### Abstraction -/

private def bindVar (name : Name) (type actual : Expr) : M Expr := do
  let formal := mkFVar (← mkFreshFVarId)
  modify fun s => {s with binders := s.binders.push {name, formal, type, actual}}
  return formal

private def atom (d : Ctx) (name : Name) (type actual : Expr) : M Expr := do
  let key := (type, actual)
  if let some r := (← get).atoms[key]? then return r
  let found? ← if !d.merge then pure none else
    (← get).binders.findM? fun b => do
      if b.type != type then return false
      liftM (m := MetaM) <| withReducible <| withNewMCtxDepth <| isDefEq actual b.actual
  let r ← match found? with
    | none => bindVar name type actual
    | some b => pure b.formal
  modify fun s => {s with atoms := s.atoms.insert key r}
  return r

private def finish (type proof : Expr) : M Expr := do
  let bs := (← get).binders
  let xs := bs.map (·.formal)
  let mut target := type.abstract xs
  let mut pr := (ShareCommon.shareCommon' proof).abstract xs
  let mut i := bs.size
  for b in bs.reverse do
    i := i - 1
    let ty := b.type.abstractRange i xs
    target := .forallE b.name ty target .default
    pr := .lam b.name ty pr .default
  let lem ← mkAuxTheorem target pr
  return mkAppN lem (bs.map (·.actual))

private def realize (s : Parsed) (x : Expr) :=
  x.replaceFVars (s.binders.map (·.formal)) (s.binders.map (·.actual))

/-! ### Parsing objects -/

private def depthLimit := 512

private def head (e : Expr) : Expr := Id.run do
  let mut r := e
  for _ in [:depthLimit] do
    if r.isHeadBetaTarget then
      r := r.headBeta
      continue
    match r.getAppFn with
    | .letE _ _ v b _ => r := mkAppN (b.instantiate1 v) r.getAppArgs
    | .mdata _ f => r := mkAppN f r.getAppArgs
    | .const ``id _ =>
      let a := r.getAppArgs
      let some v := a[1]? | break
      r := mkAppN v (a.extract 2)
    | _ => break
  return r


-- On recognizing a constructor, check ambient and ports. Don't assume
-- instances, tensor factors etc. are uniquely determined by their results.
private def checkCat (d : Ctx) (e cat : Expr) : MetaM Unit := do
  let ls := e.getAppFn.constLevels!
  unless ls == d.us || ls.map Level.normalize == d.us.map Level.normalize do
    throwError "different universes in {e}"
  if cat != d.categoryVal then
    unless ← withNewMCtxDepth <| isDefEq cat d.categoryVal do
      throwError "different category in {e}"

private def checkTensor (d : Ctx) (e cat inst : Expr) : MetaM Unit := do
  checkCat d e cat
  if inst != d.tensorVal then
    unless ← withNewMCtxDepth <| isDefEq inst d.tensorVal do
      throwError "different tensor instance in {e}"

private def same (x y : Obj) : M Unit := do
  unless x.formal == y.formal do
    let s ← get
    throwError "wire type mismatch; make objects syntactically uniform. Comparing\n  \
      {realize s x.formal}\nand\n  {realize s y.formal}"

private def emp (d : Ctx) : Obj :=
  ⟨d.ten d.unit #[], .unit, 1⟩

private def pair (d : Ctx) (x y : Obj) : Obj :=
  ⟨d.ten d.pair #[x.formal,y.formal], .pair x.wires y.wires, x.size + y.size⟩

private def isCtor (e : Expr) (n m : Name) :=
  e.isAppOf n || e.isAppOf m

private def parseObjAux (d : Ctx) : Nat → Expr → M Obj
  | 0, _ => throwError "object expression too deep"
  | fuel+1, e => do
    let e := head e
    if let some r := (← get).objs[e]? then return r
    checkSystem "string diagram"
    let r ← if isCtor e d.unit d.unit' then do
        let #[c,t] := e.getAppArgs | throwError "unit arity"
        checkTensor d e c t
        pure (emp d)
      else if isCtor e d.pair d.pair' then do
        let #[c,t,x,y] := e.getAppArgs | throwError "tensor arity"
        checkTensor d e c t
        pure (pair d (← parseObjAux d fuel x) (← parseObjAux d fuel y))
      else do
        let a ← atom d `X (d.call d.obj #[]) e
        pure ⟨a, .atom a, 1⟩
    if r.size > 2048 then throwError "object tensor expression too wide"
    modify fun s => {s with objs := s.objs.insert e r}
    return r

private def obj (d : Ctx) : Expr → M Obj :=
  parseObjAux d depthLimit

private def tick : M Unit := do
  modify fun s => {s with nodes := s.nodes+1}
  if (← get).nodes > 4096 then throwError "diagram expression too large"

private def tickBox (x y : Obj) : M Unit := do
  modify fun s => {s with boxes := s.boxes+1, width := s.width + x.size + y.size}
  let s ← get
  if s.boxes > 256 || s.width > 2048 then
    throwError "too many box ports"

/-! ### Parsing isomorphisms and morphisms -/

private def two (x y : Obj) := #[x.formal,y.formal]

-- Structural isos; the API of each category agrees with the mathlib
-- bridge definitionally on these constructors, including inverses.
private structure Wire where
  src : Obj
  dst : Obj
  formal : Expr
  op : Bool → Structural

private def structure? (d : Ctx) (i : Expr) : M (Option Wire) := do
  if isCtor i d.assoc d.assoc' then
    let #[c,t,x,y,z] := i.getAppArgs | throwError "associator arity"
    checkTensor d i c t
    let x ← obj d x
    let y ← obj d y
    let z ← obj d z
    return some ⟨pair d (pair d x y) z, pair d x (pair d y z),
      d.ten d.assoc #[x.formal,y.formal,z.formal], .assoc⟩
  if isCtor i d.braid d.braid' then
    let #[c,t,x,y] := i.getAppArgs | throwError "braiding arity"
    checkTensor d i c t
    let x ← obj d x
    let y ← obj d y
    return some ⟨pair d x y, pair d y x, d.ten d.braid (two x y), .braid⟩
  if isCtor i d.left d.left' then
    let #[c,t,x] := i.getAppArgs | throwError "left unitor arity"
    checkTensor d i c t
    let x ← obj d x
    return some ⟨pair d (emp d) x, x, d.ten d.left #[x.formal], .left⟩
  if isCtor i d.right d.right' then
    let #[c,t,x] := i.getAppArgs | throwError "right unitor arity"
    checkTensor d i c t
    let x ← obj d x
    return some ⟨pair d x (emp d), x, d.ten d.right #[x.formal], .right⟩
  return none

private def checkPorts (d : Ctx) (x y : Obj) (x' y' : Expr) : M Unit := do
  same x (← obj d x')
  same y (← obj d y')

private structure TensorHead where
  l₁ : Obj
  l₂ : Obj
  r₁ : Obj
  r₂ : Obj
  f : Expr
  g : Expr

private def TensorHead.args (h : TensorHead) (f g : Expr) : Array Expr :=
  #[h.l₁.formal,h.l₂.formal,h.r₁.formal,h.r₂.formal,f,g]

private def parseTensor (d : Ctx) (x y : Obj) (i : Expr) : M TensorHead := do
  let #[c,t,l₁,l₂,r₁,r₂,f,g] := i.getAppArgs | throwError "tensor map arity"
  checkTensor d i c t
  let l₁ ← obj d l₁
  let l₂ ← obj d l₂
  let r₁ ← obj d r₁
  let r₂ ← obj d r₂
  same x (pair d l₁ r₁)
  same y (pair d l₂ r₂)
  return ⟨l₁,l₂,r₁,r₂,f,g⟩

private def arrow (d : Ctx) (x y : Obj) (inv : Bool) (i : Expr) : Expr :=
  let args := #[x.formal,y.formal,i]
  if !inv then d.call d.iHom args
  else if let some n := d.iInv? then d.call n args
  else d.call d.iHom #[y.formal,x.formal,d.call d.symm args]

-- Returns formal iso and diagram; its hom is syntactically `arrow inv formal`.
private def parseIso (d : Ctx) : Nat → Obj → Obj → Expr → Bool → M (Expr × Diagram)
  | 0, _, _, _, _ => throwError "isomorphism too deep"
  | fuel+1, x, y, i, inv => do
    tick
    let i := head i
    let hom := arrow d x y inv

    if let some w ← structure? d i then
      same x w.src
      same y w.dst
      return (w.formal, .wire (w.op inv) (hom w.formal))

    if i.isAppOf d.refl then
      let #[c,x'] := i.getAppArgs | throwError "refl arity"
      checkCat d i c
      same x y
      same x (← obj d x')
      let args := #[x.formal]
      let f := d.call d.refl args
      let dia := Diagram.wire .id (d.call d.id args)
      return (f, .via dia (hom f) (d.call (d.eRefl inv) args))

    if i.isAppOf d.symm then
      let #[c,y',x',g] := i.getAppArgs | throwError "symm arity"
      checkCat d i c
      checkPorts d x y x' y'
      let (g, dia) ← parseIso d fuel y x g (!inv)
      let args := #[y.formal,x.formal,g]
      let f := d.call d.symm args
      let some n := d.eSymm inv | return (f, dia)
      return (f, .via dia (hom f) (d.call n args))

    if i.isAppOf d.trans then
      let #[c,x',z,y',a,b] := i.getAppArgs | throwError "trans arity"
      checkCat d i c
      checkPorts d x y x' y'
      let z ← obj d z
      let (a,da) ← parseIso d fuel x z a inv
      let (b,db) ← parseIso d fuel z y b inv
      let args := #[x.formal,z.formal,y.formal,a,b]
      let f := d.call d.trans args
      let pr := d.call (d.eTrans inv) args
      return (f, if inv then .seq db da (hom f) pr else .seq da db (hom f) pr)

    if i.isAppOf d.iTensor then
      let h ← parseTensor d x y i
      let (a,da) ← parseIso d fuel h.l₁ h.l₂ h.f inv
      let (b,db) ← parseIso d fuel h.r₁ h.r₂ h.g inv
      let args := h.args a b
      let f := d.ten d.iTensor args
      return (f, .par da db (hom f) (d.ten (d.eITensor inv) args))

    tickBox x y
    let f ← atom d `e (d.call d.iso (two x y)) i
    let undo := d.call (d.undo inv) #[x.formal,y.formal,f]
    let box := Box.mk (hom f) (some (arrow d x y (!inv) f, undo))
    return (f, .box box (if inv then x.wires else y.wires))

private def parseHom (d : Ctx) : Nat → Obj → Obj → Expr → M Diagram
  | 0, _, _, _ => throwError "morphism too deep"
  | fuel+1, x, y, i => do
    tick
    let i := head i

    if i.isAppOf d.id then
      let #[c,x'] := i.getAppArgs | throwError "id arity"
      checkCat d i c
      same x y
      same x (← obj d x')
      return .wire .id (d.call d.id #[x.formal])

    if i.isAppOf d.comp then
      let #[c,x',z,y',b,a] := i.getAppArgs | throwError "composition arity"
      checkCat d i c
      checkPorts d x y x' y'
      let z ← obj d z
      let da ← parseHom d fuel x z a
      let db ← parseHom d fuel z y b
      let args := #[x.formal,z.formal,y.formal,db.hom,da.hom]
      return .seq da db (d.call d.comp args) (d.call d.eComp args)

    if isCtor i d.tensor d.tensor' then
      let h ← parseTensor d x y i
      let da ← parseHom d fuel h.l₁ h.l₂ h.f
      let db ← parseHom d fuel h.r₁ h.r₂ h.g
      let args := h.args da.hom db.hom
      return .par da db (d.ten d.tensor args) (d.ten d.eTensor args)

    if i.isAppOf d.iHom then
      let #[c,x',y',a] := i.getAppArgs | throwError "iso hom arity"
      checkCat d i c
      checkPorts d x y x' y'
      return (← parseIso d fuel x y a false).2

    if d.iInv?.any (fun n => i.isAppOf n) then
      let #[c,y',x',a] := i.getAppArgs | throwError "iso inv arity"
      checkCat d i c
      checkPorts d x y x' y'
      return (← parseIso d fuel y x a true).2

    tickBox x y
    let f ← atom d `f (d.call d.hom (two x y)) i
    return .box ⟨f,none⟩ y.wires

/-! ### Solving an equality goal -/

private def invoke (d : Ctx) (x : Obj) (f g : Diagram) : M Expr :=
  match prove d.ambient x.wires f g with
  | .ok pr => pure pr
  | .error msg => throwError "{msg}"

private def run (dict : Dict) (merge : Bool) (target : Expr) : M Expr := do
  if target.hasExprMVar then throwError "string diagram: goal contains metavariables"
  let some (ty,lhs,rhs) := (head target).eq?
    | throwError "string diagram: expected an equality"
  let ty := head ty
  let isIso := ty.isAppOfArity dict.iso 3
  unless isIso || ty.isAppOfArity dict.hom 3 do
    throwError "string diagram: expected equality on morphisms or isomorphisms"

  let #[categoryVal,x,y] := ty.getAppArgs | throwError "arity"
  let us := ty.getAppFn.constLevels!
  let mkTensor (arg : Expr) := mkApp (mkConst dict.tensorInst us) arg
  let tensorVal ← instantiateMVars (← synthInstance (mkTensor categoryVal))
  let c ← bindVar `C (mkConst dict.category us) categoryVal
  let t ← bindVar `monoidal (mkTensor c) tensorVal
  let d : Ctx := { dict with categoryVal, tensorVal, us, c, t, merge }
  let x ← obj d x
  let y ← obj d y

  let ty := d.call (if isIso then d.iso else d.hom) (two x y)
  let goal := mkApp (mkConst ``Eq [(d.v us).succ]) ty
  if isIso then
    let (f,df) ← parseIso d depthLimit x y lhs false
    let (g,dg) ← parseIso d depthLimit x y rhs false
    let pr ← invoke d x df dg
    finish (mkApp2 goal f g) (d.call d.ext #[x.formal,y.formal,f,g,pr])
  else
    let df ← parseHom d depthLimit x y lhs
    let dg ← parseHom d depthLimit x y rhs
    finish (mkApp2 goal df.hom dg.hom) (← invoke d x df dg)

def eval (dict : Dict) (merge : Bool) : TacticM Unit :=
  liftMetaFinishingTactic fun goal => goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let proof ← (run dict merge target).run' {}
    goal.assign proof

end OAI.NumberTheory.BSD.Cat.Wire.Parse
