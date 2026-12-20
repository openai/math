module
public meta import OAI.NumberTheory.BSD.RADCOM.Chase.Parse
public meta import OAI.NumberTheory.BSD.RADCOM.Chase.Rules

/-!
# Chase orchestration
-/

public meta section
namespace OAI.NumberTheory.BSD.RADCOM.Chase
open Lean Meta

namespace Solver

private def move (c : Ctx) (rule : Name) (p q : Path) (h : Expr) : Expr :=
  if p.proof?.isNone && q.proof?.isNone then h
  else c.cert rule #[p.lhs, p.rhs, p.proof, q.lhs, q.rhs, q.proof, h]

/-- An Object for y if e : y = X. -/
private def moveObj (c : Ctx) (X : Object) (e : Path) : Object :=
  if e.proof?.isNone then X
  else
    { X with
      e := e.lhs
      ef := c.cert `to_full #[X.e, X.full.e, X.ef, e.lhs, e.proof]
      ep := c.cert `to_proj #[X.e, X.proj.e, X.ep, e.lhs, e.proof] }

/-- Decoder for the CC classes:
a table handle for cuts/arrows; object data; element generator. -/
structure Info where
  cc : CC
  handles : Array Handle
  objects : Array Object
  elems : Array Vec
  numVars : Nat
  deriving Inhabited

def Info.c (w : Info) : Ctx := w.cc.d.c
def Info.handle (w : Info) (i : Idx) := w.handles[w.cc.rep i]!
def Info.obj (w : Info) (i : Idx) :=
  moveObj w.c w.objects[w.cc.rep i]! (w.cc.path i)
def Info.vec (w : Info) (i : Idx) := w.elems[w.cc.rep i]!

private def initInfo (cc : CC) : GenM Info := do
  let d := cc.d
  let c := d.c
  let n := d.nodes.size
  let mut isProj := Array.replicate n false
  let mut full := Array.replicate n none
  let mut proj := Array.replicate n none
  for s in cc.signatures do
    if let [i] := s.key.args then
      if s.key.op == .full then
        full := full.set! i (some s)
        isProj := isProj.set! s.i true
      if s.key.op == .id then
        proj := proj.set! i (some s)
        isProj := isProj.set! s.i true

  let mut hs := Array.replicate n default
  let mut elems := Array.replicate n (0 : Vec)
  let mut numVars := 0
  for i in cc.reps do
    match d.kind i with
    | .ob => continue
    | .cut => hs := hs.set! i (← API.newCut c (d.e i) isProj[i]!)
    | .arr => hs := hs.set! i (← API.newGraph (d.e i) isProj[i]!)
    | .el =>
      elems := elems.set! i (.atom ⟨numVars, d.e i⟩)
      numVars := numVars+1

  let mut objects := Array.replicate n default
  for i in cc.reps do
    if d.kind i == .ob then
      let x := d.e i
      let (u,ef) ← match full[i]! with
        | some s => pure (hs[s.i]!, s.path.proof)
        | none =>
          let e := mkApp (c.fn `Ob.full) x
          pure (← API.newCut c e true, eqRefl (c.ty .cut) e)
      let (f,ep) ← match proj[i]! with
        | some s => pure (hs[s.i]!, s.path.proof)
        | none =>
          let e := mkApp (c.fn `Ob.id) x
          pure (← API.newGraph e true, eqRefl (c.ty .arr) e)
      let obj := Object.mk x u ef f ep
      if proj[i]!.isNone then
        let endpoint (e : Expr) (k : Name) :=
          moveObj c obj (.ofProof (c.ty .ob) e x (mkApp (c.fn k) x))
        API.typing c f (endpoint (c.src f.e) `Ob.src_id) (endpoint (c.tgt f.e) `Ob.tgt_id)
      objects := objects.set! i obj
  return { cc, handles := hs, objects, elems, numVars }

/-- Temporary composition for addition of non-parallel arrows. -/
private def newComp (c : Ctx) (g h : Handle) : GenM Handle := do
  let e := mkApp2 (c.fn `Arr.comp) g.e h.e
  let f ← API.newGraph e
  API.comp c f g h (eqRefl (c.ty .arr) e)
  return f

private def addSum (w : Info) (f : Handle) (i j : Idx) (e : Expr) : GenM Unit := do
  let g := w.handle i
  let h := w.handle j
  let cc := w.cc
  let d := cc.d
  let c := w.c
  let s := d.src i
  let t := d.tgt i
  if cc.rep s == cc.rep (d.src j) && cc.rep t == cc.rep (d.tgt j) then
    API.sum c f g h (c.cert `sum_par #[f.e, g.e, h.e, e,
      (cc.between s (d.src j)).proof, (cc.between t (d.tgt j)).proof])
  else
    let a := w.obj s
    let b := w.obj t
    let k ← newComp c b.proj (← newComp c h a.proj)
    API.sum c f g k (c.cert `sum_general #[
      f.e, g.e, h.e, e, a.proj.e, b.proj.e, a.ep, b.ep])

/-- Assemble biproducts present in signatures. -/
private def biproducts (w : Info) : GenM Unit := do
  let mut sigs : Std.HashMap (Op × List Idx) Signature := {}
  for s in w.cc.signatures do
    match s.key.op with
    | .fst | .snd | .inl | .inr | .plus => sigs := sigs.insert (s.key.op, s.key.args) s
    | _ => pure ()
  let c := w.c
  for fst in w.cc.signatures do
    if fst.key.op != .fst then continue
    let args := fst.key.args
    let [x,y] := args | continue
    let some snd := sigs[(Op.snd, args)]? | continue
    let some inl := sigs[(Op.inl, args)]? | continue
    let some inr := sigs[(Op.inr, args)]? | continue
    let some plus := sigs[(Op.plus, args)]? | continue
    let a := w.obj x
    let b := w.obj y
    let z := moveObj c (w.obj plus.i) plus.path.symm
    let side (n : Name) (base : Object) (p q i : Signature) :=
      let f := w.handle p.i
      let g := w.handle q.i
      let k := w.handle i.i
      API.side c base.full z.full f g k (c.cert n #[
        base.full.e, z.full.e, f.e, g.e, k.e, a.e, b.e, base.ef, z.ef,
        p.path.proof, q.path.proof, i.path.proof])
    side `side_left a fst snd inl
    side `side_right b snd fst inr

/-- Include stability under projections. By default, on a cut entering a map or
comap, we use the projection at the relevant endpoint. This is particularly
useful for producing *typed* witnesses from arbitrary data in such cuts. -/
private def stability (w : Info) (all : Bool) : GenM Unit := do
  let cc := w.cc
  let d := cc.d
  let mut pairs : Array (Object × Handle) := #[]
  if all then
    let mut objects := #[]
    let mut cuts := #[]
    for i in cc.reps do
      match d.kind i with
      | .cut => cuts := cuts.push (w.handle i)
      | .ob =>
        let x := w.obj i
        objects := objects.push x
        cuts := cuts.push x.full
      | _ => pure ()
    for x in objects do
      for u in cuts do
        pairs := pairs.push (x, u)
  else
    for s in cc.signatures do
      match s.key.op, s.key.args with
      | .map, [i,j] => pairs := pairs.push (w.obj (cc.rep (d.src i)), w.handle j)
      | .comap, [i,j] => pairs := pairs.push (w.obj (cc.rep (d.tgt i)), w.handle j)
      | _, _ => pure ()
  let bot := match cc.signatures.find? (fun s => s.key.op == .bot) with
    | some s => (w.handle s.i).tab
    | none => 0
  let mut seen : Std.HashSet (Tab × Tab) := {}
  for (x, u) in pairs do
    if u.tab != bot then
      let k := (x.proj.tab, u.tab)
      unless seen.contains k do
        seen := seen.insert k
        API.stable w.c x u

private def genRules (w : Info) (cfg : Config) : GenM Unit := do
  let cc := w.cc
  let d := cc.d
  let c := w.c
  for i in cc.reps do
    match d.kind i with
    | .ob => API.proj c (w.obj i)
    | .arr => API.typing c (w.handle i) (w.obj (d.src i)) (w.obj (d.tgt i))
    | _ => pure ()
  for s in cc.signatures do
    let h := w.handle
    let a := h s.i
    let e := s.path.proof
    match s.key.op, s.key.args with
    | .bot, _ => API.bot c a e
    | .inf, [i,j] => API.inf c a (h i) (h j) e
    | .sup, [i,j] => API.sup c a (h i) (h j) e
    | .map, [i,j] => API.map c a (h i) (h j) (w.obj (d.src i)) e
    | .comap, [i,j] => API.comap c a (h i) (h j) (w.obj (d.src i)) e
    | .zero, [i,j] => API.zero c a (d.e i) (d.e j) e
    | .comp, [i,j] => API.comp c a (h i) (h j) e
    | .neg, [i] => API.neg c a (h i) e
    | .add, [i,j] => addSum w a i j e
    | _, _ => pure ()
  stability w cfg.projections
  biproducts w
  for h in d.hyps do
    match h with
    | .le i j proof =>
      API.inclusion c (w.handle i) (w.handle j) (move c `le_move (cc.path i) (cc.path j) proof)
    | .ne i j proof =>
      let x := w.obj i
      let y := w.obj j
      API.distinct c x y proof
      API.distinct c y x (mkApp4 (eqConst ``Ne.symm) (c.ty .ob) x.e y.e proof)
    | .mem .. => pure ()

/-! ## Ground facts -/

private def seedPlus (c : Ctx) (z x y : Vec) (e : Expr) (rule : Name) (sign : Int) : Job :=
  let v := Vec.axpy c x sign y
  let r := Vec.axpy c v (-1) z
  emit 0 ⟨r, 0, c.cert rule #[
    z.e c, x.e c, y.e c, e, v.e c, r.e c, Vec.mixCert c x sign y v, Vec.mixCert c v (-1) z r]⟩

private def seeds (w : Info) : Array Job := Id.run do
  let c := w.c
  let mut out := #[]
  for h in w.cc.d.hyps do
    if let .mem i j proof := h then
      out := out.push (emit (w.handle j).tab
        ⟨w.vec i, 0, move c `m_move (w.cc.path j) (w.cc.path i) proof⟩)
  for s in w.cc.signatures do
    if s.key.kind == .el then
      let z := w.vec s.i
      let e := s.path.proof
      match s.key.op, s.key.args with
      | .eZero, _ => out := out.push (emit 0 ⟨z, 0, c.cert `e_zero #[z.e c, e]⟩)
      | .eNeg, [i] =>
        let x := w.vec i
        let r := Vec.axpy c z 1 x
        out := out.push (emit 0 ⟨r, 0, c.cert `e_neg #[
          z.e c, x.e c, e, r.e c, Vec.mixCert c z 1 x r]⟩)
      | .eAdd, [i,j] => out := out.push (seedPlus c z (w.vec i) (w.vec j) e `e_add 1)
      | .eSub, [i,j] => out := out.push (seedPlus c z (w.vec i) (w.vec j) e `e_sub (-1))
      | .apply, [i,j] =>
        let f := w.handle i
        let x := w.vec j
        out := out.push (emit f.tab ⟨x, z, c.cert `app #[z.e c, f.e, x.e c, e]⟩)
      | _, _ => pure ()
  return out

/-! ## Querying the engine -/

private structure Setup where
  w : Info
  limits : Limits
  prog : Program
  seeds : Array Job

/-- Extra variables and jobs for this query. -/
private structure Extra where
  count : Nat := 0
  jobs : Array Job := #[]

private def query (s : Setup) (t : Tab) (key : Vec) (extra : Extra) : MetaM Expr := do
  checkSystem "chase solver"
  let q : Query := ⟨s.w.c, s.prog, t, key, s.limits⟩
  let r := solve q (s.w.numVars + extra.count) (extra.jobs ++ s.seeds)
  let stats := s!"steps={r.stats.steps}, level={r.stats.level}, vars={r.vars}"
  if s.limits.trace then
    trace[OAI.NumberTheory.BSD.RADCOM.chase] "query t{t}({key.fmt})"
    for msg in r.stats.trace.reverse do trace[OAI.NumberTheory.BSD.RADCOM.chase] "{msg}"
    trace[OAI.NumberTheory.BSD.RADCOM.chase] "{stats}"
  match r.result with
  | .error msg => throwError "{msg} ({stats}). Check parsing and assumptions too; trace.BSD.chase for details."
  | .ok a => return a.pf.get

private def queryEq (s : Setup) (x y : Vec) (extra : Extra) : MetaM Expr := do
  let c := s.w.c
  let v := Vec.axpy c x (-1) y
  let h ← query s 0 v extra
  return c.cert `eqGoal #[x.e c, y.e c, v.e c, Vec.mixCert c x (-1) y v, h]

/-- For universal goals, the query proof can refer to two extra binders
(an element and a proof of membership), as de Bruijn indices 1 and 0.
All the inference on such proofs is by application only; there's no
requirement to abstract in the ambient context or manipulate metavariables. -/
private def universal (s : Setup) (u : Handle) (k : Vec → Job → MetaM Expr) : MetaM Expr := do
  let x := Vec.atom ⟨s.w.numVars, .bvar 1⟩
  let h ← k x (emit u.tab ⟨x, 0, .pure (.bvar 0)⟩)
  let c := s.w.c
  let ty := c.cert `M #[mkApp (c.fn `Cut.sg) u.e, .bvar 0]
  return mkLambda `x .default (c.ty .el) (mkLambda `hx .default ty h)

private def le (s : Setup) (u v : Handle) : MetaM Expr := do
  let c := s.w.c
  if u.tab == v.tab then return c.cert `leRefl #[u.e]
  let h ← universal s u fun x m => query s v.tab x ⟨1, #[m]⟩
  return c.cert `leGoal #[u.e, v.e, h]

private def obEq (cc : CC) (i j : Idx) : MetaM Expr := do
  unless cc.rep i == cc.rep j do
    throwError "chase: need object equality between{indentExpr (cc.d.e i)}\nand{indentExpr (cc.d.e j)}"
  return (cc.between i j).proof

private def appVar (c : Ctx) (f : Handle) (x : Vec) (idx : Nat) : Vec × Job :=
  let y := Vec.atom ⟨idx, c.cert `value #[f.e, x.e c]⟩
  (y, emit f.tab ⟨x, y, c.cert `generate #[f.e, x.e c]⟩)

private def repEq (s : Setup) (i j : Idx) : MetaM Expr := do
  let w := s.w
  let cc := w.cc
  let d := cc.d
  let c := w.c
  match d.kind i with
  | .ob => obEq cc i j
  | .el => queryEq s (w.vec i) (w.vec j) {}
  | .cut =>
    let u := w.handle i
    let v := w.handle j
    return c.cert `cutGoal #[u.e, v.e, ← le s u v, ← le s v u]
  | .arr =>
    let src ← obEq cc (d.src i) (d.src j)
    let tgt ← obEq cc (d.tgt i) (d.tgt j)
    let o := w.obj (d.src i)
    let f := w.handle i
    let g := w.handle j
    let h ← universal s o.full fun x m =>
      let (y,a) := appVar c f x (w.numVars+1)
      let (z,b) := appVar c g x (w.numVars+2)
      queryEq s y z ⟨3, #[m,a,b]⟩
    return c.cert `arrGoal #[f.e, g.e, src, tgt, o.full.e, o.ef, h]

private def prove (s : Setup) (g : Goal) : MetaM Expr := do
  let w := s.w
  let cc := w.cc
  match g with
  | .mk1 g f => return f (← prove s g)
  | .mk2 g h f => return f (← prove s g) (← prove s h)
  | .done pf => return pf
  | .eq i j =>
    let a := cc.rep i
    let b := cc.rep j
    if a == b then return (cc.between i j).proof
    trace[OAI.NumberTheory.BSD.RADCOM.chase] "goal: #{i} = #{j}"
    let pf ← repEq s a b
    let p := (cc.path i).trans (.ofProof (cc.d.ty i) (cc.d.e a) (cc.d.e b) pf)
    return (p.trans (cc.path j).symm).proof
  | .le i j =>
    trace[OAI.NumberTheory.BSD.RADCOM.chase] "goal: #{i} ≤ #{j}"
    let pf ← le s (w.handle i) (w.handle j)
    return move w.c `le_move (cc.path i).symm (cc.path j).symm pf
  | .mem i j =>
    trace[OAI.NumberTheory.BSD.RADCOM.chase] "goal: #{i} ∈ #{j}"
    let pf ← query s (w.handle j).tab (w.vec i) {}
    return move w.c `m_move (cc.path j).symm (cc.path i).symm pf

private def showTrace (w : Info) : MetaM Unit := do
  let cc := w.cc
  for i in [:cc.d.nodes.size] do
    if i != cc.rep i then
      trace[OAI.NumberTheory.BSD.RADCOM.chase] "#{i} = #{cc.rep i}"
  for i in cc.reps do
    match cc.d.kind i with
    | .ob =>
      let o := w.obj i
      trace[OAI.NumberTheory.BSD.RADCOM.chase] "#{i}: full=t{o.full.tab}, id=t{o.proj.tab}"
    | .cut | .arr =>
      trace[OAI.NumberTheory.BSD.RADCOM.chase] "#{i}: t{(w.handle i).tab}"
    | .el =>
      trace[OAI.NumberTheory.BSD.RADCOM.chase] "#{i}: {(w.vec i).fmt}"
  for sig in cc.signatures do
    if sig.key.op != .other then
      trace[OAI.NumberTheory.BSD.RADCOM.chase] "#{sig.i}: {repr sig.key.op} {sig.key.args}"

/-- Called on instantiated inputs; the solver does not assign metavariables
in them. The same goes for the optional normalizer. -/
def run (norm : NormBatch) (p : Expr) (facts : Array Premise) (cfg : Config) : MetaM Expr := do
  let (g, d) ← Parse.run norm p facts cfg
  let cc := CC.close d
  for h in d.hyps do
    if let .ne i j pf := h then
      if cc.rep i == cc.rep j then
        return mkApp2 (mkConst ``False.elim [.zero]) p (mkApp pf (cc.between i j).proof)
  if cfg.projections then
    let n := cc.reps.countP (fun i => d.kind i == .ob)
    let m := cc.reps.countP (fun i => d.kind i == .cut)
    if n * (n + m) > 4096 then throwError "chase: too many projection rules"
  let (w, prog) := initInfo cc {}
  let (_, prog) := genRules w cfg prog
  let t ← isTracingEnabledFor `OAI.NumberTheory.BSD.RADCOM.chase
  if t then showTrace w
  if w.numVars > cfg.vars then throwError "chase: too many initial element terms"
  if cfg.delay > 500 then throwError "chase: delay bound too high"
  let limits : Limits := ⟨cfg.steps, cfg.vars, cfg.delay, t⟩
  prove { w, limits, prog, seeds := seeds w } g

end Solver
end OAI.NumberTheory.BSD.RADCOM.Chase
