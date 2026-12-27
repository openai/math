module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance.Basic

/-!
# The `dance` tactic

A `Chart` identifies the tensor system of a point type. On the
`letters` board, comparing `((x ⊗ₛ y) ⊗ₛ z).perm e` with
`y ⊗ₛ (z ⊗ₛ x).perm f` leaves the label equation
`∀ a b c, e ((a,b),c) = (b, f (c,a))`. On `registers`, prove the
corresponding equation at each index. On `axes`, prove one equation
for each input summand.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance

namespace Tactic

open Lean Meta

meta section

/-! ## Input recognition -/

/-- Checked application with all arguments supplied, not unfolding result type.
The loop instantiates binders in batches (j is where the current batch starts). -/
def apps (f : Expr) (xs : Array Expr) : MetaM Expr := do
  let mut ty ← inferType f
  let mut j := 0
  let mut r := f
  for h : i in [:xs.size] do
    unless ty.isForall do
      ty ← whnf (ty.instantiateRevRange j i xs)
      j := i
    let .forallE _ d b _ := ty | throwError "function expected at {r}"
    let x := xs[i]
    unless ← isDefEq (d.instantiateRevRange j i xs) (← inferType x) do
      throwAppTypeMismatch r x
    r := mkApp r x
    ty := b
  return r

structure Context where
  b : Expr
  s : Expr
  levels : List Level

def Context.build (c : Context) (n : Name) (args : Array Expr := #[]) : MetaM Expr :=
  apps (mkConst n c.levels) (#[c.b, c.s] ++ args)

structure Point where
  obj : Expr
  val : Expr

/-- Recover an index from a type, either syntactically or through `Chart`. -/
def recover (ty : Expr) : MetaM (Context × Expr) := do
  let ty := (← instantiateMVars ty).headBeta
  if ty.isAppOfArity' ``System.Pt 3 then
    let #[b, s, a] := ty.getAppArgs' | failure
    return (⟨b, s, ty.getAppFn'.constLevels!⟩, a)
  let head ← apps (← mkConstWithFreshMVarLevels ``Chart) #[ty]
  let (xs, _, _) ← forallMetaTelescope (← inferType head)
  let problem := mkAppN head xs
  discard <| synthInstance problem
  let p ← instantiateMVars problem
  if p.hasExprMVar then throwError "dance: unresolved metavariable in {p}"
  let #[_, b, s, a] := p.getAppArgs | failure
  return (⟨b, s, p.getAppFn.constLevels!⟩, a)

/--
Recover only the index; if heads or charts are ambiguous, constructing the Link proof with
it later may fail. We always use the system inferred from the goal.
-/
def objectOf (x : Expr) : MetaM Expr :=
  return (← recover (← inferType x)).2

/-- Conservative equality test; no assignment of caller metavariables. -/
def same (x y : Expr) : MetaM Bool :=
  withNewMCtxDepth <| withReducibleAndInstances do
    if x == y then return true
    return (← isDefEq (← inferType x) (← inferType y)) && (← isDefEq x y)

-- Identify binary ops by application head/arity and two argument positions.
structure OpHead where
  name : Name
  arity : Nat
  i : Nat
  j : Nat

def OpHead.match? (h : OpHead) (e : Expr) : Option (Expr × Expr) := do
  guard (e.isAppOfArity' h.name h.arity)
  let xs := e.getAppArgs'
  return (← xs[h.i]?, ← xs[h.j]?)

def opHead? (op : Expr) : MetaM (Option OpHead) := do
  forallBoundedTelescope (← inferType op) (some 4) fun xs _ => do
    let #[_, _, x, y] := xs | failure
    let body := (mkAppN op xs).headBeta
    let args := body.getAppArgs'
    return do
      let name ← body.getAppFn'.constName?
      let i ← args.findIdx? (fun e => e.consumeMData == x)
      let j ← args.findIdx? (fun e => e.consumeMData == y)
      some ⟨name, args.size, i, j⟩

structure Heads where
  tensor : List OpHead := [⟨``System.ten, 6, 4, 5⟩]
  put : List OpHead := [⟨``System.put, 6, 4, 5⟩]
  unit? : Option Expr := none

def Heads.make (c : Context) : MetaM Heads := do
  let h : Heads := {}
  let s ← whnf c.s
  unless s.isAppOfArity' ``System.mk 11 do return h
  let #[_, _, u, t, p, _, _, _, _, _, _] := s.getAppArgs' | failure
  return {
    tensor := h.tensor ++ (← opHead? t).toList
    put := h.put ++ (← opHead? p).toList
    unit? := some u.headBeta
  }

def Heads.isUnit (h : Heads) (e : Expr) : MetaM Bool := do
  if e.isAppOfArity' ``System.unit 2 then return true
  let some u := h.unit? | return false
  unless e.getAppFn'.constName? == u.getAppFn'.constName? do return false
  same e u

inductive Term where
  | atom (id : Nat) (x : Point)
  | unit
  | tensor (x y : Term)
  | put (obj perm : Expr) (x : Term)

structure Seen where
  count : Nat := 0
  atoms : Array Point := #[]

def parse (h : Heads) (depth : Nat) (e : Expr) : StateT Seen MetaM Term := do
  let depth+1 := depth | throwError "dance: term too deep"
  modify fun s => {s with count := s.count + 1}
  if (← get).count > 128 then throwError "dance: term too large"
  let e := e.headBeta
  if ← h.isUnit e then return .unit
  if let some (x, y) := h.tensor.findSome? (·.match? e) then
    return .tensor (← parse h depth x) (← parse h depth y)
  if let some (m, x) := h.put.findSome? (·.match? e) then
    return .put (← objectOf e) m (← parse h depth x)
  let x := ⟨← objectOf e, e⟩
  modifyGet fun s => (.atom s.atoms.size x, {s with atoms := s.atoms.push x})

def matchOne (x : Point) (ys : List (Point × Nat)) (hint : Option Nat) : MetaM Nat := do
  if let some h := hint then
    let some (y, j) := ys.find? (·.2 + 1 == h)
      | throwError "dance: no unmatched RHS atom at position {h}"
    unless (← isDefEq (← inferType x.val) (← inferType y.val)) && (← isDefEq x.val y.val) do
      throwError "dance: atoms {x.val} and {y.val} don't match"
    return j
  if let some (_, j) := ys.find? (·.1.val == x.val) then return j
  if let some (_, j) ← ys.findM? (same x.val ·.1.val) then return j
  throwError "dance: no atom matching {x.val}; use explicit hints if not reducibly equal"

/-- Permutation matching atom occurrences; maps RHS positions to LHS positions. -/
def matchAtoms (xs ys : Array Point) (hints : Array Nat) : MetaM (Array Nat) := do
  unless xs.size == ys.size do
    throwError "dance: {xs.size} atoms on LHS, {ys.size} on RHS"
  if hints.size > xs.size then throwError "dance: more hints than atoms ({xs.size})"
  let mut left := ys.zipIdx.toList
  let mut perm := Array.replicate xs.size 0
  for (x, i) in xs.zipIdx do
    let j ← matchOne x left hints[i]?
    left := left.eraseP (·.2 == j)
    perm := perm.setIfInBounds j i
  return perm

def Term.relabel (perm : Array Nat) : Term → Term
  | .atom i x => .atom (perm[i]?.getD i) x
  | .unit => .unit
  | .tensor x y => .tensor (x.relabel perm) (y.relabel perm)
  | .put a m x => .put a m (x.relabel perm)

/-! ## Building Links -/

/-- Points recovered from syntax and charts are only guesses; the helpers here build
Link terms by checked application. -/
structure Arrow where
  src : Point
  tgt : Point
  pf : Expr

def Arrow.isId (f : Arrow) : Bool :=
  f.pf.isAppOf ``System.Link.refl

namespace Context

def toPoint (val : Expr) : MetaM Point := do
  let #[_, _, obj] := (← inferType val).getAppArgs | failure
  return ⟨obj, val⟩

def unit (c : Context) : MetaM Point := do
  toPoint (← c.build ``System.unit)

def tensor (c : Context) (x y : Point) : MetaM Point := do
  toPoint (← c.build ``System.ten #[x.obj, y.obj, x.val, y.val])

def mkArrow (c : Context) (name : Name) (args : Array Expr) : MetaM Arrow := do
  let pf ← c.build name args
  let #[_, _, a, b, x, y] := (← inferType pf).getAppArgs | failure
  return ⟨⟨a, x⟩,⟨b, y⟩, pf⟩

def step (c : Context) (name : Name) (xs : Array Point) (more : Array Expr := #[]) :
    MetaM Arrow :=
  c.mkArrow name ((xs.map (·.obj)) ++ xs.map (·.val) ++ more)

def refl (c : Context) (x : Point) : MetaM Arrow :=
  c.step ``System.Link.refl #[x]

def trans (c : Context) (f g : Arrow) : MetaM Arrow :=
  if f.isId then pure g
  else if g.isId then pure f
  else c.step ``System.Link.trans #[f.src, f.tgt, g.tgt] #[f.pf, g.pf]

def pair (c : Context) (f g : Arrow) : MetaM Arrow := do
  if f.isId && g.isId then
    return ← c.refl (← c.tensor f.src g.src)
  c.step ``System.Link.pair #[f.src, f.tgt, g.src, g.tgt] #[f.pf, g.pf]

def move (c : Context) (x : Point) (obj perm : Expr) : MetaM Arrow :=
  c.mkArrow ``System.Link.move #[x.obj, obj, x.val, perm]

end Context

/-- Tensor tree without units or permutations. -/
inductive Tree where
  | leaf (id : Nat) (pt : Point)
  | branch (left right : Tree) (pt : Point)

def Tree.pt : Tree → Point
  | .leaf _ x | .branch _ _ x => x

def Context.branch (c : Context) (x y : Tree) : MetaM Tree :=
  return .branch x y (← c.tensor x.pt y.pt)

/-- Link from the point of the tree (or unit if absent) to the point of the term. -/
def stripUnits (c : Context) : Term → MetaM (Option Tree × Arrow)
  | .atom i x => return (some (.leaf i x), ← c.refl x)
  | .unit => return (none, ← c.refl (← c.unit))
  | .put obj m s => do
    let (x, f) ← stripUnits c s
    return (x, ← c.trans f (← c.move f.tgt obj m))
  | .tensor s t => do
    let (x, f) ← stripUnits c s
    let (y, g) ← stripUnits c t
    let p ← c.pair f g
    match x, y with
    | none, _ =>
      return (y, ← c.trans (← c.step ``System.Link.withLeft #[g.src]) p)
    | some _, none =>
      return (x, ← c.trans (← c.step ``System.Link.withRight #[f.src]) p)
    | some l, some r =>
      return (some (.branch l r p.src), p)

/-- Partition of a tree according to a predicate on leaves. -/
inductive Cut where
  | left
  | right
  /-- Nonempty parts, Link from their tensor to the original tree point. -/
  | both (x y : Tree) (f : Arrow)

def cut (c : Context) (p : Nat → Bool) : Tree → MetaM Cut
  | .leaf i _ => return if p i then .left else .right
  | .branch a b pt => do
    match ← cut c p a, ← cut c p b with
    | .left, .left => return .left
    | .right, .right => return .right
    | .left, .right => return .both a b (← c.refl pt)
    | .right, .left => return .both b a (← c.step ``System.Link.swap #[b.pt, a.pt])
    | .left, .both y z g =>
      let r ← c.step ``System.Link.assoc #[a.pt, y.pt, z.pt]
      return .both (← c.branch a y) z (← c.trans r (← c.pair (← c.refl a.pt) g))
    | .right, .both y z g =>
      let r ← c.step ``System.Link.cutRM #[a.pt, y.pt, z.pt]
      return .both y (← c.branch a z) (← c.trans r (← c.pair (← c.refl a.pt) g))
    | .both x y f, .left =>
      let r ← c.step ``System.Link.cutML #[x.pt, y.pt, b.pt]
      return .both (← c.branch x b) y (← c.trans r (← c.pair f (← c.refl b.pt)))
    | .both x y f, .right =>
      let r ← c.step ``System.Link.cutMR #[x.pt, y.pt, b.pt]
      return .both x (← c.branch y b) (← c.trans r (← c.pair f (← c.refl b.pt)))
    | .both x y f, .both z t g =>
      let r ← c.step ``System.Link.cutMM #[x.pt, y.pt, z.pt, t.pt]
      return .both (← c.branch x z) (← c.branch y t) (← c.trans r (← c.pair f g))

def Tree.firstId : Tree → Nat
  | .leaf i _ => i
  | .branch a .. => a.firstId

/-- Assuming trees carry the same atom indices, sorted on the left. -/
def align (c : Context) (s t : Tree) : MetaM Arrow :=
  match s with
  | .leaf _ x => c.refl x
  | .branch a b _ => do
    let k := b.firstId
    let .both x y r ← cut c (· < k) t | failure
    c.trans (← c.pair (← align c a x) (← align c b y)) r

/-- Intermediate state. `closer` takes a proof of permutation equality as input. -/
structure Dance where
  c : Context
  rootObj : Expr
  atoms : Array Point
  lhs : Term
  rhs : Term
  source : Option Tree
  f : Arrow
  closer : Expr

/-- Build links with common source, reducing to equality of their permutations. -/
def prepare (ty x y : Expr) (hints : Array Nat) : MetaM Dance := do
  let (c, rootObj) ← recover ty
  let h ← Heads.make c
  let (lhs, xs) ← (parse h 64 x).run {}
  let (rhs, ys) ← (parse h 64 y).run {}
  let rhs := rhs.relabel (← matchAtoms xs.atoms ys.atoms hints)
  let (s, f) ← stripUnits c lhs
  let (t, g) ← stripUnits c rhs
  let g ← match s, t with
    | none, none => pure g
    | some s, some t => c.trans (← align c s t) g
    | _, _ => failure
  let closer ← c.build ``System.Link.finish
    #[f.src.obj, f.tgt.obj, f.src.val, f.tgt.val, g.tgt.val, f.pf, g.pf]
  return ⟨c, rootObj, xs.atoms, lhs, rhs, s, f, closer⟩

end -- meta section

/-! ## Arrow equality by labels -/

open BSD.H.Row

@[expose] public def eqvFun {α β : Type} (e : α ≃ β) : α → β := ⇑e

public theorem reindex_ext {A B : Slot} {e f : Reindex A B}
    (h : ∀ i x, e i x = f i x) : e = f :=
  funext fun i => Equiv.ext (h i)

meta section

inductive Lens where
  | prod
  | slot
  | sum

def lens? (D : Dance) : MetaM (Option Lens) := do
  let b := D.c.b
  if ← same b (mkConst ``letters) then return some .prod
  if ← same b (mkConst ``registers) then return some .slot
  if ← same b (mkConst ``axes) then return some .sum
  return none

def Lens.field (l : Lens) (obj : Expr) : MetaM Expr := do
  let (proj, ctor) :=
    match l with
    | .prod => (``Letters.X, ``Letters.mk)
    | .slot => (``Register.X, ``Register.mk)
    | .sum => (``Axes.X, ``Axes.mk)
  let raw ← apps (mkConst proj) #[obj]
  let w ← whnf obj
  if w.getAppFn'.isConstOf ctor then
    if let some x := w.getAppArgs'[0]? then return x.headBeta
  return raw

def labelType (step : Option Expr) (obj : Expr) : MetaM Expr := do
  if let some i := step then
    let x ← Lens.slot.field obj
    apps (mkConst ``Shape.atIdx) #[mkConst ``Nat, x, i]
  else Lens.prod.field obj

def two (name : Name) (expectedTy : Expr) : MetaM (Expr × Expr) := do
  let w ← whnf expectedTy
  unless w.isAppOfArity' name 2 do throwError "expected {name}, got {expectedTy}"
  let #[a, b] := w.getAppArgs' | failure
  return (a, b)

def asFunction (e : Expr) : MetaM (Expr × Expr) := do
  let (a, b) ← two ``Equiv (← inferType e)
  let f ← apps (mkConst ``eqvFun) #[a, b, e]
  let some out ← unfoldDefinition? f | failure
  return (a, out)

def two0 (name : Name) : Expr := mkConst name [.zero, .zero]

/-- Evaluate a product-label term on a tuple of leaf labels. -/
def prodLabel (step : Option Expr) (vals : Array Expr) (ty : Expr) : Term → MetaM Expr
  | .atom i _ => if let some v := vals[i]? then pure v else failure
  | .unit => pure <| mkConst ``Unit.unit
  | .tensor x y => do
    let (a, b) ← two ``Prod ty
    apps (two0 ``Prod.mk) #[a, b, ← prodLabel step vals a x, ← prodLabel step vals b y]
  | .put _ m x => do
    let (a, f) ← asFunction (← apps m step.toArray)
    apps f #[← prodLabel step vals a x]

def eq0 (a x y : Expr) : MetaM Expr :=
  apps (mkConst ``Eq [.one]) #[a, x, y]

def prodGoalAt (D : Dance) (step : Option Expr) : MetaM Expr := do
  withLocalDeclsD (D.atoms.map fun x => (`a, fun _ => labelType step x.obj)) fun vals => do
    let ty ← labelType step D.rootObj
    let x ← prodLabel step vals ty D.lhs
    let y ← prodLabel step vals ty D.rhs
    mkForallFVars vals (← eq0 ty x y)

/-- Evaluate a sum-label term on each single leaf injection. -/
def sumLabel (idx : Nat) (val : Expr) (ty : Expr) : Term → MetaM (Option Expr)
  | .atom i _ => return if i == idx then some val else none
  | .unit => return none
  | .tensor x y => do
    let (a, b) ← two ``Sum ty
    if let some v ← sumLabel idx val a x then
      return some (← apps (two0 ``Sum.inl) #[a, b, v])
    if let some v ← sumLabel idx val b y then
      return some (← apps (two0 ``Sum.inr) #[a, b, v])
    return none
  | .put _ e x => do
    let (a, f) ← asFunction e
    (← sumLabel idx val a x).mapM fun v => apps f #[v]

/-- The goals left to the tactic caller. -/
def labelGoals (l : Lens) (D : Dance) : MetaM (Array Expr) := do
  match l with
  | .prod => return #[← prodGoalAt D none]
  | .slot =>
    withLocalDeclD `i (mkConst ``Nat) fun i => do
      return #[← mkForallFVars #[i] (← prodGoalAt D (some i))]
  | .sum =>
    let ty ← l.field D.rootObj
    D.atoms.zipIdx.mapM fun (x, i) => do
      withLocalDeclD `a (← l.field x.obj) fun v => do
        let some f ← sumLabel i v ty D.lhs | failure
        let some g ← sumLabel i v ty D.rhs | failure
        mkForallFVars #[v] (← eq0 ty f g)

/-- A partially applied extensionality theorem, such that it remains to show
equality pointwise. -/
def extLemma (l : Lens) (D : Dance) : MetaM Expr := do
  let ty ← inferType D.closer
  let .forallE _ eq _ _ := ty | failure
  let some (_, f, g) := eq.eq? | failure
  let ext := match l with
    | .slot => mkConst ``reindex_ext
    | _ => mkConst ``Equiv.ext [.one, .one]
  apps ext #[← l.field D.f.src.obj, ← l.field D.f.tgt.obj, f, g]

/-- For product labels, we can build the pointwise equality by applying
the caller's lemma to the coordinates of the input. -/
def Tree.project (ty x : Expr) : Tree → MetaM (Array Expr)
  | .leaf .. => return #[x]
  | .branch s t _ => do
    let (a, b) ← two ``Prod ty
    let u ← apps (two0 ``Prod.fst) #[a, b, x]
    let v ← apps (two0 ``Prod.snd) #[a, b, x]
    return (← s.project a u) ++ (← t.project b v)

def asMotive (ty : Expr) : MetaM (Expr × Expr) := do
  let .forallE n d b bi := ty | failure
  return (d, .lam n d b bi)

/-- For sum labels, build the pointwise equality by cases on where the input
comes from. -/
def sumProof (proofs : Array Expr) (expected : Expr) : Tree → MetaM Expr
  | .leaf i _ => if let some h := proofs[i]? then pure h else failure
  | .branch s t _ => do
    let (ty, p) ← asMotive expected
    let (a, b) ← two ``Sum ty
    let casesFn ← apps (mkConst ``Sum.rec [.zero, .zero, .zero]) #[a, b, p]
    -- Read the two expected types. Take care to have no loose variables:
    -- after constructing the left proof apply to that first.
    let (ty₁, _) ← asMotive (← inferType casesFn)
    let casesFn ← apps casesFn #[← sumProof proofs ty₁ s]
    let (ty₂, _) ← asMotive (← inferType casesFn)
    apps casesFn #[← sumProof proofs ty₂ t]

def pointwise (l : Lens) (tree : Option Tree) (proofs : Array Expr) (expected : Expr) :
    MetaM Expr :=
  match l with
  | .sum =>
    match tree with
    | none => do
      let (_, p) ← asMotive expected
      apps (mkConst ``Empty.rec [.zero]) #[p]
    | some t => sumProof proofs expected t
  | .prod | .slot => do
    let #[h] := proofs | failure
    forallTelescope expected fun xs _ => do
      let some x := xs.back? | failure
      let coords ← match tree with
      | none => pure #[]
      | some t => t.project (← inferType x) x
      mkLambdaFVars xs (← apps h (xs.pop ++ coords))

def obligation (ty : Expr) (tag : Name) : MetaM Expr := do
  let ty ← instantiateMVars ty
  if ty.hasExprMVar then throwError "dance: unexpected metavariable in label equality"
  mkFreshExprSyntheticOpaqueMVar ty tag

def arrowProof (D : Dance) (tag : Name) : MetaM (Expr × List MVarId) := do
  let some l ← lens? D | do
    let (goal, _) ← asMotive (← inferType D.closer)
    let p ← obligation goal tag
    return (p, [p.mvarId!])
  let goals ← labelGoals l D
  let proofs ← goals.mapM fun goal => obligation goal tag
  let ext ← extLemma l D
  let (ty, _) ← asMotive (← inferType ext)
  let body ← pointwise l D.source proofs ty
  return (← apps ext #[body], proofs.toList.map (·.mvarId!))

def solve (g : MVarId) (hints : Array Nat) : MetaM (List MVarId) := do
  let target ← instantiateMVars (← g.getType)
  if target.hasExprMVar then throwError "dance expects a goal without metavariables"
  let some (ty, x, y) := target.headBeta.consumeMData.eq? | throwError "expected an equality"
  let d ← prepare ty x y hints
  let (arrow, gs) ← arrowProof d (← g.getTag)
  let pf ← apps d.closer #[arrow]
  unless ← isDefEq (← inferType pf) target do
    throwError "dance: failed to reconstruct goal; check systems and charts"
  g.checkNotAssigned `dance
  unless ← g.checkedAssign pf do throwError "dance: failed to assign goal"
  return gs

public section
open Elab Tactic

/-- Prove an equality between tensor expressions, modulo proving that the labellings agree.
The hint `dance [2, 3, 1]` means LHS atoms in reading order match
the RHS atoms at positions 2, 3, 1 respectively. -/
syntax &"dance" ("[" num,* "]")? : tactic

elab_rules : tactic
| `(tactic| dance $[[$hints,*]]?) =>
  let nums := match hints with
    | none => #[]
    | some h => h.getElems.map (·.getNat)
  liftMetaTactic fun g => withAtLeastTransparency .default (solve g nums)

end
end -- meta section
end Tactic
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Dance
