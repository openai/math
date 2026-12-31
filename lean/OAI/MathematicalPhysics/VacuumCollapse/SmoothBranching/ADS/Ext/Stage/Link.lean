module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib

/-!
# Forming the aggregates for the compact iteration

Here we have:

* The operations to combine contributions, such as forming conjunctions,
  and lemmas to put proofs together.
* `link_stage`, used after importing all contributions. It builds
  providers for ordinary assembly. For example, it supplies a `Script`,
  with proofs that the predicates of this `Script` imply all the required
  predicates (`Read` classes), and also proofs of step obligations of this
  whole `Script` from the individual ones (`Write` classes).

To support a large number of contributions without large contexts or terms,
we use an evaluation tree and generate auxiliary classes (contracts) for
the nodes. Thus the providers we make are local to individual contributions
or to the tree structure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Link

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Ultra ZoomCalc Desk

@[expose] public section
noncomputable section

/-! ## Algebra of columns -/

universe u v

/--
One field of the aggregate.

Combine items (keyed by natural numbers) into a store. We can then read
each of them, in the sense of a given relation.
-/
structure Column where
  Item : Sort u
  Store : Sort u
  empty : Store
  single : ℕ → Item → Store
  join : ℕ → Store → Store → Store
  reads : ℕ → Item → Store → Prop
  start : ∀ n x, reads n x (single n x)
  left : ∀ p a b n x, n < p → reads n x a → reads n x (join p a b)
  right : ∀ p a b n x, p ≤ n → reads n x b → reads n x (join p a b)

/-- Reading invariant for keys in a half-open interval. -/
def Column.Seen (c : Column) (lo hi : ℕ) (a w : c.Store) :=
  ∀ n, lo ≤ n → n < hi → ∀ x, c.reads n x a → c.reads n x w

namespace Column

theorem full (c : Column) (lo hi : ℕ) (w : c.Store) : c.Seen lo hi w w :=
  fun _ _ _ _ h => h

theorem split (c : Column) (lo p hi : ℕ) (lp : lo ≤ p) (ph : p ≤ hi)
    (a b w : c.Store) (h : c.Seen lo hi (c.join p a b) w) :
    c.Seen lo p a w ∧ c.Seen p hi b w :=
  ⟨fun n g e x r => h n g (e.trans_le ph) x (c.left p a b n x e r),
   fun n g e x r => h n (lp.trans g) e x (c.right p a b n x g r)⟩

theorem leaf (c : Column) (lo n hi : ℕ) (ln : lo ≤ n) (nh : n < hi)
    (x : c.Item) (w : c.Store) (h : c.Seen lo hi (c.single n x) w) :
    c.reads n x w :=
  h n ln nh x (c.start n x)

end Column

/-- Proof obligation for the aggregate, to achieve from individual obligations. -/
structure Mission (c : Column) where
  itemGoal : c.Item → Prop
  goal : c.Store → Prop
  empty : goal c.empty
  single : ∀ n x, itemGoal x → goal (c.single n x)
  join : ∀ p a b, goal a → goal b → goal (c.join p a b)

/-! ## Column instances -/

def list (α : Type*) : Column where
  Item := α
  Store := List α
  empty := []
  single _ x := [x]
  join _ a b := a ++ b
  reads _ x a := x ∈ a
  start _ _ := List.mem_cons_self
  left _ _ _ _ _ _ h := List.mem_append.mpr (.inl h)
  right _ _ _ _ _ _ h := List.mem_append.mpr (.inr h)

def bus : Column where
  Item := Bus.Packet
  Store := Bus
  empty := default
  single _ x := ⟨fun _ => x⟩
  join p a b := ⟨fun n => if n < p then a.port n else b.port n⟩
  reads n x a := a.port n = x
  start _ _ := rfl
  left _ _ _ _ _ e h := (ite_eq_left e).trans h
  right _ _ _ _ _ e h := (ite_eq_right (not_lt.mpr e)).trans h

def conj : Column where
  Item := Prop
  Store := Prop
  empty := True
  single _ x := x
  join _ a b := a ∧ b
  reads _ x a := a → x
  start _ _ h := h
  left _ _ _ _ _ _ h g := h g.1
  right _ _ _ _ _ _ h g := h g.2

def pi (α : Sort u) (f : α → Column.{v}) : Column.{imax u v} where
  Item := (i : α) → (f i).Item
  Store := (i : α) → (f i).Store
  empty i := (f i).empty
  single n x i := (f i).single n (x i)
  join p a b i := (f i).join p (a i) (b i)
  reads n x a := ∀ i, (f i).reads n (x i) (a i)
  start _ _ i := (f i).start ..
  left _ _ _ _ _ e h i := (f i).left _ _ _ _ _ e (h i)
  right _ _ _ _ _ e h i := (f i).right _ _ _ _ _ e (h i)

-- Column definitions take exactly the parameters of their aggregate.

def promises [Request] [Design] [Forecast] [Block] := list Promise
def reserves [Request] [Design] [Forecast] [Block] := list Reserve

def tokens [Request] [Design] [Forecast] [Block] [Script] :=
  pi Zoom fun _ => pi Desk fun _ => pi Compact fun _ =>
    pi Scenario fun _ => pi UIdx fun _ => bus

def states [Request] [Design] [Forecast] [Block] [Script] [Cast] :=
  pi Zoom fun _ => pi Desk fun _ => pi Compact fun _ =>
    pi Scenario fun _ => pi Hand fun _ => pi UIdx fun _ => bus

def envMain [Request] [Design] [Forecast] [Block] [Play] :=
  pi UIdx fun _ => bus

def envDisk [Request] [Design] [Forecast] [Block] [Play] :=
  pi DiskID fun _ => pi UIdx fun _ => bus

def ok [Request] [Design] [Forecast] [Block] :=
  pi Input fun _ => conj

def valid [Request] [Design] [Forecast] [Block] :=
  pi Input fun _ => pi Bus fun _ => conj

def check [Request] [Design] [Forecast] [Block] :=
  pi Input fun _ => pi Bus fun _ => pi Bus fun _ => conj

def note [Request] [Design] [Forecast] [Block] :=
  pi Input fun _ => pi Bus fun _ => pi Bus fun _ => pi Bus fun _ => pi Bus fun _ => conj

def extra [Request] [Design] [Forecast] [Block] :=
  pi Zoom fun _ => pi Desk fun _ => pi Compact fun _ =>
    pi Lane fun _ => pi (Hy Bus) fun _ => conj

/-! ## Missions -/

variable [Request] [Design] [Forecast] [Block]

def validDone [Script] [Cast] : Mission valid where
  itemGoal := ValidGoal
  goal := ValidGoal
  empty := Ev.of_forall trivial
  single _ _ h := h
  join _ _ _ h g := ev_and.mpr ⟨h, g⟩

def checkDone [Script] [Cast] [Written] : Mission check where
  itemGoal := CheckGoal
  goal := CheckGoal
  empty := Ev.of_forall trivial
  single _ _ h := h
  join _ _ _ h g := ev_and.mpr ⟨h, g⟩

def noteDone [Script] [Cast] [Written] : Mission note where
  itemGoal := NoteGoal
  goal := NoteGoal
  empty := Ev.of_forall trivial
  single _ _ h := h
  join _ _ _ h g := ev_and.mpr ⟨h, g⟩

theorem ok_join [Play] (p : ℕ) (a b : EnvTest) (l : Lane) (e : Hy Bus)
    (h : Play.AllOK a l e) (g : Play.AllOK b l e) : Play.AllOK (ok.join p a b) l e := by
  filter_upwards [h, g] with u h₁ h₂ i hi
  exact ⟨h₁ i hi, h₂ i hi⟩

def okMain [Script] [Play] [MainEnv] : Mission ok where
  itemGoal := MainOKGoal
  goal := MainOKGoal
  empty := Ev.of_forall fun _ _ => trivial
  single _ _ h := h
  join p a b := ok_join p a b _ _

def okDisk [Script] [Play] [DiskEnv] : Mission ok where
  itemGoal := DiskOKGoal
  goal := DiskOKGoal
  empty _ := Ev.of_forall fun _ _ => trivial
  single _ _ h := h
  join p a b h g i := ok_join p a b _ _ (h i) (g i)

def extraMain [Script] [Play] [MainEnv] : Mission extra where
  itemGoal := MainExtraGoal
  goal := MainExtraGoal
  empty _ _ := trivial
  single _ _ h := h
  join _ _ _ h g i hi := ⟨h i hi, g i hi⟩

def extraDisk [Script] [Play] [DiskEnv] : Mission extra where
  itemGoal := DiskExtraGoal
  goal := DiskExtraGoal
  empty _ _ _ := trivial
  single _ _ h := h
  join _ _ _ h g d i hi := ⟨h d i hi, g d i hi⟩

end
end

meta section
open Lean Meta

/-! ## The linker

Running example: the overall checkpoint test (`Script.check`), formed from
individual contributions such as `energy`.

* The parameters of the root class (`Script`) are called base parameters.
* A column is one field (here: `check`). It carries a `Column` algebra,
  parametrized by the base. For each column we have a tree of the contributions.
* We connect this to `energy.Read` and `energy.Write` at a leaf,
  and `Script` and `CheckDone` at the root.
  (`CheckDone` here is a mission; in general there could be several or none
  for a column.)

For each node, generate contracts
* **Store** (params: base). Holds the subaggregate (example: checkpoint test
  formed from contributions in that part of the tree).
* **Seen** (params: base; root; Store). The contributions seen in this subaggregate
  can be read off from the full aggregate — think of projecting from a conjunction
  to a subterm.
* For each mission: **Done** (params: base; root; extras for mission; Store).
  We have the desired proof for that subaggregate.

Providers:
* Stores bottom up. At a leaf we can take whatever inputs are needed
  for the individual contribution. Top stores then give the root (`Script`).
* Seen top down; at a leaf we can conclude (`energy.Read`).
* Done bottom up; we can start at leaves (`energy.Write`), and conclude at root
  (`CheckDone`).
-/

/-! ### Helpers for emitting contracts and providers -/

abbrev Args := Array Expr

def app (f : Name) (xs : Args) := mkAppN (mkConst f) xs

def withArg {α : Type} (f : Name) (xs : Args) (k : Expr → MetaM α) :=
  withLocalDecl `inst .instImplicit (app f xs) k

def out (f : Name) := mkProj f 0

def linkedName (f : Name) := f ++ `linked

/-- Generate a simple class wrapping one value. Only used in assembly; no auxiliary
declarations like casesOn needed. -/
def contract (f : Name) (xs : Args) (field : Expr) : MetaM Unit := do
  Lean.Meta.check field
  let t ← mkForallFVars xs (mkSort (← getLevel field))
  let ctor ← mkForallFVars xs (mkForall `val .default field (app f xs))
  addAndCompile (.inductDecl [] xs.size [⟨f, t, [⟨f ++ `mk, ctor⟩]⟩] false)
  setEnv (← ofExcept (addClass (← getEnv) f))

/-- Provider of class `f`, with the given fields. -/
def provide (f : Name) (inputs params fields : Args) : MetaM Unit := do
  let e := app (f ++ `mk) (params ++ fields)
  let value ← mkLambdaFVars inputs e
  Lean.Meta.check value
  let type ← mkForallFVars inputs (app f params)
  let name := linkedName f
  if ← isProp type then
    addDecl (.thmDecl { name, type, value, levelParams := [] })
    addInstance name .scoped (eval_prio default)
  else
    let height := getMaxHeight (← getEnv) value
    addDecl (.defnDecl {
      name, type, value
      levelParams := []
      hints := .regular (height + 1)
      safety := .safe
    })
    modifyEnv (addNoncomputable · name)
    registerInstance name .scoped (eval_prio default)

def withParams (f : Name) (xs : Args) (k : Args → MetaM Unit) : MetaM Unit := do
  forallTelescope (← inferType (app f xs)) fun ys _ => k ys

/-! ### Column and mission specifications -/

structure Goal where
  mission : Name
  contract : Name
  suffix : Name

structure Spec where
  column : Name
  read : Name
  keyed : Bool := false
  goals : List Goal := []

def plans : List (Name × List Spec) :=
  let okGoals := [Goal.mk ``okMain ``MainOK `Main, Goal.mk ``okDisk ``DiskOK `Disk]
  let extraGoals := [Goal.mk ``extraMain ``MainExtra `Main, Goal.mk ``extraDisk ``DiskExtra `Disk]
  [
    (``Script, [
      ⟨``ok, ``OKReads, false, okGoals⟩,
      ⟨``valid, ``ValidReads, false, [⟨``validDone, ``ValidDone, `Write⟩]⟩,
      ⟨``Link.check, ``CheckReads, false, [⟨``checkDone, ``CheckDone, `Write⟩]⟩,
      ⟨``note, ``NoteReads, false, [⟨``noteDone, ``NoteDone, `Write⟩]⟩,
      ⟨``extra, ``ExtraReads, false, extraGoals⟩]),
    (``Cast, [⟨``tokens, ``TokenReads, true, []⟩]),
    (``Written, [⟨``states, ``StateReads, true, []⟩]),
    (``MainEnv, [⟨``envMain, ``MainReads, true, []⟩]),
    (``DiskEnv, [⟨``envDisk, ``DiskReads, true, []⟩]),
    (``Agenda, [
      ⟨``promises, ``PromiseReads, false, []⟩,
      ⟨``reserves, ``ReserveReads, false, []⟩])
  ]

/-! ### Nodes -/

structure Field extends Spec where
  root : Name
  index : Nat
  levels : List Level

def Field.make (s : Spec) (root : Name) (index : Nat) : MetaM Field := do
  let ty := (← getConstInfo s.column).type.getForallBody
  let .const _ levels := ty | throwError "expected Column"
  return { s with root, index, levels }

structure Node extends Field where
  path : Name
  lo : Nat
  hi : Nat

namespace Node

def store (n : Node) := n.path ++ `Store
def seen (n : Node) := n.path ++ `Seen
def done (n : Node) (g : Goal) := n.path ++ g.suffix ++ `Done

def low (n : Node) := mkNatLit n.lo
def high (n : Node) := mkNatLit n.hi

def get (n : Node) := out n.store
def whole (n : Node) := mkProj n.root n.index

/-- Build application of a column operation (or lemma). -/
def col (n : Node) (base : Args) (op : Name) (xs : Args := #[]) :=
  mkAppN (mkApp (mkConst op n.levels) (app n.column base)) xs

def goal (n : Node) (base : Args) (g : Goal) (op : Name) (params xs : Args) :=
  mkAppN (mkApp (n.col base op) (app g.mission params)) xs

def declare (n : Node) : MetaM Unit :=
  withParams n.root #[] fun base => do
    contract n.store base (n.col base ``Column.Store)
    withArg n.root base fun w => withArg n.store base fun a => do
      let xs := base.push w
      contract n.seen (xs.push a)
        (n.col base ``Column.Seen #[n.low, n.high, n.get a, n.whole w])
      for g in n.goals do
        withParams g.contract xs fun extra => do
          let params := xs ++ extra
          contract (n.done g) (params.push a)
            (n.goal base g ``Mission.goal params #[n.get a])

/-- Provide Store, returning its instance in this context. -/
def build (n : Node) (inputs base : Args) (e : Expr) : MetaM Expr := do
  provide n.store inputs base #[e]
  return app (linkedName n.store) inputs

def empty (n : Node) : MetaM Unit :=
  withParams n.root #[] fun base => do
    let a ← n.build base base (n.col base ``Column.empty)
    for g in n.goals do
      withParams g.contract base fun xs => do
        let params := base ++ xs
        provide (n.done g) params (params.push a)
          #[n.goal base g ``Mission.empty params #[]]

def leProof (a b : Expr) : MetaM Expr :=
  return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b (← mkEqRefl (mkConst ``Bool.true))

/-! ### Branch -/

def branch (n l r : Node) : MetaM Unit :=
  withParams n.root #[] fun base =>
  withArg l.store base fun a =>
  withArg r.store base fun b => do
    let p := r.low
    let inputs := base ++ #[a, b]
    let t ← n.build inputs base (n.col base ``Column.join #[p, l.get a, r.get b])
    -- Seen propagates down both ways
    withArg n.root base fun w => do
      let xs := base.push w
      withArg n.seen (xs.push t) fun h => do
        let both := n.col base ``Column.split
          #[n.low, p, n.high, ← leProof n.low p, ← leProof p n.high,
            l.get a, r.get b, n.whole w, out n.seen h]
        let inputs := inputs ++ #[w, h]
        provide l.seen inputs (xs.push a) #[mkProj ``And 0 both]
        provide r.seen inputs (xs.push b) #[mkProj ``And 1 both]
    -- Done propagates up
    for g in n.goals do
      withParams g.contract base fun xs => do
        let params := base ++ xs
        withArg (l.done g) (params.push a) fun h =>
          withArg (r.done g) (params.push b) fun k => do
            let proof := n.goal base g ``Mission.join params
              #[p, l.get a, r.get b, out (l.done g) h, out (r.done g) k]
            provide (n.done g) (inputs ++ xs ++ #[h, k]) (params.push t) #[proof]

/-! ### Root -/

/-- Collect all top nodes. -/
def collect (root : Name) (tops : Array Node) : MetaM Unit :=
  withParams root #[] fun base =>
    withLocalDecls (tops.map fun n => (`top, .instImplicit, fun _ => pure (app n.store base))) fun as => do
      let inputs := base ++ as
      let fields := tops.zipWith (fun n a => n.get a) as
      provide root inputs base fields
      let w := app (linkedName root) inputs
      let xs := base.push w
      for n in tops, a in as do
        provide n.seen inputs (xs.push a)
          #[n.col base ``Column.full #[n.low, n.high, n.get a]]
        for g in n.goals do
          withParams g.contract xs fun extra => do
            let params := xs ++ extra
            withArg (n.done g) (params.push a) fun h =>
              provide g.contract (inputs ++ extra ++ #[h]) params #[out (n.done g) h]

end Node

/-! ### Contributions -/

/-- Work in the context of a contribution: `xs` are its parameters,
the last being an instance of the root class; `field` is the read type. -/
def withReader {α : Type} (reader : Name) (k : Args → Expr → MetaM α) : MetaM α := do
  let decl ← getConstInfo reader
  unless decl.levelParams.isEmpty do
    throwError "unexpected universe parameter: {reader}"
  forallTelescope decl.type fun xs _ => do
    for x in xs do
      unless (← getFVarLocalDecl x).binderInfo.isInstImplicit do
        throwError "expected instance parameter for {reader}: {x}"
    let .forallE _ field _ _ ← inferType (app (reader ++ `mk) xs)
      | throwError "expected field for {reader}"
    k xs field.consumeMData

structure Entry where
  reader : Name
  key : Nat

def Node.leaf (n : Node) (e : Entry) : MetaM Unit := do
  withReader e.reader fun xs field => do
    let some w := xs.back? | throwError "missing root parameter"
    let type := (← inferType w).consumeMData
    unless type.isAppOf n.root do
      throwError "expected root parameter last"
    let base := type.getAppArgs
    let some item := field.getAppArgs.back? | throwError "missing item in {field}"
    if item.containsFVar w.fvarId! then
      throwError "item depends on root parameter:{indentExpr item}"
    let p := mkNatLit e.key
    let a ← n.build xs.pop base (n.col base ``Column.single #[p, item])
    let ys := base.push w
    -- Provide the reader
    withArg n.seen (ys.push a) fun h => do
      let lt ← Node.leProof (mkNatLit (e.key + 1)) n.high
      let proof := n.col base ``Column.leaf
        #[n.low, p, n.high, ← Node.leProof n.low p, lt, item, n.whole w, out n.seen h]
      provide e.reader (xs.push h) xs #[proof]
    -- Consume the writer(s)
    for g in n.goals do
      let writer := e.reader.getPrefix ++ g.suffix
      withParams g.contract ys fun extra => do
        let params := ys ++ extra
        let args := xs ++ extra
        withArg writer args fun h =>
          provide (n.done g) (args.push h) (params.push a)
            #[n.goal base g ``Mission.single params #[p, item, out writer h]]

/-! ### Running -/

abbrev Entries := NameMap (Array Entry)

def discover : MetaM Entries := do
  let specs := plans.flatMap (·.2)
  let readers ← labelled `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.stage_read
  readers.foldlM (init := {}) fun entries reader =>
    withReader reader fun _ field => do
      let some spec := specs.find? (fun s => field.isAppOf s.read)
        | throwError "unrecognized contribution: {reader}"
      let earlier := entries.getD spec.read #[]
      let key ← if spec.keyed then do
          let some e := field.getAppArgs.pop.pop.back? | throwError "missing port"
          let some n ← getNatValue? e | throwError "expected port number: {e}"
          pure n
        else pure earlier.size
      return entries.insert spec.read (earlier.push { reader, key })

/-- Generate a balanced tree of the contributions in this column,
sorted on keys. -/
partial def tree (n : Node) (xs : Array Entry) : MetaM Unit := do
  n.declare
  let some first := xs[0]? | n.empty
  if xs.size == 1 then
    Meta.mapError (n.leaf first) fun msg => m!"{first.reader}: {msg}"
  else
    let i := xs.size / 2
    let some pivot := xs[i]? | throwError "missing pivot"
    let l := { n with hi := pivot.key, path := n.path ++ `L }
    let r := { n with lo := pivot.key, path := n.path ++ `R }
    tree l (xs.extract 0 i)
    tree r (xs.extract i)
    n.branch l r

def link : MetaM Unit := do
  let entries ← discover
  for (root, specs) in plans do
    let mut tops := #[]
    for spec in specs do
      let xs := (entries.getD spec.read #[]).mergeSort (fun a b => a.key ≤ b.key)
      for a in xs, b in xs.extract 1 do
        if a.key == b.key then
          throwError "port collision {a.key}: {a.reader}, {b.reader}"
      let f ← Field.make spec root tops.size
      let hi := xs.back?.elim 0 (fun e => e.key + 1)
      let n : Node := { f with path := f.column ++ `Nodes, lo := 0, hi }
      tree n xs
      tops := tops.push n
    Node.collect root tops

end
public meta section
open Lean Elab Command

/--
Supply assembly providers for the compact iteration aggregates.
Call once after publicly importing contributions; use inside `namespace SBAssembly`.
-/
scoped elab "link_stage" : command => do
  let assembly := `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main
  unless (← getCurrNamespace) == assembly do
    throwError "use in namespace {assembly}"
  liftTermElabM do withExporting do link

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Link
