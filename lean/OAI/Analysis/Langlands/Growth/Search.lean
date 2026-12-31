module

public import OAI.Analysis.Langlands.Growth.TacticProof

/-!
# Linear arithmetic for the growth tactic

A small incremental simplex for homogeneous systems of inequalities at
three scales (literal inequalities, modulo infinitesimals, modulo limited terms). We
want a certificate (positive linear combination) in case of inconsistency;
otherwise a candidate model to guide the use of further growth lemmas.

Run an SMT-style simplex, imposing on a homogeneous linear form the bound

* `≥ (1,0,0,0,0)` (gap)
* `≥ (0,0,1,0,0)` (sep)
* `≥ (0,0,0,0,1)` (strict)
* `≥ (0,0,0,-1,0)` (faint)
* `≥ (0,-1,0,0,0)` (loose)
* `≥ (0,0,0,0,0)` (weak)

in the lexicographically ordered rational vector space. Indeed a positive linear
combination of these bound values is positive iff the strength of the summed
inequality implies strict. In case of
success we read a model as follows: the leading component handles comparisons
modulo limited terms (gap = positive leading component, loose = nonnegative
leading component); similarly the top three components handle comparisons modulo
infinitesimals; all components are used for exact comparisons.
-/

public meta section

namespace OAI.Analysis.Langlands.Growth.Simplex

private partial def bits (x : Nat) (acc : List Nat := []) : List Nat :=
  if x == 0 then acc else
  let i := x.log2
  bits (x ^^^ (1 <<< i)) (i :: acc)

private partial def popcount (x : Nat) (n := 0) : Nat :=
  if x == 0 then n else popcount (x &&& (x - 1)) (n + 1)

/-! ### Values -/

structure Val where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  e : Rat
  deriving Inhabited

def Val.zero : Val := ⟨0, 0, 0, 0, 0⟩

def Val.sub (x y : Val) : Val := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d, x.e - y.e⟩

def Val.add (x y : Val) : Val := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e⟩

def Val.scale (x : Val) (s : Rat) : Val := ⟨s * x.a, s * x.b, s * x.c, s * x.d, s * x.e⟩

private def saxpy (s x y : Rat) : Rat :=
  if x.num == 0 then y else s * x + y

def Val.addScaled (y : Val) (s : Rat) (x : Val) : Val :=
  ⟨saxpy s x.a y.a, saxpy s x.b y.b, saxpy s x.c y.c, saxpy s x.d y.d, saxpy s x.e y.e⟩

def Val.lt (x y : Val) : Bool :=
  if x.a != y.a then x.a.blt y.a
  else if x.b != y.b then x.b.blt y.b
  else if x.c != y.c then x.c.blt y.c
  else if x.d != y.d then x.d.blt y.d
  else x.e.blt y.e

def boundValue (b : Bound) : Val :=
  match b.lower, b.s with
  | _, .weak => .zero
  | true, .gap => ⟨1, 0, 0, 0, 0⟩
  | false, .gap => ⟨-1, 0, 0, 0, 0⟩
  | true, .sep => ⟨0, 0, 1, 0, 0⟩
  | false, .sep => ⟨0, 0, -1, 0, 0⟩
  | true, .strict => ⟨0, 0, 0, 0, 1⟩
  | false, .strict => ⟨0, 0, 0, 0, -1⟩
  | true, .faint => ⟨0, 0, 0, -1, 0⟩
  | false, .faint => ⟨0, 0, 0, 1, 0⟩
  | true, .loose => ⟨0, -1, 0, 0, 0⟩
  | false, .loose => ⟨0, 1, 0, 0, 0⟩

/-- Model rank 0–6, with zero having rank 3. -/
def Val.rank (x : Val) : Nat :=
  if x.a.num != 0 then if x.a.num < 0 then 0 else 6
  else if x.b.num != 0 then if x.b.num < 0 then 1 else 5
  else if x.c.num != 0 then if x.c.num < 0 then 1 else 5
  else if x.d.num != 0 then if x.d.num < 0 then 2 else 4
  else if x.e.num != 0 then if x.e.num < 0 then 2 else 4
  else 3

def holds (rank : Nat) (b : Bound) : Bool :=
  (if b.lower then rank else 6 - rank) > b.s.rank

/-! ### Tableau

Each variable is one of:
* inactive (form not yet used in an LP assertion);
* nonbasic (assignment satisfies bounds);
* basic (equal to a linear combination of nonbasics, assignment induced thereby).

Rows are stored dense with sparsity bitmaps by row and column.
-/

inductive Pos where
  | inactive
  | basic (row : Nat)
  | col (j : Nat)
  deriving Inhabited

structure Var where
  pos : Pos := .inactive
  val : Val := .zero
  lo : Option Claim := none
  hi : Option Claim := none
  deriving Inhabited

def Var.get? (v : Var) (lower : Bool) : Option Claim :=
  if lower then v.lo else v.hi

def Var.known? (v : Var) (b : Bound) : Option Claim :=
  match v.get? b.lower with
  | none => none
  | some c => if c.bound.s.rank ≥ b.s.rank then some c else none

def Var.set (v : Var) (c : Claim) : Var :=
  if c.bound.lower then { v with lo := some c } else { v with hi := some c }

def Var.bad? (v : Var) : Option Claim := Id.run do
  if let some c := v.lo then
    if v.val.lt (boundValue c.bound) then return v.lo
  if let some c := v.hi then
    if (boundValue c.bound).lt v.val then return v.hi
  return none

def Var.room (v : Var) (up : Bool) : Bool :=
  match v.get? (!up) with
  | none => true
  | some c =>
    let b := boundValue c.bound
    if up then v.val.lt b else b.lt v.val

structure Eqn where
  basic : Nat
  coeffs : Array Rat
  nz : Nat
  deriving Inhabited

structure Tab where
  vars : Array Var
  cols : Array Nat -- nonbasic ids
  rows : Array Eqn
  cnz : Array Nat -- column nonzeros bitmaps
  bad : Nat -- bad variables bitmap
  deriving Inhabited

def Tab.init (p : Problem) : Tab := Id.run do
  let n := p.atoms.size
  let mut vars : Array Var := Array.replicate p.forms.size {}
  for i in [:n] do
    vars := vars.set! i { pos := .col i }
  return ⟨vars, Array.range n, #[], Array.replicate n 0, 0⟩

def Tab.known? (t : Tab) (b : Bound) : Option Claim :=
  t.vars[b.var]!.known? b

def Tab.term (t : Tab) : Term → Val
  | .zero => .zero
  | .atom i => t.vars[i]!.val
  | .add x y => (t.term x).add (t.term y)
  | .scale n x => (t.term x).scale n

def Tab.form (t : Tab) (f : Form) : Val :=
  (t.term f.rhs).sub (t.term f.lhs)

/-- Model rank, including for inactive variables. -/
def Tab.rank (t : Tab) (p : Problem) (i : Nat) : Nat :=
  let v := t.vars[i]!
  if let .inactive := v.pos then (t.form p.forms[i]!).rank else v.val.rank

/-! ### Row operations -/

def Eqn.entries (r : Eqn) : List (Nat × Rat) :=
  (bits r.nz).map fun j => (j, r.coeffs[j]!)

def Eqn.set (r : Eqn) (j : Nat) (a : Rat) : Eqn :=
  let nz := if (r.coeffs[j]!.num == 0) == (a.num == 0) then r.nz
    else r.nz ^^^ (1 <<< j)
  { r with coeffs := r.coeffs.set! j a, nz }

def Eqn.add (r : Eqn) (s : Rat) (es : List (Nat × Rat)) : Eqn := Id.run do
  let ⟨i, coeffs, nz⟩ := r
  let mut v := coeffs
  let mut nz := nz
  for (j, a) in es do
    let b := v[j]!
    let c := s * a + b
    if (b.num == 0) != (c.num == 0) then
      nz := nz ^^^ (1 <<< j)
    v := v.set! j c
  return ⟨i, v, nz⟩

/-- Pivot at nonzero `j`, expressing the entering variable `i` in
terms of the new nonbasics. Same sparsity pattern. -/
def Eqn.pivot (r : Eqn) (j i : Nat) : Eqn := Id.run do
  let ⟨_, v, nz⟩ := r
  let mut v := v
  let s := (v[j]!)⁻¹
  let neg := -s
  for k in bits nz do
    v := v.set! k (if k == j then s else neg * v[k]!)
  return ⟨i, v, nz⟩

def updateCols (cs : Array Nat) (mask i : Nat) : Array Nat := Id.run do
  if mask == 0 then return cs
  let mut cs := cs
  let bit := 1 <<< i
  for j in bits mask do cs := cs.set! j (cs[j]! ^^^ bit)
  return cs

private def setBad (bad i : Nat) (v : Var) : Nat :=
  if v.bad?.isSome then bad ||| (1 <<< i)
  else if bad.testBit i then bad ^^^ (1 <<< i)
  else bad

def Tab.addTerm (t : Tab) (r : Eqn) (s : Rat) : Term → Eqn
  | .zero => r
  | .atom i =>
    match t.vars[i]!.pos with
    | .col j => r.set j (s + r.coeffs[j]!)
    | .basic k => r.add s t.rows[k]!.entries
    | _ => unreachable!
  | .add x y => t.addTerm (t.addTerm r s x) s y
  | .scale n x => t.addTerm r (s * n) x

def Tab.activate (t : Tab) (f : Form) (i : Nat) : Tab :=
  let e : Eqn := ⟨i, Array.replicate t.cols.size 0, 0⟩
  let e := t.addTerm (t.addTerm e (-1) f.lhs) 1 f.rhs
  let v := t.form f
  match t with
  | ⟨vs, cols, rows, cs, bad⟩ =>
    let k := rows.size
    let cs := updateCols cs e.nz k
    ⟨vs.set! i { pos := .basic k, val := v }, cols, rows.push e, cs, bad⟩

def Tab.setVar (t : Tab) (i : Nat) (v : Var) : Tab :=
  match t with
  | ⟨vs, cols, rows, cs, bad⟩ =>
    let bad := setBad bad i v
    ⟨vs.set! i v, cols, rows, cs, bad⟩

/-- Move column by `d`; update assignment. -/
def Tab.move (t : Tab) (j : Nat) (d : Val) (ks : List Nat) : Tab := Id.run do
  let entering := t.cols[j]!
  let v := t.vars[entering]!
  let t := t.setVar entering { v with val := v.val.add d }
  let ⟨vs, cols, rows, cs, bad⟩ := t
  let mut vs := vs
  let mut bad := bad
  for k in ks do
    let row := rows[k]!
    let i := row.basic
    let v := vs[i]!
    let v := { v with val := v.val.addScaled row.coeffs[j]! d }
    bad := setBad bad i v
    vs := vs.set! i v
  return ⟨vs, cols, rows, cs, bad⟩

def Tab.pivot (t : Tab) (r j : Nat) (target : Val) : Tab := Id.run do
  let leaving := t.rows[r]!.basic
  let d := (target.sub t.vars[leaving]!.val).scale t.rows[r]!.coeffs[j]!⁻¹
  let ks := bits t.cnz[j]!
  let ⟨vs, cols, rows, cs, bad⟩ := t.move j d ks
  let entering := cols[j]!
  let cols := cols.set! j leaving
  let vs := vs.modify leaving fun v => { v with pos := .col j }
  let vs := vs.modify entering fun v => { v with pos := .basic r }
  let rows := rows.modify r fun row => row.pivot j entering
  -- delta substitutes for entering (previously column j)
  let delta := rows[r]!.entries.filterMap fun (k, a) =>
    if k != j then some (k, a)
    else if a == 1 then none
    else some (k, a - 1)
  let mut rows := rows
  let mut cs := cs
  for k in ks do
    if k != r then
      let (old, rest) := rows.swapAt! k default
      let mask := old.nz
      let row := old.add old.coeffs[j]! delta
      cs := updateCols cs (mask ^^^ row.nz) k
      rows := rest.set! k row
  return ⟨vs, cols, rows, cs, bad⟩

def Tab.tighten (t : Tab) (p : Problem) (c : Claim) : Except Conflict Tab := Id.run do
  let i := c.bound.var
  if (t.known? c.bound).isSome then return .ok t
  if let some c' := t.known? c.bound.flip then return .error #[(1, c), (1, c')]
  let t :=
    if let .inactive := t.vars[i]!.pos then t.activate p.forms[i]! i
    else t
  let v := t.vars[i]!.set c
  let t := t.setVar i v
  if let .col j := v.pos then
    if t.bad.testBit i then
      let d := (boundValue c.bound).sub v.val
      return .ok (t.move j d (bits t.cnz[j]!))
  return .ok t

/-! ### Restoring consistency -/

/-- Move variable with nonzero coefficient `a` up or down to address
the given violation of a basic variable's bound? -/
def direction (lower : Bool) (a : Rat) : Bool :=
  if a.num < 0 then !lower else lower

/-- Conflict certificate when no column has room. -/
def Tab.conflict (t : Tab) (claim : Claim) (row : Eqn) : Conflict := Id.run do
  let es := row.entries
  let m := es.foldl (fun n e => Nat.lcm n e.2.den) 1
  let mut c := #[(m, claim)]
  for (j, a) in es do
    let v := t.vars[t.cols[j]!]!
    let h := v.get? (!(direction claim.bound.lower a))
    c := c.push (m / a.den * a.num.natAbs, h.get!)
  return c

/-- Normally prefer a sparse column. Fall back to a fixed total ordering
(prefer higher variable ID) if the heuristic is slow/cycling. -/
def Tab.entering? (t : Tab) (lower : Bool) (row : Eqn) (bland : Bool) : Option Nat := Id.run do
  let mut best := none
  let mut cost := 0
  let mut id := 0
  for j in bits row.nz do
    let i := t.cols[j]!
    let v := t.vars[i]!
    let up := direction lower row.coeffs[j]!
    if v.room up then
      let c := if bland then 0 else
        2 * popcount t.cnz[j]! +
        (if (v.get? (!up)).isSome then 6 else 0) +
        (if (v.get? up).isSome then 1 else 0)
      if best.isNone || c < cost || (c == cost && i > id) then
        best := some j
        cost := c
        id := i
  return best

/-- Take at most `maxPivots` steps. Returns final tableau (fully consistent
if and only if bad mask is zero) or conflict, and number of pivots done. -/
def Tab.solve (t : Tab) (maxPivots : Nat) (start : Nat := 0) :
    Except Conflict Tab × Nat := Id.run do
  let cutoff := 2 * t.cols.size + 2
  let mut t := t
  for n in [0:maxPivots + 1] do
    if t.bad == 0 then return (.ok t, n)
    let v := t.vars[t.bad.log2]!
    let .basic r := v.pos | unreachable!
    let c := v.bad?.get!
    match t.entering? c.bound.lower t.rows[r]! (start + n ≥ cutoff) with
    | none => return (.error (t.conflict c t.rows[r]!), n)
    | some j =>
      if n == maxPivots then break
      t := t.pivot r j (boundValue c.bound)
  return (.ok t, maxPivots)

end OAI.Analysis.Langlands.Growth.Simplex

end

/-! Forward propagation for growth comparisons. Also propagate transitively
along paths, on a sparse triangulation. -/

namespace OAI.Analysis.Langlands.Growth.Search

meta section

/-- Slots: twice the form ID, plus 1 if reversed comparison. -/
def slot (b : Bound) : Nat := 2 * b.var + (if b.lower then 0 else 1)

def rev (i : Nat) : Nat := i ^^^ 1

/-- Triangle completing an edge x,y: slots for x→z and y→z. -/
structure Wing where
  a : Nat
  b : Nat

structure Graph where
  forms : Array Form
  wings : Array (List Wing)
  refl : Array Nat := #[]

private def Graph.add (g : Graph) (s a b : Nat) : Graph :=
  let w : Wing := if s % 2 == 0 then ⟨a, b⟩ else ⟨b, a⟩
  { g with wings := g.wings.modify (s / 2) (fun ws => w :: ws) }

private def triangle (g : Graph) (xy xz yz : Nat) : Graph :=
  let g := g.add xy xz yz
  let g := g.add xz xy (rev yz)
  g.add yz (rev xy) (rev xz)

private def id? : Term → Option Nat
  | .zero => some 0
  | .atom i => some (i + 1)
  | _ => none

private def vertex : Nat → Term
  | 0 => .zero
  | i + 1 => .atom i

private structure Edges where
  adj : Array (List Nat)
  mat : Array Nat -- slot plus one

private def Edges.add (n i j s : Nat) (e : Edges) : Edges :=
  ⟨(e.adj.modify i (j :: ·)).modify j (i :: ·),
   (e.mat.set! (i * n + j) (s + 1)).set! (j * n + i) (rev s + 1)⟩

/-- Sparse chordal completion, skipping high-degree vertices. -/
def graph (p : Problem) : Graph := Id.run do
  let n := p.atoms.size + 1
  let mut e : Edges := ⟨Array.replicate n [], Array.replicate (n * n) 0⟩
  let mut g : Graph := ⟨p.forms, Array.replicate p.forms.size [], #[]⟩
  for v in [:p.forms.size] do
    let f := p.forms[v]!
    if f.lhs == f.rhs then
      g := { g with refl := g.refl.push v }
    else if let some i := id? f.lhs then
      if let some j := id? f.rhs then
        e := e.add n i j (2 * v)
  let degree := e.adj.map List.length
  let mut seen := Array.replicate n false
  let mut cost := 0
  for x in (Array.range n).mergeSort (fun i j => degree[i]! ≤ degree[j]!) do
    seen := seen.set! x true
    let ys := (e.adj[x]!.filter (!seen[·]!)).toArray
    if ys.size > 16 then continue
    for i in [:ys.size] do
      let y := ys[i]!
      let xy := e.mat[x * n + y]! - 1
      for j in [i + 1:ys.size] do
        let z := ys[j]!
        let xz := e.mat[x * n + z]! - 1
        if e.mat[y * n + z]! == 0 then
          e := e.add n y z (2 * g.forms.size)
          g := { g with forms := g.forms.push ⟨vertex y, vertex z⟩
                        wings := g.wings.push [] }
        g := triangle g xy xz (e.mat[y * n + z]! - 1)
        cost := cost + 1
    if cost ≥ 4096 then break
  return g

structure Watch where
  rule : Nat
  min : Strength

/-- One of the propagation rules `base → cmp → pos`. -/
structure Candidate where
  base : Bound
  cmp : Bound
  pos : Bound

structure Setup where
  p : Problem
  units : Array Nat
  watches : Array (Array Watch)
  wings : Array (List Wing)
  refl : Array Nat
  order : Array Nat
  candidates : Array Candidate

def setup (p : Problem) : Setup := Id.run do
  let g := graph p
  let mut watches := Array.replicate (2 * g.forms.size) #[]
  let mut units := #[]
  let mut buckets := Array.replicate 32 #[]
  for i in [:p.rules.size] do
    let r := p.rules[i]!
    if r.guards.size == 1 && r.prio < 10 then
      units := units.push i
    else
      buckets := buckets.modify (min 31 r.prio) (·.push i)
      if r.prio < 10 then
        for b in r.guards do
          watches := watches.modify (slot b) (·.push ⟨i, b.s⟩)
  let order := buckets.flatten
  let mut candidates := #[]
  let bridge := `OAI.Analysis.Langlands.Growth.World.comparable
  for i in order do
    let r := p.rules[i]!
    if r.tag == bridge && r.prio < 10 && r.guards.size == 3 && r.guards[2]!.s == .weak then
      candidates := candidates.push ⟨r.guards[0]!, r.guards[1]!, r.guards[2]!.flip⟩
  return ⟨{ p with forms := g.forms }, units, watches, g.wings, g.refl, order, candidates⟩

/-- Known strongest bound for each slot. -/
abbrev Db := Array (Option Claim)

def lookup (d : Db) (i : Nat) (s : Strength) : Option Claim :=
  match d[i]! with
  | some c => if c.bound.s.rank ≥ s.rank then some c else none
  | none => none

def known (d : Db) (b : Bound) : Bool :=
  (lookup d (slot b) b.s).isSome

/-- Work buffer for propagation. `add` for LP, `todo` for propagation. -/
structure A where
  db : Db
  nodes : Array ProofNode
  cf : Option Conflict := none
  add : Array Claim := #[]
  todo : Array Claim := #[]

/-- Assert a fresh bound. -/
def push (a : A) (c : Claim) (lp : Bool) : A :=
  let i := slot c.bound
  if let some x := lookup a.db (rev i) c.bound.s.flip then
    { a with cf := some #[(1, x), (1, c)] }
  else
    { a with
      db := a.db.set! i (some c)
      add := if lp then a.add.push c else a.add
      todo := a.todo.push c }

def derive (a : A) (n : ProofNode) (lp : Bool) : A :=
  let c : Claim := ⟨n.bound, a.nodes.size⟩
  push { a with nodes := a.nodes.push n } c lp

/-- Tighten slot i by transitivity. This shortcut does not need to
be asserted as a separate bound in the LP (model ranks themselves
respect addition of forms along paths). -/
def path (a : A) (i : Nat) (x y : Claim) : A :=
  let s := x.bound.s.combine y.bound.s
  if (lookup a.db i s).isSome then a else
  let b := Bound.mk (i / 2) (i % 2 == 0) s
  let deps := a.nodes[x.reason]!.deps ||| a.nodes[y.reason]!.deps
  derive a ⟨b, .path x y, deps⟩ false

/-- Can infer a fresh bound from this rule? Return the index j of a
guard whose negation can be proved. -/
def fire? (d : Db) (r : Rule Bound) : Option Nat := Id.run do
  let mut missed := r.guards.size
  for i in [:r.guards.size] do
    let b := r.guards[i]!
    let k := slot b
    if (lookup d k b.s).isNone then
      if missed < i || (lookup d (rev k) b.s.flip).isSome then return none
      missed := i
  return some (min missed (r.guards.size - 1))

def fire (s : Setup) (a : A) (id : Nat) : A := Id.run do
  let r := s.p.rules[id]!
  let some j := fire? a.db r | return a
  let mut args := Array.emptyWithCapacity (r.guards.size - 1)
  let mut deps := 0
  for i in [:r.guards.size] do
    if i != j then
      let c := a.db[slot r.guards[i]!]!.get!
      args := args.push c
      deps := deps ||| a.nodes[c.reason]!.deps
  return derive a ⟨r.guards[j]!.flip, .rule id j args, deps⟩ true

/-- After making a fresh claim on a slot x→y, tighten the slots x→z
and z→y where the edges form a triangle. Also check rules watching
this slot; a non-unit eager rule watches each of its guard slots, so if ever it can
fire (all but one guard known), it will. -/
def step (s : Setup) (a : A) (c : Claim) : A := Id.run do
  let i := slot c.bound
  if a.db[i]!.get!.reason != c.reason then return a
  let mut a := a
  for w in s.wings[c.bound.var]! do
    let x := if c.bound.lower then w.a else w.b
    let y := if c.bound.lower then w.b else w.a
    if let some d := a.db[y]! then a := path a x c d
    if let some d := a.db[rev x]! then a := path a (rev y) d c
  for w in s.watches[i]! do
    if w.min.rank ≤ c.bound.s.rank then a := fire s a w.rule
  return a

partial def propagate (s : Setup) (a : A) (seed? : Option Claim) : A := Id.run do
  let mut a := a
  if let some c := seed? then
    a := push a c true
  else
    for i in s.refl do
      for b in #[true, false] do a := derive a ⟨⟨i, b, .weak⟩, .refl, 0⟩ false
    for id in s.units do a := fire s a id
  let mut i := 0
  while i < a.todo.size && a.cf.isNone do
    a := step s a a.todo[i]!
    i := i + 1
  return a

end

/-!
### Finding short comparison proofs

Heuristic, for the routine scale arithmetic in the manuscript. Combine linear
inequalities at three scales with domain rules:

* forward propagation (also applies contrapositives);
* pick a rule violated in a putative model; probe the linear arithmetic to see
  which guards already follow;
* occasionally, prove a guard by a recursive call.

Intentionally incomplete (including very limited branching).
-/

open Lean Simplex

public meta section

structure Stats where
  rounds : Nat := 0
  splits : Nat := 0
  probes : Nat := 0
  pivots : Nat := 0
  deriving Inhabited, Repr

inductive Failure
  | size
  | budget
  | depth
  | stuck (tab : Tab)
  deriving Inhabited

end

meta section

structure S where
  nodes : Array ProofNode := #[]
  recent : Array Nat
  stats : Stats := {}

abbrev M := ExceptT Failure (StateT S CoreM)

def tick : M Unit := do
  Core.checkSystem "growth"
  let st ← get
  let n := st.stats
  if n.splits ≥ 64 || n.rounds ≥ 256 || n.probes + n.pivots ≥ 3000 ||
      st.nodes.size ≥ 8192 then
    throwThe Failure .budget

def record (f : Stats → Stats) : M Unit :=
  modify fun s => { s with stats := f s.stats }

def solveLP (t : Tab) : M (Except Conflict Tab) := do
  let mut t := t
  -- chunks for cancellation
  for i in [:100] do
    tick
    let (r, k) := t.solve 32 (start := i * 32)
    record fun n => { n with pivots := n.pivots + k }
    match r with
    | .error c => return .error c
    | .ok u =>
      if u.bad == 0 then return .ok u
      t := u
  throwThe Failure .budget

def suppose (b : Bound) : M Claim :=
  modifyGet fun s =>
    let id := s.nodes.size
    let n := { bound := b, just := .hyp, deps := 1 <<< id : ProofNode }
    (⟨b, id⟩, { s with nodes := s.nodes.push n })

def discharge (c : Claim) (cf : Conflict) : M (Except Conflict Claim) :=
  modifyGet fun s =>
    let deps := conflictDeps s.nodes cf
    if deps.testBit c.reason then
      let n : ProofNode := ⟨c.bound.flip, .contra c.reason cf, deps ^^^ (1 <<< c.reason)⟩
      (.ok ⟨n.bound, s.nodes.size⟩, { s with nodes := s.nodes.push n })
    else
      (.error cf, s)

/-- Return first violation from cursor onward. Memoize rank evaluations. -/
def violation (s : Setup) (t : Tab) (start : Nat) (cache : Array Nat) :
    Nat × Array Nat := Id.run do
  let mut cache := cache
  for i in [start:s.order.size] do
    let r := s.p.rules[s.order[i]!]!
    let mut violation := true
    for b in r.guards do
      let mut rank := cache[b.var]!
      if rank == 7 then
        rank := t.rank s.p b.var
        cache := cache.set! b.var rank
      if !holds rank b then
        violation := false
        break
    if violation then return (i, cache)
  return (s.order.size, cache)

/-- Keep probes cheap by giving up after a few pivots, and by
deprioritizing recently tried bounds. -/
def probe (s : Setup) (t : Tab) (b : Bound) (retry : Bool) :
    M (Option (Except Conflict Claim)) := do
  let slot := b.var * 12 + (if b.lower then 6 else 0) + b.s.rank
  let round := (← get).stats.rounds
  let then_ := (← get).recent[slot]!
  if then_ == round || (!retry && then_ > 0 && round < then_ + 5) then return none
  modify fun st => { st with recent := st.recent.set! slot round }
  tick
  record fun n => { n with probes := n.probes + 1 }
  let trial : Claim := ⟨b.flip, (← get).nodes.size⟩
  let result ← match t.tighten s.p trial with
  | .error c => pure (.error c)
  | .ok t =>
    let (r, k) := t.solve 20
    record fun n => { n with pivots := n.pivots + k }
    pure r
  if let .error c := result then
    return some (← discharge (← suppose b.flip) c)
  return none

inductive Action where
  | split (b : Bound)
  | result (r : Except Conflict Claim)

def delayed (s : Setup) (d : Db) (id : Nat) :
    M (Option (Except Conflict Claim)) :=
  modifyGet fun st =>
    let a := fire s { db := d, nodes := st.nodes } id
    let r := if let some c := a.cf then some (.error c) else a.add[0]?.map .ok
    (r, { st with nodes := a.nodes })

/-- Prefer a case of comparable magnitudes, ahead of splitting on zero.
This helps when one term of a sum has to dominate but other terms
might vanish. -/
def comparable (s : Setup) (d : Db) (t : Tab) : Option Bound := Id.run do
  let mut found := none
  for c in s.candidates do
    if known d c.base && !known d c.pos then
      let r := t.rank s.p c.cmp.var
      let b := { c.cmp with s := .strict }
      if holds r b then return some b
      if holds r c.cmp && found.isNone then found := some c.cmp
  return found

/-- Inspect the model. If stuck, find a rule violation and try to
prove a guard by linear arithmetic; failing that, pick an unknown
guard to prove by contradiction (branch).

Exception: near the root, first try a suggested branch from
`comparable`. Motivation:
    |a| ≤ |x| + |y| + |z|, a ≠ 0.
If for instance we can refute |a| ≤ K|x| using log identities,
but we cannot refute x ≠ 0, then we'd prefer not to have to reason
separately in the x = 0 and x ≠ 0 cases. Try to refute
|a| ≤ K|x| directly. We are not choosing arbitrarily here: only do
it when |x| > 0 in the LP model but its nonzeroness isn't yet known,
i.e. when its magnitude might matter.

At entry, propagated eagerly and solved linear system, so the LP
model satisfies the db (even derived bounds not explicitly included
in the LP). A violated rule then has all its guards supported by
this model. An eager violated rule has some unknown guard (else
propagation would have given a contradiction), and a delayed one
can be applied on demand. -/
def choose (depth : Nat) (s : Setup) (d : Db) (t : Tab) : M Action := do
  let mut first := none
  let mut cache := Array.replicate t.vars.size 7
  let before := (← get).stats.probes
  for retry in #[false, true] do
    let mut cur := 0
    for _ in [:s.order.size] do
      let (i, newCache) := violation s t cur cache
      cache := newCache
      if i == s.order.size then break
      let id := s.order[i]!
      let r := s.p.rules[id]!
      if r.prio ≥ 10 then
        if let some x ← delayed s d id then return .result x
      for b in r.guards do
        if !(known d b) then
          if first.isNone then
            if depth < 3 then
              if let some cmp := comparable s d t then return .split cmp.flip
            first := some b
          if let some r ← probe s t b retry then return .result r
      cur := i + 1
      if (← get).stats.probes > before + 6 then break
    if first.isNone then break
  if let some b := first then
    if depth ≥ 3 && depth < 6 then
      if let some cmp := comparable s d t then return .split cmp.flip
    return .split b
  throwThe Failure (.stuck t)

/-- Forward propagate first and collect all new LP bounds.
If seed? is none, this is the initial step. -/
def beginStep (s : Setup) (d : Db) (t : Tab) (ns : Array ProofNode) (seed? : Option Claim) :
    Except Conflict (Db × Tab) × Array ProofNode :=
  let a := propagate s { db := d, nodes := ns } seed?
  if let some c := a.cf then (.error c, a.nodes) else
  let result := a.add.foldlM (fun t c => Tab.tighten t s.p c) t
  (result.map (a.db, ·), a.nodes)

partial def loop (s : Setup) (depth : Nat) (d : Db) (t : Tab) (seed? : Option Claim) :
    M Conflict := do
  tick
  record fun n => { n with rounds := n.rounds + 1 }
  let propagated ← modifyGet fun st =>
    let (r, nodes) := beginStep s d t st.nodes seed?
    (r, { st with nodes })
  let (d, t) ← match propagated with
  | .ok t => pure t
  | .error c => return c
  let t ← match ← solveLP t with
  | .ok t => pure t
  | .error c => return c
  let next ← match ← choose depth s d t with
  | .result r => pure r
  | .split b =>
    if depth ≥ 12 then throwThe Failure .depth
    record fun n => { n with splits := n.splits + 1 }
    let c ← suppose b.flip
    discharge c (← loop s (depth + 1) d t (some c))
  match next with
  | .error cf => return cf
  | .ok c => loop s depth d t (some c)

public def search (p : Problem) :
    CoreM (Except Failure Conflict × Array ProofNode × Stats × Problem) := do
  if p.atoms.size > 256 || p.forms.size > 8192 || p.rules.size > 8192 then
    return (.error .size, #[], {}, p)
  let st : S := { recent := Array.replicate (12 * p.forms.size) 0 }
  let s := setup p
  -- s.p extends p by auxiliary forms for path propagation only.
  -- Only original forms are mentioned in the rules; only those are
  -- needed in the LP and in the probe recency table.
  let d := Array.replicate (2 * s.p.forms.size) none
  let (r, st) ← (loop s 0 d (Tab.init p) none).run st
  return (r, st.nodes, st.stats, s.p)

end

end OAI.Analysis.Langlands.Growth.Search
