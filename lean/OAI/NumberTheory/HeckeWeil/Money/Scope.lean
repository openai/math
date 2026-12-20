module
public import OAI.NumberTheory.HeckeWeil.Money.Parse

/-!
# Scope selection heuristic

Model inputs as hyperedges on term nodes. Try to use a small subproblem
near the focus (the goal and any explicit arguments). Prefer facts
connecting already relevant atoms, and extend through low-degree nodes.
-/

public meta section
namespace OAI.NumberTheory.HeckeWeil.Money.Scopes

def dedup (fs : Array Input) : Array Input := Id.run do
  let mut seen : Std.HashMap (Nat × Nat × Option Rel) Nat := {}
  let mut out := #[]
  for f in fs do
    let k := (f.x, f.y, f.rel)
    if let some i := seen[k]? then
      out := out.modify i fun g =>
        { g with focus := f.focus || g.focus
                 gap? := g.gap? <|> f.gap?
                 gapRev? := g.gapRev? <|> f.gapRev? }
    else
      seen := seen.insert k out.size
      out := out.push f
  return out

/-- Traverse subterms into a visited bitset and array. -/
partial def collect (a : Arena) (i : Nat) (s : Nat × Array Nat) : Nat × Array Nat :=
  if s.1.testBit i then s
  else (a.op i).args.foldl (fun s j => collect a j s)
    (s.1 ||| (1 <<< i), s.2.push i)

def atoms (a : Arena) := a.terms.map (fun t => match t.op with | .atom _ => true | _ => false)

/-- Open terms (containing an atom). -/
def features (a : Arena) (atom : Array Bool) : Array Bool :=
  a.terms.foldl (fun out t => out.push (atom[t.id]! || t.op.args.any (out[·]!))) #[]

structure Edge where
  index : Nat
  fact : Input
  terms : Array Nat
  atoms : Array Nat
  /-- open subterms -/
  keys : Array Nat
  fee : Nat := 0

def edges (a : Arena) (fs : Array Input) : Array Edge :=
  let atom := atoms a
  let open_ := features a atom
  fs.mapIdx fun i f =>
    let terms := (collect a f.y (collect a f.x (0, #[]))).2
    { index := i, fact := f, terms,
      atoms := terms.filter (atom[·]!), keys := terms.filter (open_[·]!) }

def far := 100

/-- Set fees on edges by approximate graph distances. Traversal cost includes
a log branching factor (term frequency) to favor low-degree paths.
In addition to distance to reach an edge, charge distance needed to
reach all its atoms, and charge a little for introducing new key terms. -/
def fees (n : Nat) (es : Array Edge) : Array Edge := Id.run do
  let mut freq : Array Nat := .replicate n 0
  let mut d : Array Nat := .replicate n far
  for e in es do
    -- discount unary facts which don't raise branching much
    let weight := if e.atoms.size >= 2 || e.fact.focus then 4 else 1
    for i in e.keys do
      freq := freq.modify i (· + weight)
      if e.fact.focus then d := d.set! i 0
  let toll := freq.map fun k => 1 + 2 * ((max 4 (k - 4)).log2 - 2)
  let distance := fun (d : Array Nat) (e : Edge) =>
    e.keys.foldl (fun m i => min m (d[i]! + toll[i]! + (e.atoms.size - 3).log2)) far
  -- approximate shortest distances by relaxation
  let sweep := fun (d : Array Nat) (e : Edge) =>
    let m := distance d e
    if m == far then d
    else e.keys.foldl (fun d i => d.modify i (min m)) d
  for _ in [:3] do
    d := es.foldl sweep d
    d := es.foldr (fun e d => sweep d e) d
  let d' := d
  return es.map fun e =>
    let via := distance d' e
    let last := e.atoms.foldl (fun m i => max m d'[i]!) 0
    let novelty := e.keys.foldl (fun m i => if d'[i]! == 0 then m else m + 1) 0
    let fee :=
      if e.fact.focus then 0
      else if via >= far then far * 10
      else 1 + 3 * last + via +
        (if e.atoms.size ≤ 1 then min 32 (3 * novelty) else min 4 novelty)
    { e with fee }

/-- Profile over terms in a scope. -/
structure Profile where
  size : Nat := 0
  /-- number of multiplicative operations, broadly construed -/
  nonlinear : Nat := 0
  inverse : Bool := false
  variablePower : Bool := false
  transcendental : Bool := false

def profile (a : Arena) (xs : Array Nat) : Profile :=
  xs.foldl (fun p i =>
    match a.op i with
    | .mul x _ =>
      if (a.term x).posQ?.isNone then { p with nonlinear := p.nonlinear + 1 } else p
    | .pow .. | .sqrt .. => { p with nonlinear := p.nonlinear + 1 }
    | .inv .. => { p with nonlinear := p.nonlinear + 1, inverse := true }
    | .rpow _ j => { p with nonlinear := p.nonlinear + 1, transcendental := true
                            variablePower := p.variablePower || (a.rat? j).isNone }
    | .log .. | .exp .. => { p with nonlinear := p.nonlinear + 1, transcendental := true }
    | _ => p) { size := xs.size }

structure Scope where
  label : String
  facts : Array Input
  profile : Profile

def order (es : Array Edge) : Array Edge :=
  es.qsort fun x y => if x.fee == y.fee then x.index < y.index else x.fee < y.fee

/-- Take low-fee edges, within a complexity budget, without permuting inputs.
`es` in original order; `ranked` in fee order. -/
def select (label : String) (a : Arena) (ranked es : Array Edge) (fee budget : Nat) :
    Scope := Id.run do
  let mut chosen := 0
  let mut spent := 0
  let mut seen := 0
  let mut xs := #[]
  for e in ranked do
    if e.fee > fee || (spent >= budget && !e.fact.focus) then break
    chosen := chosen ||| (1 <<< e.index)
    if !e.fact.focus then spent := spent + 1
    for i in e.terms do
      if !seen.testBit i then
        seen := seen ||| (1 <<< i)
        xs := xs.push i
        if !e.fact.focus then spent := spent + 2
  let mask := chosen
  return ⟨label, es.filterMap (fun e => if mask.testBit e.index then some e.fact else none),
    profile a xs⟩

def full (a : Arena) (fs : Array Input) : Scope :=
  let (_, xs) := fs.foldl (fun s f => collect a f.x (collect a f.y s)) (0, #[])
  ⟨"full", fs, profile a xs⟩

/-- Increasing scopes; the last can include unrelated contradictions. -/
def portfolio (p : Problem) (prune : Bool) : Array Scope := Id.run do
  let a := p.arena
  let fs := dedup p.inputs
  let all := full a fs
  if !prune || (fs.size <= 6 && all.profile.size <= 32) then return #[all]
  let es := fees a.terms.size (edges a fs)
  let ranked := order es
  let core := select "core" a ranked es 18 52
  let near := select "near" a ranked es (far * 10 - 1) 128
  let last :=
    if all.profile.size <= 150 && fs.size <= 200 then all
    else select "wide" a ranked es (far * 10) 320
  -- Skip intermediate scopes if barely smaller.
  let worth := fun (s t : Scope) =>
    0 < s.facts.size && s.profile.size + s.facts.size + 4 < t.profile.size + t.facts.size
  let (second, rest) := if worth near last then (near, #[last]) else (last, #[])
  return (if worth core second then #[core, second] else #[second]) ++ rest

end OAI.NumberTheory.HeckeWeil.Money.Scopes
