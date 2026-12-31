module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Basis

/-!
# Price solver

Proof search combining sparse simplex with heuristics to generate useful
additional linear constraints:

* `Simplex`: linear theory solver.
* `Search`: case-splitting proof engine.
* `Nonlinear`: cut and split heuristics for multiplication.
* `Ideal`: optional Buchberger extension for polynomial equations.

Pure metacode with callbacks for building proof terms. The common language
is; for how the pieces are invoked
see `solve`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

set_option autoImplicit false

public section

/-!
## Price: linear relaxation

A small sparse dual simplex dictionary, with lower-bounded slack variables and
unrestricted variables for monomials (including `1` itself, which we assert positive).
Strict constraints can be normalized by homogeneity: set the lower bound to
one instead of zero on those slacks. Nonbasic slacks stay exactly at their
lower bounds; we pivot to try to bring basic slacks into bounds too.
On conflict we read off a Farkas certificate from one row and combine just
those literals in the proof.
-/

meta section
open Lean

namespace Simplex

-- Sparse rows sorted on variable number; only nonzero entries.

abbrev Lin := List (Nat × Rat)

-- `a*x + y`, with `a` nonzero

private partial def axpy (a : Rat) (x y : Lin) : Lin :=
  match x, y with
  | [], _ => y
  | _, [] => x.map fun (i, t) => (i, a * t)
  | (i, s) :: xs, (j, t) :: ys =>
    if i == j then
      let u := a * s + t
      if u == 0 then axpy a xs ys else (i, u) :: axpy a xs ys
    else if i < j then (i, a * s) :: axpy a xs y
    else (j, t) :: axpy a x ys

private def insertCoeff (k : Nat) (c : Rat) (y : Lin) : Lin :=
  axpy c [(k, 1)] y

private def coeff (k : Nat) : Lin → Option Rat
  | [] => none
  | (i, s) :: xs => if i == k then some s else if i < k then coeff k xs else none

structure Var where
  /-- For slacks the associated inequality; for free variables none. -/
  slack : Option Fact
  val : Rat
  /-- Basic variables have a row expressing them through non-basics. -/
  row : Option Lin
  deriving Inhabited

structure Table where
  ids : Std.HashMap Mon Nat := {}
  vars : Array Var := #[]
  deriving Inhabited

def value (t : Table) (m : Mon) : Rat :=
  if let some i := t.ids[m]? then t.vars[i]!.val else 0

def eval (t : Table) (p : Poly) : Rat :=
  p.foldl (init := 0) fun v (m, c) =>
    let a := value t m
    if a == 0 then v else v + c * a

def satisfies (t : Table) (l : Lit) : Bool :=
  let v := eval t l.p
  if l.strict then v > 0 else v ≥ 0

private def bound (f : Fact) : Rat := if f.strict then 1 else 0

def add (t : Table) (f : Fact) : Table := Id.run do
  let mut vl := 0
  let mut row := []
  let mut ids := t.ids
  let mut vs := t.vars
  for (m, a) in f.p do
    if let some i := ids[m]? then
      let v := vs[i]!
      vl := vl + a * v.val
      if let some r := v.row then row := axpy a r row
      else row := insertCoeff i a row
    else
      let i := vs.size
      ids := ids.insert m i
      vs := vs.push ⟨none, 0, none⟩
      row := insertCoeff i a row
  return ⟨ids, vs.push ⟨some f, vl, some row⟩⟩

/--
The bound of variable `i` is violated for the row `xi = ... + c*xj + ...`.
Increase `xi` to its bound by adjusting `xj`; solve for `xj`.
-/
private def pivot (vs : Array Var) (i : Nat) (row : Lin) (target : Rat) (j : Nat) (c : Rat) :
    Array Var := Id.run do
  let delta := (target - vs[i]!.val) / c
  -- equation v has coefficient -1 on j, so use it to eliminate j everywhere.
  let v := axpy (-1 / c) row [(i, 1 / c)]

  let mut vs := vs.modify i fun w => ⟨w.slack, target, none⟩
  for k in [:vs.size] do
    let w := vs[k]!
    if let some r := w.row then
      if let some a := coeff j r then
        vs := vs.set! k ⟨w.slack, w.val + a * delta, some (axpy a v r)⟩
  return vs.modify j fun w =>
    ⟨w.slack, w.val + delta, some (insertCoeff j 1 v)⟩

inductive Status where
  | feasible
  | next (t : Table)
  | conflict (proof : Expr)

private partial def sum (fs : Array Fact) (start stop : Nat) : Fact :=
  if start + 1 ≥ stop then fs[start]! else
    let mid := (start + stop) / 2
    (sum fs start mid).add (sum fs mid stop)

-- `f` is violated and every term in `row` is a slack with negative
-- coefficient. Some slack (possibly `f`) strict — else current value
-- of `f` would be zero, satisfying its weak bound. So we get a combination
-- of known facts proving `0 < 0`.

private def conflict (vs : Array Var) (f : Fact) (row : Lin) : Expr :=
  let fs := row.foldl (init := #[f]) fun a (j, c) => a.push (vs[j]!.slack.get!.scale (-c))
  (sum fs 0 fs.size).conflict

def step (t : Table) : Status := Id.run do
  for i in [:t.vars.size] do
    let v := t.vars[i]!
    if let some f := v.slack then
      if v.val < bound f then
        let row := v.row.get!
        for (j, c) in row do
          if c > 0 || t.vars[j]!.slack.isNone then
            return .next ⟨t.ids, pivot t.vars i row (bound f) j c⟩
        return .conflict (conflict t.vars f row)
  return .feasible

end Simplex

/-!
## Price: proof search

Combines incremental simplex with case splits on demand and external cut generation.
Backjumping is implemented by inspecting actual dependencies in the proof expression;
case split assumptions are tracked with local placeholder expressions, abstracted when
returning from the recursive call.
-/

namespace Search

structure Choice where
  left : Form
  right : Form
  proof : Expr

-- Search branch. Facts are linear constraints, added lazily to `table`
-- (solution may satisfy a strict fact even if the value is <1).
-- Choices are known disjunctions the solution should also satisfy.

structure Node where
  table : Simplex.Table := {}
  facts : Array Fact := #[]
  choices : Array Choice := #[]

def Node.add (n : Node) (f : Fact) : Node := {n with facts := n.facts.push f}

def Node.putForm (n : Node) (f : Form) (p : Expr) : Node :=
  match f with
  | .skip .. => n
  | .leaf _ l cert => n.add ⟨l, Thunk.mk fun _ => cert p⟩
  | .step _ a cert => n.putForm a (cert p)
  | .both _ a b =>
    (n.putForm a (mkApp3 (mkConst ``And.left) a.raw b.raw p)).putForm b
      (mkApp3 (mkConst ``And.right) a.raw b.raw p)
  | .either _ a b => {n with choices := n.choices.push ⟨a, b, p⟩}

def root (xs : Array Assertion) : Node :=
  xs.foldl (fun n a => n.putForm a.form a.proof) ({facts := #[Fact.one]})

def Node.violated? (n : Node) : Option Choice :=
  let ev := Simplex.satisfies n.table
  n.choices.find? fun c => !c.left.eval ev && !c.right.eval ev

/-- A possible plugin decision at a node with a model of the current linear facts.
E.g., the model might still violate a disjunction, so we should split on it. -/
inductive Move where
  | stuck
  | split (c : Choice)
  | extend (n : Node)

abbrev Plugin (σ : Type) := Node → σ → Move × σ

def linear (n : Node) (_ : Unit) : Move × Unit :=
  ((n.violated?.map Move.split).getD .stuck, ())

inductive Result where
  | conflict (proof : Expr)
  | stuck (n : Node)
  | limit
  deriving Inhabited

-- Thread the remaining fuel. `pfx` is a fresh name to use as prefix;
-- distinct split-assumption placeholders by strict decrease of `fuel`.
-- (Reuse at the same split for the two independent branch calls.)

private partial def go {σ : Type} (pfx : Name) (ext : Plugin σ)
    (n : Node) (s : σ) (fuel : Nat) : Result × Nat :=
  if fuel == 0 then (.limit, 0) else
    let fuel := fuel - 1
    match Simplex.step n.table with
    | .conflict r => (.conflict r, fuel)
    | .next t => go pfx ext {n with table := t} s fuel
    | .feasible =>
      if let some f := n.facts.find? fun f => !Simplex.satisfies n.table f.toLit then
        go pfx ext {n with table := Simplex.add n.table f} s fuel
      else
        let (move, s) := ext n s
        match move with
        | .stuck => (.stuck n, fuel)
        | .extend n => go pfx ext n s fuel
        | .split c =>
          let n := {n with choices := n.choices.filter (fun d => d.proof != c.proof)}
          let id : FVarId := ⟨.num pfx fuel⟩
          let v := mkFVar id
          match go pfx ext (n.putForm c.left v) s fuel with
          | (.conflict l, k) =>
            if !l.containsFVar id then (.conflict l, k)
            else
              match go pfx ext (n.putForm c.right v) s k with
              | (.conflict r, k) =>
                if !r.containsFVar id then (.conflict r, k)
                else
                  let a := c.left.raw; let b := c.right.raw
                  (.conflict (mkApp5 (mkConst ``K.split) a b c.proof
                    (mkLambda `h .default a (l.abstract #[v]))
                    (mkLambda `h .default b (r.abstract #[v]))), k)
              | u => u
          | u => u

def run {σ : Type} (pfx : Name) (ext : Plugin σ) (n : Node) (s : σ)
    (fuel : Nat) : Result := (go pfx ext n s fuel).1

end Search
end

/-!
## Price: nonlinear cuts

We use a sparse, model-guided product heuristic. Suppose the linear assignment
(to all monomials) gives incompatible signs to p, q, pq. We can split if necessary
to learn the signs of p and q, or multiply known inequalities. Squares are a special case.

Candidates are generated around monomials in the constraints: if p and q have
terms whose product hits such a monomial. This is useful e.g. in proving that a
multiplication is monotone: the needed cut often has an exact match with a
monomial of the goal. Further cuts can be activated by monomials produced this way.
-/

theorem K.Pos.zero : K.Pos false 0 := le_refl (0 : ℝ)

theorem K.splitSign (s : Bool) (p q : ℝ) (e : K.Adds p q 0) :
    K.Pos (!s) q ∨ K.Pos s p := by
  have : q = -p := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  subst q
  cases s
  · simpa [K.Pos] using lt_or_ge p 0
  · simpa [K.Pos] using le_or_gt p 0

meta section
namespace Nonlinear
open Lean Search

-- Potential product cut: `p * q = r` (as formal polynomials).

structure Cand where
  p : Poly
  q : Poly
  r : Poly

/-- Static index of potential factors by monomial. -/
structure Setup where
  factors : Std.HashMap Mon (Array Poly)
  degree : Nat
  limit : Nat

private def canonical (p : Poly) : Poly :=
  if let some (_, c) := p.head? then if c < 0 then p.neg else p
  else []

-- Some cheap forward sign propagation on comparisons and products of input terms.
-- An edge p, q -> r means r is their sum or product.

structure Edge where
  other : Poly
  result : Poly
  mul : Bool

abbrev Edges := Std.HashMap Poly (List Edge)
abbrev Triples := Array (Poly × Poly × Poly)
abbrev Known := Std.HashMap Poly Fact

private def addEdge (es : Edges) (p : Poly) (e : Edge) : Edges :=
  es.insert p (e :: es.getD p [])

private def edges (links products : Triples) : Edges := Id.run do
  let put (mul : Bool) (p q r : Poly) (es : Edges) :=
    addEdge (addEdge es p ⟨q, r, mul⟩) q ⟨p, r, mul⟩
  let mul := put true
  let add := put false
  let mut es : Edges := ∅
  for (p, q, r) in links do
    -- Propagate both ways along a comparison p ≤ r (or p ≥ r).
    es := es |> add p q r |> add r.neg q p.neg |> add p.neg q.neg r.neg |> add r q.neg p
  for (p, q, r) in products do
    es := es |> mul p q r |> mul p.neg q.neg r |> mul p.neg q r.neg |> mul p q.neg r.neg
  return es

def startKnown : Known :=
  let z : Fact := ⟨⟨[], false⟩, Thunk.mk fun _ => mkConst ``K.Pos.zero⟩
  (∅ : Known).insert [] z

structure Pool where
  setup : Setup
  edges : Edges
  squares : Array Fact
  known : Known := startKnown
  rules : Array Rule
  targets : Std.HashSet Mon := {}
  seen : Std.HashSet (Poly × Poly) := {}
  cand : Array Cand := #[]
  -- Propagation and growth each have examined node facts up to `i` (exclusive).
  i : Nat := 0

private def offer (pool : Pool) (p q : Poly) : Pool :=
  if pool.seen.size >= pool.setup.limit || p.length * q.length > 24 ||
      pool.seen.contains (p, q) || pool.seen.contains (q, p) then pool
  else
    let pool := {pool with seen := pool.seen.insert (p, q)}
    let r := p.mul q
    if r.any (fun t => t.1.degree > pool.setup.degree) then pool
    else {pool with cand := pool.cand.push ⟨p, q, r⟩}

private def pair (pool : Pool) (a b : Mon) : Pool := Id.run do
  let ps := pool.setup.factors.getD a #[] |>.push a.poly
  let qs := pool.setup.factors.getD b #[] |>.push b.poly
  let mut pool := pool
  for p in ps do
    for q in qs do
      if pool.seen.size >= pool.setup.limit then return pool
      pool := offer pool p q
  return pool

private def consPow (x : Atom) (n : Nat) (m : Mon) : Mon :=
  if n == 0 then m else (x, n) :: m

-- Process the monomial smallest variable first, building the factors
-- (largest first) in `a` and `b`. Only used when <32 pairs.

private def allPairs (pool : Pool) : Mon → Mon → Mon → Pool
  | [], a, b =>
    if !a.isEmpty && !b.isEmpty && Mon.cmp a b != .gt then pair pool a b else pool
  | (x, k) :: t, a, b => Id.run do
    let mut pool := pool
    for i in [0:k + 1] do
      pool := allPairs pool t (consPow x i a) (consPow x (k - i) b)
    return pool

-- For high degrees, just split each exponent in half (balancing odd ones).

private def half : Mon → Mon × Mon × Bool
  | [] => ([], [], false)
  | (x, k) :: t =>
    let (a, b, s) := half t
    let i := if s then (k + 1) / 2 else k / 2
    (consPow x i a, consPow x (k - i) b, if k % 2 == 0 then s else !s)

private def target (pool : Pool) (m : Mon) : Pool :=
  if pool.seen.size >= pool.setup.limit || m.degree <= 1 || pool.targets.contains m then pool
  else
    let pool := {pool with targets := pool.targets.insert m}
    if m.foldl (fun n t => min 32 (n * (1 + t.2))) 1 < 32 then
      allPairs pool m.reverse [] []
    else
      let (a, b, _) := half m
      pair pool a b

private def grow (pool : Pool) (n : Node) : Pool := Id.run do
  let mut pool := pool
  for i in [pool.i:n.facts.size] do
    for (m, _) in n.facts[i]!.p do pool := target pool m
  return {pool with i := n.facts.size}

def setup (polys : Array Poly) (extraDegree limit : Nat) : Setup := Id.run do
  let mut factors := ∅
  let mut seen : Std.HashSet Poly := {}
  let mut degree := 2
  for p in polys do
    let p := canonical p
    if seen.contains p then continue
    seen := seen.insert p
    for (m, _) in p do
      if m.isEmpty then continue
      degree := max degree m.degree
      if p.length > 16 || p == m.poly then continue
      let fs := factors.getD m #[]
      if fs.size < 12 then factors := factors.insert m (fs.push p)
  return {factors, degree := degree + extraDegree, limit}

-- AM-GM squares: (a ± b)² if a², b² and ab all occur.

private def squares (polys : Array Poly) : Array Fact := Id.run do
  let mut roots : Array Mon := #[[]]
  let mut seen : Std.HashSet Mon := (∅ : Std.HashSet Mon).insert []
  for p in polys do
    for (m, _) in p do
      if !seen.contains m then
        seen := seen.insert m
        if roots.size < 24 && m.all (fun t => t.2 % 2 == 0) then
          roots := roots.push (m.map fun (x, i) => (x, i / 2))
  let mut out := #[]
  for i in [:roots.size] do
    for j in [:i] do
      let a := roots[i]!
      let b := roots[j]!
      if seen.contains (a.mul b) then
        if out.size >= 64 then return out
        out := out.push (Fact.square (a.poly.add b.poly))
        out := out.push (Fact.square (a.poly.add b.poly.neg))
  return out

-- Index additive and multiplicative triples as sign propagation edges;
-- compute the initial product candidates (starting with the multiplicative
-- triples) and optional extra squares.

def start (polys : Array Poly) (rules : Array Rule) (links products : Triples)
    (extraDegree limit : Nat) : Pool := Id.run do
  let ps := rules.map (·.conclusion.p)
  let mut pool : Pool := {
    setup := setup (ps ++ polys) extraDegree limit
    rules
    squares := if limit == 0 then #[] else squares polys
    edges := edges links products
    cand := products.map fun (p, q, r) => ⟨p, q, r⟩
  }
  for p in ps ++ polys do
    for (m, _) in p do pool := target pool m
  return pool

private def known? (s : Known) (p : Poly) (strict : Bool) : Option Fact :=
  s[p]?.filter fun f => f.strict || !strict

private def propagate (n : Node) (pool : Pool) : Node × Pool := Id.run do
  let mut known := pool.known
  let mut todo := []
  for i in [pool.i:n.facts.size] do
    let f := n.facts[i]!
    if (known? known f.p f.strict).isNone then
      known := known.insert f.p f
      todo := f :: todo
  let mut n := n
  -- Each push strictly improves knowledge at the target of some edge.
  repeat
    let f :: fs := todo | break
    todo := fs
    for e in pool.edges.getD f.p [] do
      if let some g := known[e.other]? then
        let s := if e.mul then f.strict && g.strict else f.strict || g.strict
        if (known? known e.result s).isNone then
          let h := if e.mul then f.mul g else f.add g
          n := n.add h
          known := known.insert e.result h
          todo := h :: todo
  return (n, {pool with known})

private def leaf (p : Poly) (strict : Bool) : Form :=
  let l := (⟨p, strict⟩ : Lit)
  .leaf l.expr l id

private def split (p : Poly) (strict : Bool) : Move :=
  let q := p.neg
  let r := addsCert p q
  .split ⟨leaf q (!strict), leaf p strict,
    mkApp4 (mkConst ``K.splitSign) (toExpr strict) r.x r.y r.proof⟩

-- If two premises are known, add their product directly. Otherwise ask
-- to split on the first unknown. Prefer adding an inequality over a split.
-- Scores (heuristic `propose` below):
--   0    stuck
--   1,2  product split with neither premise known
--   3,4  product split with one known
--   5    split due to violation of disjunction or rule
--   8,9  product fact (both premises known)
-- Product pairs of scores are for strict vs weak premises resp.

private def improve (n : Node) (known : Known) (best : Nat × Move)
    (p q : Poly) (strict : Bool) : Nat × Move :=
  let bump := if strict then 0 else 1
  let trySplit (score : Nat) (t : Poly) :=
    if best.1 < score + bump then (score + bump, split t strict) else best
  match known? known p strict, known? known q strict with
  | some f, some g => (8 + bump, .extend (n.add (f.mul g)))
  | some _, none => trySplit 3 q
  | none, some _ => trySplit 3 p
  | none, none => trySplit 1 p

private def useRule (known : Known) (r : Rule) : Fact :=
  ⟨r.conclusion, Thunk.mk fun _ =>
    r.derive fun l =>
      let f := known[l.p]!
      if f.strict && !l.strict then
        mkApp2 (mkConst ``K.Pos.weaken) l.p.expr f.proof.get
      else f.proof.get⟩

private def propose (n : Node) (pool : Pool) : Move := Id.run do
  for f in pool.squares do
    if !Simplex.satisfies n.table f.toLit then return .extend (n.add f)
  let mut best := if let some c := n.violated? then (5, Move.split c) else (0, Move.stuck)
  let known := pool.known
  for r in pool.rules do
    if !Simplex.satisfies n.table r.conclusion && r.premises.all (Simplex.satisfies n.table) then
      if let some l := r.premises.find? (fun l => (known? known l.p l.strict).isNone) then
        if best.1 < 5 then best := (5, split l.p l.strict)
      else return .extend (n.add (useRule known r))
  for ⟨p, q, r⟩ in pool.cand do
    -- Seek a sign inconsistency for `p*q=r`. If `r` models zero,
    -- try to get strict signs of `p` and `q`; otherwise weak signs
    -- suffice, and also look for a square.
    if best.1 == 9 then break
    let c := Simplex.eval n.table r
    if c == 0 && best.1 >= 8 then continue
    if c < 0 && p == q then return .extend (n.add (Fact.square p))
    let a := Simplex.eval n.table p
    if c == 0 && a == 0 then continue
    let b := Simplex.eval n.table q
    if c == 0 then
      if b != 0 then
        best := improve n known best (if a < 0 then p.neg else p)
          (if b < 0 then q.neg else q) true
    else if c < 0 then
      if a >= 0 && b >= 0 then best := improve n known best p q false
      if a <= 0 && b <= 0 then best := improve n known best p.neg q.neg false
    else
      if a >= 0 && b <= 0 then best := improve n known best p q.neg false
      if a <= 0 && b >= 0 then best := improve n known best p.neg q false
  return best.2

-- Propagate signs along edges, grow the candidate pool, then propose
-- a move. `propagate` uses the new facts; `grow` advances the cursor.

def plugin : Plugin Pool := fun n pool =>
  let (n', pool) := propagate n pool
  let pool := grow pool n'
  if n'.facts.size > n.facts.size then (.extend n', pool)
  else (propose n pool, pool)

end Nonlinear
end

/-!
## Price algebraic mode

For goals such as rational identities one can request additional ideal reasoning.

As explicit equations come in (pairs of opposite inequalities), do some cheap
Buchberger completion. For selected polynomials belonging to the ideal we assert
that they vanish, as extra facts for the main search. Also, we split eagerly on
disjunctions likely to give us equations. For instance on seeing a reciprocal `y=x⁻¹`
we can try `xy=1` as an ideal generator first, and also need to prove the other case
`x=y=0`, where often the main solver again suffices.
-/

namespace K

def Zero (x : ℝ) : Prop := x = 0

namespace Zero

theorem nil : Zero 0 := by unfold Zero; exact Eq.refl _

theorem pair (x y : ℝ) (e : Adds x y 0) (hx : Pos false x) (hy : Pos false y) : Zero x :=
  (add_eq_zero_iff_of_nonneg hx hy).mp e |>.1

theorem mul (x y z : ℝ) (e : Muls x y z) (h : Zero y) : Zero z := by
  cases e
  exact mul_eq_zero_of_right _ h

theorem add (x y z : ℝ) (e : Adds x y z) (hx : Zero x) (hy : Zero y) : Zero z := by
  cases e; cases hx; cases hy; exact add_zero _

theorem sub (x y z : ℝ) (e : Adds x y z) (hz : Zero z) (hy : Zero y) : Zero x := by
  cases hy; cases hz
  simpa only [Adds, Zero, add_zero] using e

theorem forward (x : ℝ) (h : Zero x) : Pos false x := by cases h; exact le_refl _

theorem backward (x y : ℝ) (e : Adds x y 0) (h : Zero x) : Pos false y := by
  cases h
  have : y = 0 := (zero_add _).symm.trans e
  cases this
  exact le_refl _

end Zero
end K

meta section
namespace Ideal
open Lean Search

structure Eqn where
  p : Poly
  proof : Thunk Expr
  deriving Inhabited

namespace Eqn

def nil : Eqn := ⟨[], Thunk.mk fun _ => mkConst ``K.Zero.nil⟩

-- From two weak inequalities, polynomials opposite.

def pair (a b : Fact) : Eqn :=
  ⟨a.p, Thunk.mk fun _ =>
    let r := addsCert a.p b.p
    mkApp5 (mkConst ``K.Zero.pair) r.x r.y r.proof a.proof.get b.proof.get⟩

def add (a b : Eqn) : Eqn :=
  ⟨a.p.add b.p, Thunk.mk fun _ =>
    let r := addsCert a.p b.p
    mkApp6 (mkConst ``K.Zero.add) r.x r.y r.z r.proof a.proof.get b.proof.get⟩

def sub (a b : Eqn) : Eqn :=
  let p := a.p.add b.p.neg
  ⟨p, Thunk.mk fun _ =>
    let r := addsCert p b.p
    mkApp6 (mkConst ``K.Zero.sub) r.x r.y r.z r.proof a.proof.get b.proof.get⟩

def timesTerm (a : Eqn) (m : Mon) (c : Rat) : Eqn :=
  if m.isEmpty && c == 1 then a
  else
    let q : Poly := [(m, c)]
    let p := a.p.byTerm m c
    ⟨p, Thunk.mk fun _ =>
      let r := mulsCert q a.p
      mkApp5 (mkConst ``K.Zero.mul) r.x r.y r.z r.proof a.proof.get⟩

def assert (a : Eqn) (n : Node) : Node :=
  let y := a.p.neg
  let n := n.add ⟨⟨a.p, false⟩, Thunk.mk fun _ =>
    mkApp2 (mkConst ``K.Zero.forward) a.p.expr a.proof.get⟩
  n.add ⟨⟨y, false⟩, Thunk.mk fun _ =>
    let r := addsCert a.p y
    mkApp4 (mkConst ``K.Zero.backward) r.x r.y r.proof a.proof.get⟩

end Eqn

-- Graded reverse lexicographic (higher ID = later variable):
-- among maximal-degree terms, take the lex-minimal, i.e. the last.

private def lead (p : Poly) : Mon × Rat :=
  let r := p.foldl (init := (0, [], 0)) fun acc t =>
    let d := Mon.degree t.1
    if d >= acc.1 then (d, t) else acc
  r.2

structure Entry where
  e : Eqn
  m : Mon
  c : Rat

private def small (p : Poly) : Bool :=
  p.length ≤ 64 && p.all (fun t => t.2.num.natAbs.log2 < 512 && t.2.den.log2 < 512)

-- Find a multiple for leading-term cancellation by subtraction.

private def cancel? (basis : List Entry) (m : Mon) (c : Rat) : Option Eqn :=
  basis.findSome? fun t => (m.div? t.m).map fun a => t.e.timesTerm a (c / t.c)

-- Leading-term reduction for a known equation. Stop once its leading
-- monomial is no longer a multiple of a known leading monomial.

private def reduce (basis : List Entry) : Nat → Eqn → Option Entry
  | 0, _ => none
  | fuel + 1, e =>
    if e.p.isEmpty || !small e.p then none
    else
      let (m, c) := lead e.p
      if let some a := cancel? basis m c then reduce basis fuel (e.sub a)
      else some ⟨e, m, c⟩

-- And for a target equation.

private def prove (basis : List Entry) : Nat → Poly → Option Eqn
  | 0, _ => none
  | fuel + 1, p => do
    if p.isEmpty then return Eqn.nil
    guard (small p)
    let (m, c) := lead p
    let a ← cancel? basis m c
    if a.p == p then return a
    let b ← prove basis fuel (p.add a.p.neg)
    return b.add a

structure SPair where
  degree : Nat
  m : Mon
  a : Entry
  b : Entry

structure GB where
  basis : List Entry := []
  todo : List SPair := []
  fuel : Nat := 160

private def insert (g : GB) (e : Eqn) : GB := Id.run do
  if g.basis.length >= 48 then return g
  let some a := reduce g.basis 64 e | return g
  if a.m.isEmpty then return {basis := [a], fuel := 0}
  let mut ps := []
  for b in g.basis do
    let m := a.m.lcm b.m
    let d := m.degree
    -- Omit relatively prime pairs
    if d < a.m.degree + b.m.degree then ps := ⟨d, m, a, b⟩ :: ps
  let todo := (g.todo ++ ps).mergeSort (fun u v => u.degree <= v.degree)
  return {g with basis := a :: g.basis, todo}

private def spolynomial (p : SPair) : Eqn :=
  let u := p.a.e.timesTerm (p.m.div? p.a.m).get! 1
  let v := p.b.e.timesTerm (p.m.div? p.b.m).get! (p.a.c / p.b.c)
  u.sub v

private partial def complete (g : GB) : GB :=
  if g.fuel == 0 then g
  else
    if let p :: todo := g.todo then
      complete (insert {g with fuel := g.fuel - 1, todo} (spolynomial p))
    else g

structure State where
  gb : GB := {}
  /-- Candidate polynomials to try to prove zero. -/
  targets : Array Poly
  /-- Polynomials already found zero. -/
  done : Std.HashSet Poly := {}

def start (ps : Array Poly) : State := Id.run do
  let mut seen : Std.HashSet Poly := ∅
  let mut targets := #[]
  for p in #[Poly.const 1] ++ ps do
    if p.isEmpty || seen.contains p then continue
    seen := (seen.insert p).insert p.neg
    targets := targets.push p
  return {targets}

/-- Add new equations, try completing further, and assert new targets reduced to zero.
`done` means we already have both inequalities; due to limits, we don't necessarily
have a complete basis even for these equations. -/
private def infer (known : Std.HashMap Poly Fact) (n : Node) (s : State) : Node × State := Id.run do
  let mut g := s.gb
  let mut d := s.done
  let mut new := false
  for p in s.targets do
    if d.contains p then continue
    if let some a := known[p]? then
      if let some b := known[p.neg]? then
        if !a.strict && !b.strict then
          d := d.insert p
          new := true
          g := insert g (.pair a b)
  if !new then return (n, s)
  g := complete g
  let mut n := n
  for p in s.targets do
    if d.contains p then continue
    if let some e := prove g.basis 64 p then
      d := d.insert p
      n := e.assert n
  return (n, {s with gb := g, done := d})

private def immediate : Form → Array Lit
  | .skip .. | .either .. => #[]
  | .leaf _ l _ => #[l]
  | .step _ p _ => immediate p
  | .both _ p q => immediate p ++ immediate q

-- Look for a split that
-- * leads to conflict with known signs, or
-- * looks promising for a new equation in the left branch.

private def choice (n : Node) (known : Std.HashMap Poly Fact) : Option Choice := Id.run do
  let ok (l : Lit) :=
    !(known[l.p.neg]?.any (fun f => l.strict || f.strict))
  let mut pick := none
  for c in n.choices do
    if !c.left.eval ok && !c.right.eval ok then return some c
    if pick.isNone then
      let ls := immediate c.left
      for l in ls do
        if l.strict || known.contains l.p then continue
        let q := l.p.neg
        if known.contains q || ls.any (·.p == q) then
          pick := some c
          break
  return pick

def plugin {σ : Type} (next : Plugin σ) : Plugin (State × σ) := fun n (s, t) =>
  let known := n.facts.foldl (init := (∅ : Std.HashMap Poly Fact)) (fun m f => m.insert f.p f)
  let (n', s) := infer known n s
  if n'.facts.size > n.facts.size then (.extend n', s, t)
  else if let some c := choice n known then (.split c, s, t)
  else
    let (m, t) := next n t
    (m, s, t)

end Ideal
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
