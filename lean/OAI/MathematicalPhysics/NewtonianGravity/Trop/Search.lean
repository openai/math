module

public import OAI.MathematicalPhysics.NewtonianGravity.Gauge
public meta import OAI.MathematicalPhysics.NewtonianGravity.LP

/-!
# Proof-producing SAT + LP for `trop`

The engine takes clauses on arbitrary propositions, plus linear constraints
on degrees guarded by conjunctions of positive literals.

* Simple CDCL, intended for small problems. We try to assign false by default:
  e.g., a quantity is zero unless we know otherwise.
* One (incrementally updated, backtrackable) LP tableau per notion of degree.
* Theory conflicts, no theory propagation.
* Proofs via reverse unit propagation (`Why.resolve`). The proof for each
  learned clause is memoized to support DAG-like proofs.

This file is proof search. `Dual` knows how to turn LP conflicts into proofs,
and other files handle the domain-specific encoding into this engine.
-/

/-!
## Dual certificates for `trop`

The tactic models *degrees* of growth in one or more gauges. Think logarithmic
magnitude; products become sums. It also uses a finest, exact notion of magnitude
(actual absolute value).

The first part of this file proves infeasibility of systems of linear inequalities in
degrees, given (integer) coefficients forming a Farkas certificate. All we really
need is a cone (submonoid in the group of units), representing nonnegative degree.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Trop

/-! ## Representation of linear inequalities -/

@[expose] section

/-- Bundled carrier for generating proofs. -/
structure Ground where
  K : Type*
  [field : Field K]
  [order : LinearOrder K]
  [strict : IsStrictOrderedRing K]

attribute [instance] Ground.field Ground.order Ground.strict

instance : CoeSort Ground (Type _) := ⟨Ground.K⟩

variable {K : Ground}

/-- Generator. Its value at zero doesn't matter for the tactic. -/
def gen (x : K) : Kˣ :=
  if h : x ≠ 0 then Units.mk0 x h else 1

lemma val_gen (x : K) (h : x ≠ 0) : (gen x : K) = x := by
  rw [gen, dite_eq_left h]
  rfl

-- A row is encoded as nested applications of `cell` to `nil`.

def nil (K : Ground) : Kˣ := 1

def cell (x : K) (i : ℤ) (r : Kˣ) : Kˣ := gen x ^ i * r

/-- Nonnegative degree predicate. -/
structure Cone (K : Ground) where
  ge' : Kˣ → Prop
  one : ge' 1
  mul : {r s : Kˣ} → ge' r → ge' s → ge' (r*s)

def Cone.ge (c : Cone K) (r : Kˣ) : Prop := c.ge' r

def Cone.gt (c : Cone K) (r : Kˣ) : Prop := c.ge r ∧ ¬ c.ge r⁻¹

def Cone.eq (c : Cone K) (r : Kˣ) : Prop := c.ge r ∧ c.ge r⁻¹

def Cone.sub (c d : Cone K) : Prop := ∀ r, c.ge r → d.ge r

def fine (K : Ground) : Cone K where
  ge' r := 1 ≤ |(r : K)|
  one := (abs_one (α := K)).ge
  mul {r s} hr hs := by
    rw [Units.val_mul, abs_mul]
    exact one_le_mul_of_one_le_of_one_le hr hs

open scoped Gauge

def coarse (g : Gauge K) : Cone K where
  ge' r := 1 ≼⟦g⟧ (r : K)
  one := .refl ..
  mul {r s} hr hs := by
    have h := hr.mul hs
    rw [one_mul] at h
    exact h

end

variable {K : Ground}

lemma fine_sub (g : Gauge K) : (fine K).sub (coarse g) :=
  fun _ h => g.of_abs_le (abs_one.trans_le h)

lemma coarse_sub (g g' : Gauge K) (h : g ≤ g') : (coarse g).sub (coarse g') :=
  fun _ hr => Gauge.LE.mono hr h

namespace Dual

variable (c d : Cone K) (r : Kˣ)

lemma lift_ge (h : c.sub d) (hr : c.ge r) : d.ge r := h r hr

lemma lift_gt (h : c.sub d) (hr : c.gt r) : d.ge r := h r hr.1

lemma lift_eq (h : c.sub d) (hr : c.eq r) : d.eq r := ⟨h _ hr.1, h _ hr.2⟩

/-! ## Accumulating rows -/

lemma base : c.ge (nil K) := c.one

private lemma power (n : ℕ) (h : c.ge r) : c.ge (r ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact c.one
  | succ _ ih => rw [pow_succ]; exact c.mul ih h

/-- Add a multiple of row `r` to accumulator `a`, yielding `b`. -/
def Act (r : Kˣ) (n : ℤ) (a b : Kˣ) : Prop := r ^ n * a = b

variable (a b : Kˣ)

lemma step_ge (n : ℕ) (hr : c.ge r) (ha : c.ge a)
    (p : Act r (.ofNat n) a b) : c.ge b := by
  change r ^ (n : ℤ) * a = b at p
  rw [← p, zpow_natCast]
  exact c.mul (power c r n hr) ha

lemma step_gt (n : ℕ) (hr : c.gt r) (ha : c.ge a)
    (p : Act r (.ofNat n) a b) : c.ge b :=
  step_ge c r a b n hr.1 ha p

lemma step_eq (n : ℤ) (hr : c.eq r) (ha : c.ge a)
    (p : Act r n a b) : c.ge b := by
  cases n with
  | ofNat n => exact step_ge c r a b n hr.1 ha p
  | negSucc n =>
    unfold Act at p
    rw [← p, zpow_negSucc, ← inv_pow]
    exact c.mul (power c _ _ hr.2) ha

lemma finish (n : ℕ) (hr : c.gt r) (ha : c.ge a)
    (p : Act r (.ofNat (n+1)) a (nil K)) : False := by
  change r ^ ((n+1 : ℕ) : ℤ) * a = 1 at p
  rw [zpow_natCast, pow_succ', mul_assoc] at p
  apply hr.2
  rw [inv_eq_of_mul_eq_one_right p]
  exact c.mul (power c _ _ hr.1) ha

/-! ## Computing an accumulation step -/

/-- Insert an entry into a sparse vector. -/
def Ins (x : K) (i : ℤ) (a b : Kˣ) : Prop := gen x ^ i * a = b

lemma act_nil (n : ℤ) (a : Kˣ) : Act (nil K) n a a := by
  rw [Act, nil, one_zpow, one_mul]

lemma act_cell (x : K) (i : ℤ) (r : Kˣ) (n : ℤ) (a b t : Kˣ)
    (p : Act r n a t) (q : Ins x (i * n) t b) : Act (cell x i r) n a b := by
  unfold Act at *
  rw [cell, mul_zpow, ← zpow_mul, mul_assoc, p]
  exact q

lemma ins_skip (x : K) (i : ℤ) (y : K) (j : ℤ) (a b : Kˣ)
    (p : Ins x i a b) : Ins x i (cell y j a) (cell y j b) := by
  unfold Ins at *
  rw [cell, cell, mul_left_comm, p]

lemma ins_cell (x : K) (i : ℤ) (a : Kˣ) : Ins x i a (cell x i a) := Eq.refl _

lemma ins_zero (x : K) (a : Kˣ) : Ins x 0 a a := by
  rw [Ins, zpow_zero, one_mul]

lemma ins_drop (x : K) (i : ℤ) (a : Kˣ) : Ins x i (cell x (-i) a) a := by
  rw [Ins, cell, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

lemma ins_merge (x : K) (i j : ℤ) (a : Kˣ) :
    Ins x i (cell x j a) (cell x (i+j) a) := by
  rw [Ins, cell, cell, zpow_add, mul_assoc]

end Dual

/-! ## Proof emission -/

meta section

open Lean LP Dual

/-- Context for proof generation. -/
structure GroundExpr where
  u : Level
  arg : Expr

def GroundExpr.mkApp (k : GroundExpr) (name : Name) : Expr :=
  .app (.const name [k.u]) k.arg

def integer : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

-- For the small certificates here an insertion-sort style algorithm for
-- accumulating sparse vectors works well.

namespace Dual

structure Context extends GroundExpr where
  terms : Array Expr

private structure Entry where
  index : Nat
  value : Int
  x : Expr
  i : Expr
  row : Expr

-- Each entry caches the expression for the suffix starting there.
private abbrev Sparse := List Entry

variable (k : Context)

private def expr : Sparse → Expr
  | [] => k.mkApp ``nil
  | e :: _ => e.row

private def cons (index : Nat) (value : Int) (a : Sparse) : Sparse :=
  let x := k.terms[index]!
  let i := integer value
  ⟨index, value, x, i, mkApp3 (k.mkApp ``cell) x i (expr k a)⟩ :: a

private def sparse (row : Vec) : Sparse :=
  row.foldr (fun (i,j) => cons k i j) []

private def ins? (index : Nat) (v : Int) (x i : Expr) : Sparse → Option (Sparse × Expr)
  | [] => none
  | y :: a =>
    if y.index == index then
      let w := v + y.value
      if w == 0 then
        some (a, mkApp3 (k.mkApp ``ins_drop) x i (expr k a))
      else
        some (cons k index w a, mkApp4 (k.mkApp ``ins_merge) x i y.i (expr k a))
    else
      match ins? index v x i a with
      | none => none
      | some (b, p) =>
        some (cons k y.index y.value b,
          mkApp7 (k.mkApp ``ins_skip) x i y.x y.i (expr k a) (expr k b) p)

private def ins (index : Nat) (v : Int) (x : Expr) (a : Sparse) : Sparse × Expr :=
  if v == 0 then
    (a, mkApp2 (k.mkApp ``ins_zero) x (expr k a))
  else
    let i := integer v
    match ins? k index v x i a with
    | some r => r
    | none => (cons k index v a, mkApp3 (k.mkApp ``ins_cell) x i (expr k a))

private def act (a : Sparse) (v : Int) (n : Expr) : Sparse → Sparse × Expr
  | [] => (a, mkApp2 (k.mkApp ``act_nil) n (expr k a))
  | e :: r =>
    let (t, p) := act a v n r
    let (b, q) := ins k e.index (e.value * v) e.x t
    (b, mkApp9 (k.mkApp ``act_cell) e.x e.i (expr k r) n (expr k a) (expr k b) (expr k t) p q)

/-- A linear constraint with a coefficient in the dual certificate. -/
structure Item where
  row : Vec
  rel : Rel
  coeff : Int
  /-- Given the row expression, produce the proof. -/
  proof : Expr → Expr

/-- Emit proof of False. Input coefficients should be valid and nonzero. -/
def conflict (c : Expr) (items : List Item) : Expr := Id.run do
  -- Maintain that the accumulator has nonnegative degree, applying
  -- the row updates one by one. Leave a strict inequality for the
  -- last update (`finish`), which gives the contradiction.
  let (some last, items) := items.extractP (·.rel == .gt)
    | return panic! "trop: invalid LP certificate"
  let mut a := []
  let mut h := mkApp (k.mkApp ``base) c
  for e in items do
    let n := integer e.coeff
    let row := sparse k e.row
    let (b, p) := act k a e.coeff n row
    let r := expr k row
    let (lemmaName, coeff) := match e.rel with
      | .ge => (``step_ge, mkRawNatLit e.coeff.toNat)
      | .gt => (``step_gt, mkRawNatLit e.coeff.toNat)
      | .eq => (``step_eq, n)
    h := mkApp8 (k.mkApp lemmaName) c r (expr k a) (expr k b) coeff (e.proof r) h p
    a := b
  let row := sparse k last.row
  let (_, p) := act k a last.coeff (integer last.coeff) row
  let r := expr k row
  return mkApp7 (k.mkApp ``finish) c r (expr k a) (mkRawNatLit (last.coeff.toNat - 1))
    (last.proof r) h p

end Dual

end

end OAI.MathematicalPhysics.NewtonianGravity.Trop
end

public meta section

namespace OAI.MathematicalPhysics.NewtonianGravity.Trop

open Lean LP

/-! ## Literals and masks -/

/-- Literals, as bit indices. `2*i` for positive atom i. -/
abbrev Lit := Nat

/-- Encoding a complement. -/
def flipLit (i : Lit) : Lit := i ^^^ 1

/-- A supply of proofs for a trail segment or set of clause premises.
These may have loose bvars (when constructing learned clause proofs). -/
abbrev Evidence := Lit → Expr

namespace Mask

def bit (i : Lit) : Nat := 1 <<< i

def sub (x y : Nat) : Bool := x &&& y == x

def diff (x y : Nat) : Nat := x - (x &&& y)

-- Exactly one bit set, assuming at least one
def single (x : Nat) : Bool := x &&& (x-1) == 0

partial def indices (x : Nat) (acc : List Lit := []) : List Lit :=
  if x == 0 then acc
  else
    let i := x.log2
    indices (x - bit i) (i :: acc)

end Mask

/-! ## Clause proofs -/

/-- Refutation of a conjunction of literals.

If `head?` is specified, the proof derives this literal directly from
the premises (deps other than the complement of the head). Otherwise
it's a direct proof of False. -/
structure Why where
  deps : Nat
  head? : Option Lit
  proof : Evidence → Expr
  deriving Inhabited

def refute (i : Lit) (h : Expr) (nh : Expr) : Expr :=
  if i % 2 == 0 then mkApp nh h else mkApp h nh

namespace Why

def conflict (w : Why) (h : Evidence) : Expr :=
  let p := w.proof h
  if let some i := w.head? then refute i p (h (flipLit i)) else p

variable (ty : Lit → Expr)

private def lam (i : Lit) (body : Expr) : Expr :=
  .lam `h (ty i) body .default

-- A function boundary so the thunk is shared in the closure.
@[noinline]
private def curried (deps : Nat) (target : Lit) (rest : List Lit) (pf : Thunk Expr) : Why :=
  ⟨deps, some target, fun h =>
    let p := rest.foldl (fun p i => mkApp p (h i)) pf.get
    if target % 2 == 0 then mkApp2 (mkConst ``Classical.byContradiction) (ty target) p
    else p⟩

-- Close the clause proof by currying over premises, so that it can be
-- reused without copying. The pivot (complement of target) goes innermost,
-- allowing proof by contradiction.
private def curry (w : Why) (target : Lit) : Why :=
  let pivot := flipLit target
  let rest := Mask.indices (w.deps - Mask.bit pivot)
  let rev := pivot :: rest.reverse
  let proof : Thunk Expr := Thunk.mk fun _ =>
    rev.foldl (fun p i => lam ty i p) (w.conflict (fun i => .bvar (rev.idxOf i)))
  curried ty w.deps target rest proof

@[noinline]
private def withFact (w : Why) (h : Evidence) (i : Lit) (p : Expr) : Expr :=
  w.conflict fun j => if j == i then p else h j

-- A conflict clause uses literal i; explain i using a reason clause.
-- The generated proof just calculates a proof of i, then continues with
-- that fact added to the supply. If the reason can't be used directly in
-- that direction, curry as needed.
private def resolve (w : Why) (i : Lit) (reason : Why) : Why where
  deps := (w.deps - Mask.bit i) ||| (reason.deps - Mask.bit (flipLit i))
  head? := none
  proof h :=
    let r := if reason.head? == some i then reason else curry ty reason i
    withFact w h i (r.proof h)

end Why

/-! ## Input format -/

structure Clause extends Why where
  /-- Decision priority (smaller goes first) -/
  priority : Nat

/-- Guarded linear fact. -/
structure Fact where
  deps : Nat
  rel : Rel
  row : Vec
  proof : Evidence → Expr → Expr
  deriving Inhabited

/-- One LP per cone. -/
structure Theory where
  cone : Expr
  facts : List Fact

structure Problem extends Dual.Context where
  atoms : Array Expr
  clauses : Array Clause
  groups : List Theory

def Problem.ty (p : Problem) (i : Lit) : Expr :=
  let a := p.atoms[i/2]!
  if i%2 == 0 then a else mkNot a

namespace Search

/-! ## Checking theory consistency -/

-- "facts" contains those not yet added to the tableau. "used" maps row
-- indices of the tableau to facts. The guards of all the used facts are
-- known true at the current search node.
private structure LPState extends Theory where
  active : Bool := false
  tab : Tab := .empty
  used : Array Fact := #[]

private def theoryConflict (ctx : Dual.Context) (cone : Expr) (facts : Array Fact)
    (dual : Vec) : Why :=
  let items := dual.filterMap fun (i,j) => if j == 0 then none else some (facts[i]!, j)
  let deps := items.foldl (fun m (f,_) => m ||| f.deps) 0
  ⟨deps, none, fun h =>
    Dual.conflict ctx cone (items.map fun (f,j) => ⟨f.row, f.rel, j, f.proof h⟩)⟩

-- `.error none` signals simplex iteration limit.
private def enforce (ctx : Dual.Context) (yes : Nat) (s : LPState) :
    Except (Option Why) LPState := do
  -- Only pay for simplex when a strict inequality is active.
  unless s.active || s.facts.any (fun f => f.rel == .gt && Mask.sub f.deps yes) do
    return s
  let mut facts := []
  let mut tab := s.tab
  let mut used := s.used
  for f in s.facts do
    if Mask.sub f.deps yes then
      used := used.push f
      match tab.push? f.rel f.row with
      | none => throw none
      | some (.error dual) => throw (some (theoryConflict ctx s.cone used dual))
      | some (.ok tab') => tab := tab'
    else
      facts := f :: facts
  return { s with facts := facts.reverse, tab, used, active := true }

/-! ## SAT search state -/

private structure Frame where
  /-- Assigned true (respectively false). -/
  yes : Nat := 0
  no : Nat := 0
  /-- Implications since the last decision, newest first. -/
  trail : List (Lit × Why) := []
  lps : List LPState := []
  deriving Inhabited

private structure State extends Frame where
  clauses : Array Clause
  /-- Decision stack. -/
  parents : List Frame := []

private def decide (s : State) (i : Lit) : State :=
  { s with
    yes := s.yes ||| Mask.bit i
    no := s.no ||| Mask.bit (flipLit i)
    parents := s.toFrame :: s.parents
    trail := [] }

/-! ## Unit propagation -/

-- Also find a possible decision: among clauses violated by the model
-- assigning still-free atoms to false, pick one of highest priority,
-- and try setting one atom to true.
-- "deps" is the clause's forbidden conjunction. A pass over the clauses:
-- ignore if the conjunction is already ruled out (overlaps "no"); else
-- "todo" contains its unassigned literals. If these are all negative, the
-- default model would make them true.
private def sweep (neg : Nat) (clauses : Array Clause) (f : Frame) :
    Frame × Except Why (Option (Nat × Lit)) := Id.run do
  let mut yes := f.yes
  let mut no := f.no
  let mut trail := f.trail
  let mut best := none
  for c in clauses do
    if c.deps &&& no == 0 then
      let todo := Mask.diff c.deps yes
      if todo == 0 then return ({ f with yes, no, trail }, .error c.toWhy)
      if Mask.single todo then
        let i := flipLit todo.log2
        yes := yes ||| Mask.bit i
        no := no ||| todo
        trail := (i,c.toWhy) :: trail
      else if Mask.sub todo neg && best.all (c.priority < ·.1) then
        best := some (c.priority, flipLit todo.log2)
  return ({ f with yes, no, trail }, .ok best)

private partial def propagate (neg : Nat) (clauses : Array Clause) (f : Frame) :
    Frame × Except Why (Option Lit) :=
  match sweep neg clauses f with
  | (f', .error w) => (f', .error w)
  | (f', .ok best) =>
    if f'.yes != f.yes then propagate neg clauses f' else (f', .ok (best.map (·.2)))

/-! ## Conflict analysis -/

-- After learning an asserting clause, backjump as far as possible while
-- keeping all dependencies other than the pivot. The next round of
-- propagation will flip the pivot (or run into another conflict).
private def backjump (clauses : Array Clause) (keep : Nat)
    (f : Frame) (parents : List Frame) : State :=
  match parents with
  | [] => ⟨f, clauses, parents⟩
  | g :: rest =>
    if Mask.sub keep g.yes then backjump clauses keep g rest
    else ⟨f, clauses, parents⟩

-- Walk backwards through the trail, explaining a conflict in terms of
-- earlier assignments via resolution. Stop at the first UIP (or empty
-- clause at the root level of the search).
private partial def analyze (ty : Lit → Expr) (clauses : Array Clause)
    (parents : List Frame) (trail : List (Lit × Why)) (w : Why) : Except Expr State :=
  if w.deps == 0 then
    .error (w.conflict (fun _ => default))
  else
    let parent := parents.headD {}
    let here := Mask.diff w.deps parent.yes
    if here == 0 then
      -- Conflict only involves lower levels.
      analyze ty clauses parents.tail parent.trail w
    else if !parents.isEmpty && Mask.single here then
      let learned := w.curry ty (flipLit here.log2)
      .ok (backjump (clauses.push ⟨learned,0⟩) (w.deps - here) parent parents.tail)
    else
      match trail with
      | [] => .error (panic! "trop: invalid SAT trail")
      | (i,reason) :: trail =>
        let w := if w.deps &&& Mask.bit i == 0 then w else w.resolve ty i reason
        analyze ty clauses parents trail w

/-! ## Main loop -/

/-- Putative model of the abstraction (for diagnostics). -/
structure Model where
  /-- Literals assigned true (unassigned atoms not included). -/
  yes : Nat
  /-- One tableau per cone. -/
  tabs : List Tab

def solve (p : Problem) : CoreM (Except Model Expr) := do
  -- Bitmask of negative literals: 0b101010...10
  let neg := 2 * ((Mask.bit (2 * p.atoms.size) - 1) / 3)
  let mut s : State := { clauses := p.clauses, lps := p.groups.map (fun g => { g with }) }
  for _ in [:512] do
    checkSystem "trop"
    let (f, sat) := propagate neg s.clauses s.toFrame
    let conflict ← match sat with
      | .error w => pure w
      | .ok decision? =>
        match f.lps.mapM (enforce p.toContext f.yes) with
        | .error none => throwError "trop: simplex iteration limit"
        | .error (some w) => pure w
        | .ok lps =>
          let some i := decision?
            | return .error ⟨f.yes, lps.map (·.tab)⟩
          s := decide { s with toFrame := { f with lps } } i
          continue
    match analyze p.ty s.clauses s.parents f.trail conflict with
    | .error proof => return .ok proof
    | .ok s' => s := s'
  throwError "trop: reached search iteration limit; try splitting the problem"

end Search

/-! ## Builder API -/

structure Builder where
  atoms : Array Expr := #[]
  clauses : Array Clause := #[]
  /-- Keyed by gauge expression (`none` for fine cone). -/
  facts : Array (Option Expr × Fact) := #[]

abbrev Build := StateM Builder

def atom (prop : Expr) : Build Lit :=
  modifyGet fun b => (2 * b.atoms.size, { b with atoms := b.atoms.push prop })

private def addClause (w : Why) (priority : Nat := 0) : Build Unit :=
  modify fun b => { b with clauses := b.clauses.push ⟨w, priority⟩ }

/-- A proof under literal assumptions. -/
structure Source where
  deps : Nat
  proof : Evidence → Expr
  deriving Inhabited

def pureSrc (p : Expr) : Source := ⟨0, fun _ => p⟩

def assumeLit (i : Lit) : Source := ⟨Mask.bit i, fun h => h i⟩

namespace Source

variable (s : Source)

def map (f : Expr → Expr) : Source := ⟨s.deps, fun h => f (s.proof h)⟩

def mp (t : Source) : Source := ⟨s.deps ||| t.deps, fun h => mkApp (s.proof h) (t.proof h)⟩

def atLit (i : Lit) : Source := s.mp (assumeLit i)

def left : Source := s.map (.proj ``And 0 ·)
def right : Source := s.map (.proj ``And 1 ·)

def deny : Build Unit :=
  addClause ⟨s.deps, none, s.proof⟩

def give (i : Lit) : Build Unit :=
  let j := flipLit i
  let bit := Mask.bit j
  if s.deps &&& bit == 0 then
    addClause ⟨s.deps ||| bit, some i, s.proof⟩
  else
    addClause ⟨s.deps, none, fun h => refute i (s.proof h) (h j)⟩

def imp (i j : Lit) : Build Unit := (s.atLit i).give j

private def splitClause (x y : Expr) (ni nj : Lit) : Why :=
  ⟨s.deps ||| Mask.bit ni ||| Mask.bit nj, none, fun h =>
    mkApp6 (mkConst ``Or.elim) x y (mkConst ``False) (s.proof h) (h ni) (h nj)⟩

/-- Inputs positive literals. -/
def split (i j : Lit) (priority : Nat := 0) : Build Unit := do
  let (x,y) ← modifyGet fun b => ((b.atoms[i/2]!, b.atoms[j/2]!), b)
  addClause (s.splitClause x y (flipLit i) (flipLit j)) priority

/-- Dependencies should be positive literals. -/
def lp (rel : Rel) (row : Vec) (g : Option Expr := none) : Build Unit :=
  let fact : Fact := ⟨s.deps, rel, row, fun h _ => s.proof h⟩
  modify fun b => { b with facts := b.facts.push (g,fact) }

end Source

private def liftFact (k : GroundExpr) (c d : Expr) (e : Source) (f : Fact) : Fact :=
  let (rel, lemmaName) := match f.rel with
    | .ge => (Rel.ge, ``Dual.lift_ge)
    | .gt => (Rel.ge, ``Dual.lift_gt)
    | .eq => (Rel.eq, ``Dual.lift_eq)
  ⟨f.deps ||| e.deps, rel, f.row, fun h r =>
    mkApp5 (k.mkApp lemmaName) c d r (e.proof h) (f.proof h r)⟩

/-- Set up theory groups (one per gauge, then fine cone).
Edges prove inclusion of cones, under positive literal guards. -/
def Builder.finish (b : Builder) (ctx : Dual.Context) (gauges : List Expr)
    (edge : Expr → Expr → Option Source) : Problem :=
  let precise := ctx.mkApp ``fine
  let cone g := mkApp (ctx.mkApp ``coarse) g
  let facts := b.facts.toList
  let preciseGroup := ⟨precise, facts.filterMap fun (key, f) =>
    if key.isSome then none else some f⟩
  let coarseGroup g : Theory :=
    let d := cone g
    let edge0 := pureSrc (mkApp (ctx.mkApp ``fine_sub) g)
    let k := ctx.toGroundExpr
    ⟨d, facts.filterMap fun (key, f) =>
      match key with
      | none => some (liftFact k precise d edge0 f)
      | some g' =>
        if g' == g then some f
        else (edge g' g).map (liftFact k (cone g') d · f)⟩
  ⟨ctx, b.atoms, b.clauses, gauges.map coarseGroup ++ [preciseGroup]⟩

end OAI.MathematicalPhysics.NewtonianGravity.Trop
