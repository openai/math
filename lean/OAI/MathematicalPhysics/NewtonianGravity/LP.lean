module

public import Lean.Data.PersistentHashMap

/-!
# Incremental linear feasibility for tactics

Simplex (homogeneous linear constraints with unrestricted variables), persistent,
with Farkas certificates. Untrusted proof search.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.LP

public inductive Rel
  | eq | ge | gt
  deriving Inhabited, DecidableEq, Repr

/-- Sparse coefficients: variable-index/value pairs. -/
public abbrev Vec := List (Nat × Int)

-- Internal variable numbers: even for original variables, odd for slacks.
-- We write row equations d x = c + v y, with d > 0, x the basic variable
-- and y the nonbasic variables. Nonbasic values are zero.

private def cons (i : Nat) (x : Int) (xs : Vec) : Vec :=
  if x == 0 then xs else (i, x) :: xs

private def mul (m : Int) (xs : Vec) : Vec :=
  if m == 1 then xs else xs.map fun (i, x) => (i, m * x)

private partial def merge (m n : Int) (xs ys : Vec) (acc : Vec := []) : Vec :=
  match xs, ys with
  | [], _ => acc.reverseAux (mul n ys)
  | _, [] => acc.reverseAux (mul m xs)
  | (i, x) :: xs', (j, y) :: ys' =>
    if i == j then merge m n xs' ys' (cons i (m * x + n * y) acc)
    else if i < j then merge m n xs' ys ((i, m * x) :: acc)
    else merge m n xs ys' ((j, n * y) :: acc)

private partial def coeff (i : Nat) : Vec → Int
  | [] => 0
  | (j, x) :: xs => if i == j then x else if i < j then 0 else coeff i xs

public structure Row where
  c : Int
  v : Vec
  d : Int := 1
  deriving Inhabited

private def norm (r : Row) : Row := Id.run do
  if r.d == 1 then return r
  let mut g := Int.gcd r.c r.d
  for (_, x) in r.v do
    if g == 1 then return r
    g := Nat.gcd g x.natAbs
  if g == 1 then return r
  return ⟨r.c / g, r.v.map (fun (i, x) => (i, x / g)), r.d / g⟩

private def lin (m n : Int) (r s : Row) (d : Int) : Row :=
  norm ⟨m * r.c + n * s.c, merge m n r.v s.v, d⟩

private def add (r s : Row) : Row :=
  lin s.d r.d r s (r.d * s.d)

public structure Cell where
  row : Option Row := none
  /-- bitset over-approximating the basic variables using me -/
  uses : Nat := 0
  fixed : Bool := false
  deriving Inhabited

private def bit (i : Nat) : Nat := 1 <<< i
private def clear (m i : Nat) : Nat := m - (m &&& bit i)

/-- Feasibility tableau; start with `Tab.empty`. -/
public structure Tab where
  size : Nat := 0
  data : Lean.PersistentHashMap Nat Cell := {}
  bad : Nat := 0
  deriving Inhabited

public def Tab.empty : Tab := {}

private def Tab.get (t : Tab) (i : Nat) : Cell :=
  t.data.findD i {}

/-- Value in the current feasible point. -/
public def Tab.eval (t : Tab) (x : Nat) : Rat :=
  match (t.get (2 * x)).row with
  | none => 0
  | some r => (r.c : Rat) / r.d

private def free (i : Nat) : Bool := i % 2 == 0

private def Tab.put (t : Tab) (i : Nat) (a : Cell) : Tab :=
  let bad := if free i then t.bad else
    if a.row.any (fun r => if a.fixed then r.c != 0 else r.c < 0) then t.bad ||| bit i
    else clear t.bad i
  { t with bad, data := t.data.insert i a }

private def Tab.mark (t : Tab) (r : Row) (mask : Nat) : Tab :=
  { t with data := r.v.foldl (fun d (j, _) =>
      let a := d.findD j {}
      d.insert j { a with uses := a.uses ||| mask }) t.data }

private partial def sumRows (a : Array Row) (i j : Nat) : Row :=
  if j ≤ i + 1 then a[i]!
  else let k := (i + j) / 2; add (sumRows a i k) (sumRows a k j)

-- Introduce slack s = expression - delta, replacing strict by ≥1.
-- This is lossless by homogeneity; retaining the same scaling while
-- adding constraints lets us warm-start.
private def init (t : Tab) (rel : Rel) (v : Vec) : Tab := Id.run do
  let mut terms : Array Row := #[⟨if rel == .gt then -1 else 0, [], 1⟩]
  for (i, x) in v do
    if x == 0 then continue
    let j := 2 * i
    match (t.get j).row with
    | none => terms := terms.push ⟨0, [(j, x)], 1⟩
    | some r =>
      terms := terms.push (if x == 1 then r else norm ⟨x * r.c, mul x r.v, r.d⟩)
  -- balanced merging
  let r := sumRows terms 0 terms.size
  let s := 2 * t.size + 1
  let u := t.put s { row := some r, fixed := rel == .eq }
  return { u.mark r (bit s) with size := t.size + 1 }

private partial def elim (p : Row) (j : Nat) (t : Tab) (mask : Nat) : Tab :=
  if mask == 0 then t
  else
    let k := mask.log2
    let a := t.get k
    let t :=
      if let some r := a.row then
        let y := coeff j r.v
        if y == 0 then t
        else
          let r := lin p.d y r p (r.d * p.d)
          t.put k { a with row := some r }
      else t
    elim p j t (mask - bit k)

private def pivot (t : Tab) (i : Nat) (r : Row) (j : Nat) (x : Int) : Tab :=
  let a := t.get j
  let s := if x < 0 then 1 else -1
  let p : Row := ⟨s * r.c, merge s s r.v [(i, -r.d)], x.natAbs⟩
  let u := { p with v := merge 1 1 p.v [(j, p.d)] }
  let mask := clear (clear a.uses i) j
  let t := t.put i { fixed := (t.get i).fixed }
  let t := t.put j { fixed := a.fixed, row := some u }
  let t := t.mark u (mask ||| bit j)
  elim p j t mask

-- Pick entering by Bland order: originals precede slacks,
-- high indices first (only slacks can leave). Initially allow
-- a heuristic.
private def entering (t : Tab) (r : Row) (bland : Bool) : Option (Nat × Int) := Id.run do
  let up := decide (r.c < 0)
  let mut best := 0
  let mut res := none
  for (j, x) in r.v do
    let priority := (if free j then 2 else 0) +
      (if bland || x.natAbs == 1 then 1 else 0)
    if priority >= best && (free j || ((decide (x > 0) == up) && !(t.get j).fixed)) then
      best := priority
      res := some (j, x)
  return res

-- If the leaving row can't be satisfied because all movable coefficients
-- are non-helpful, then no original variables occur. It reads (after possibly
-- negating) ∑ cᵢ slackᵢ = negative. The coefficients are a certificate
-- as slackᵢ = inputᵢ - gtᵢ.
private def conflict (i : Nat) (r : Row) : Vec :=
  let s := if r.c < 0 then 1 else -1
  (i / 2, s * r.d) :: r.v.map fun (j, x) => (j / 2, -(s * x))

private partial def loop (t : Tab) (n : Nat) (limit : Option Nat) : Option (Nat × Except Vec Tab) :=
  if t.bad == 0 then some (n, .ok t)
  else if limit == some n then none
  else
    let i := t.bad.log2
    let r := (t.get i).row.getD default
    match entering t r (n > 32) with
    | none => some (n, .error (conflict i r))
    | some (j, x) => loop (pivot t i r j x) (n + 1) limit

/--
Add one constraint. Interpret `rel = ge` as `∑ coef[i]*x[i] ≥ 0`, etc.
Entries may be unordered and duplicates (added). On infeasibility,
the exception contains coefficients indexed by push order (0-based)
giving a positive combination (nonnegative coefficients on inequalities,
positive on some strict comparison, signed on equalities) summing to zero.

Only use with small indices (bitsets).
-/
public def Tab.push (t : Tab) (rel : Rel) (coef : Vec) : Except Vec Tab :=
  ((loop (init t rel coef) 0 none).getD (0, .ok default)).2

/-- As `Tab.push` with a limit on simplex iterations. Also return pivot count. -/
public def Tab.pushCounting (t : Tab) (rel : Rel) (coef : Vec) (limit : Nat) :
    Option (Nat × Except Vec Tab) :=
  loop (init t rel coef) 0 (some limit)

/-- As `Tab.push` with a limit on simplex iterations. -/
public def Tab.push? (t : Tab) (rel : Rel) (coef : Vec) (limit := 512) :
    Option (Except Vec Tab) :=
  (t.pushCounting rel coef limit).map Prod.snd

end OAI.MathematicalPhysics.NewtonianGravity.LP
