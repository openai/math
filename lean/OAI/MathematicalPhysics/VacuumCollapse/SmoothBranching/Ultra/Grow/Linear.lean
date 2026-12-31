module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
public meta import Lean

/-!
# Linear backend for `ugrow`

Linear inequalities tagged with varying additive error budgets (think: after taking logs).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

set_option autoImplicit false

@[expose] public section

/-- A tolerance for additive errors, as an order on hyperreals compatible with addition. -/
structure Tolerance where
  /-- `le x y` means `x ≤ y` up to the error tolerance. -/
  le : Hy ℝ → Hy ℝ → Prop
  of_le {x y : Hy ℝ} : Ev (x ≤ y) → le x y
  trans {x y z : Hy ℝ} : le x y → le y z → le x z
  add {x y z w : Hy ℝ} : le x y → le z w → le (x + z) (y + w)

def Tolerance.exact : Tolerance where
  le x y := Ev (x ≤ y)
  of_le := id
  trans hx hy := by filter_upwards [hx, hy] with _ using le_trans
  add hx hy := by filter_upwards [hx, hy] with _ using add_le_add

namespace Tolerance

variable (b c : Tolerance) {x y z : Hy ℝ}

def Sub (b c : Tolerance) : Prop := ∀ ⦃x y : Hy ℝ⦄, b.le x y → c.le x y

lemma sub_self : Sub b b := fun _ _ => id
lemma sub_exact : Sub exact b := fun _ _ => b.of_le

lemma refl (x : Hy ℝ) : b.le x x := b.of_le (.of_forall le_rfl)

lemma of_not (h : ¬ c.le x y) : b.le y x :=
  b.of_le <| (ev_or.mp (show Ev (x ≤ y ∨ y ≤ x) from .of_forall (le_total _ _))).resolve_left (mt c.of_le h)

lemma add_cancel (h : b.le (x + z) (y + z)) : b.le x y := by
  simpa using b.add h (b.refl (-z))

lemma scale (h : b.le x y) (n : ℕ) : b.le (n * x) (n * y) := by
  induction n with
  | zero => simpa using b.refl 0
  | succ n ih => simpa [add_mul] using b.add ih h

lemma scale_cancel (n : ℕ) (h : b.le ((n.succ : ℕ) * x) ((n.succ : ℕ) * y)) : b.le x y := by
  by_contra h'
  have h : b.le (x + n*y) (y + n*y) := by
    refine b.trans (b.add (b.refl x) (b.scale (b.of_not b h') n)) ?_
    simpa [add_mul, add_comm] using h
  exact h' (b.add_cancel h)

end Tolerance

noncomputable section Cert

abbrev Seq := UIdx → ℝ

def nil : Seq := 0
def plus : Seq → Seq → Seq := (· + ·)
def mul (n : ℕ) (x : Seq) : Seq := fun i => n * x i
def Joins (x y z : Seq) : Prop := x + y = z
def Scales (n : ℕ) (x y : Seq) : Prop := mul n x = y
def Le (b : Tolerance) (x y : Seq) : Prop := b.le @x @y
lemma jL (x : Seq) : Joins nil x x := zero_add x
lemma jR (x : Seq) : Joins x nil x := add_zero x
lemma jHere (x y : Seq) : Joins x y (plus x y) := rfl
lemma jSwap (x y z : Seq) (h : Joins y x z) : Joins x y z := (add_comm _ _).trans h
lemma jLeaf (x : Seq) (m n : ℕ) : Joins (mul m x) (mul n x) (mul (m.add n) x) := by
  unfold Joins
  funext i
  exact (by simp [add_mul] : (m : ℝ) * x i + n * x i = ((m+n : ℕ) : ℝ) * x i)

lemma jNode (x a b c d y : Seq) : Joins a c x → Joins b d y →
    Joins (plus a b) (plus c d) (plus x y) := by
  rintro rfl rfl
  exact add_add_add_comm ..

lemma jLeft (a b c x : Seq) : Joins a c x → Joins (plus a b) c (plus x b) := by
  rintro rfl; exact add_right_comm ..

lemma jRight (a b c x : Seq) : Joins b c x → Joins (plus a b) c (plus a x) := by
  rintro rfl; exact add_assoc ..

lemma sNil (n : ℕ) : Scales n nil nil := funext fun _ => mul_zero _
lemma sVar (x : Seq) (n : ℕ) : Scales n x (mul n x) := rfl
lemma sZero (x : Seq) : Scales 0 x nil := by
  unfold Scales
  funext i
  simp [nil, mul]

lemma sMul (n m : ℕ) (x y : Seq) : Scales (n.mul m) x y → Scales n (mul m x) y := by
  rintro rfl
  unfold Scales
  funext i
  change (n : ℝ) * (m * x i) = ((n*m : ℕ) : ℝ) * x i
  simp [mul_assoc]

lemma sPlus (n : ℕ) (x y a b c : Seq) : Scales n x a → Scales n y b → Joins a b c →
    Scales n (plus x y) c := by
  rintro rfl rfl rfl
  exact funext fun _ => mul_add ..

lemma leNil (b : Tolerance) : Le b nil nil := b.refl _
lemma leScale (b c : Tolerance) (n : ℕ) (x y a d : Seq) : Scales n x a → Scales n y d →
    Tolerance.Sub c b → Le c x y → Le b a d := by
  rintro rfl rfl hc h; exact hc (c.scale h n)

lemma leScale' (b c : Tolerance) (n : ℕ) (x y a d : Seq) : Scales n x a → Scales n y d →
    ¬ Le c y x → Le b a d := by
  rintro rfl rfl h; exact b.scale (b.of_not c h) n

lemma lePlus (b : Tolerance) (x y x' y' a d : Seq) : Joins x x' a → Joins y y' d →
    Le b x y → Le b x' y' → Le b a d := by
  rintro rfl rfl h h'; exact b.add h h'

lemma finish (b : Tolerance) (n : ℕ) (x y a d l r s : Seq) :
    Scales n.succ x a → Scales n.succ y d → Joins a l s → Joins d r s →
    ¬ Le b y x → Le b l r → False := by
  rintro rfl rfl rfl h hnot hle
  apply hnot
  apply b.scale_cancel n
  apply b.add_cancel (z := @l)
  change Le b (mul n.succ y + l) (mul n.succ x + l)
  unfold Joins at h
  rw [← h]
  exact b.add (b.refl _) hle

end Cert

meta section

open Lean

-- Proof construction for positive linear combinations. We normalize sums of variables with
-- nonnegative integer coefficients as (compressed) tries, and prove the needed cancellations
-- as we merge the tries. The kernel performs only arithmetic on ℕ literals.

set_option genSizeOf false
set_option genInjectivity false

def call (n : Name) (args : Array Expr) : Expr := mkAppN (mkConst n) args
abbrev num := mkRawNatLit

inductive Trie where
  | nil
  | leaf (i n : Nat) (var : Expr)
  | node (i bit : Nat) (repr : Expr) (l r : Trie)
  deriving Inhabited

def Trie.e : Trie → Expr
  | .nil => mkConst ``Grow.nil
  | .leaf _ n x => call ``mul #[num n, x]
  | .node _ _ r .. => r

def Trie.bit : Trie → Nat
  | .node _ b .. => b
  | _ => 0

def Trie.index : Trie → Nat
  | .nil => 0
  | .leaf i .. | .node i .. => i

def Trie.mk (bit : Nat) (l r : Trie) : Trie :=
  .node l.index bit (call ``plus #[l.e, r.e]) l r

partial def mergeTrie (x y : Trie) : Trie × Expr := Id.run do
  if let .nil := x then return (y, call ``jL #[y.e])
  if let .nil := y then return (x, call ``jR #[x.e])
  let sep := if x.index == y.index then 0 else (x.index ^^^ y.index).log2 + 1
  if (sep ≤ y.bit && y.bit > x.bit) || (sep > x.bit && sep > y.bit && y.index < x.index) then
    let (z, p) := mergeTrie y x
    return (z, call ``jSwap #[x.e, y.e, z.e, p])
  if sep > x.bit then
    return (Trie.mk sep x y, call ``jHere #[x.e, y.e])
  if let .node _ bit _ a b := x then
    if let .node _ bit' _ c d := y then
      if bit == bit' then
        let (l, p) := mergeTrie a c
        let (r, q) := mergeTrie b d
        return (Trie.mk bit l r, call ``jNode #[l.e, a.e, b.e, c.e, d.e, r.e, p, q])
    if sep == bit then
      let (r, p) := mergeTrie b y
      return (Trie.mk bit a r, call ``jRight #[a.e, b.e, y.e, r.e, p])
    let (l, p) := mergeTrie a y
    return (Trie.mk bit l b, call ``jLeft #[a.e, b.e, y.e, l.e, p])
  if let .leaf i m a := x then
    if let .leaf _ n _ := y then
      return (.leaf i (m+n) a, call ``jLeaf #[a, num m, num n])
  return unreachable!

inductive Form where
  | var (i : Nat) (x : Expr)
  | zero
  | add (x y : Form)
  | times (n : Nat) (x : Form)
  deriving Inhabited

def Form.e : Form → Expr
  | .var _ x => x
  | .zero => mkConst ``nil
  | .add x y => call ``plus #[x.e, y.e]
  | .times n x => call ``mul #[num n, x.e]

def normalize (n : Nat) (f : Form) : Trie × Expr :=
  if n == 0 then (.nil, call ``sZero #[f.e])
  else match f with
  | .var i x => (.leaf i n x, call ``sVar #[x, num n])
  | .zero => (.nil, call ``sNil #[num n])
  | .add x y =>
    let (a, p) := normalize n x
    let (b, q) := normalize n y
    let (c, r) := mergeTrie a b
    (c, call ``sPlus #[num n, x.e, y.e, a.e, b.e, c.e, p, q, r])
  | .times m x =>
    let (a, p) := normalize (n*m) x
    (a, call ``sMul #[num n, num m, x.e, a.e, p])

structure Ineq where
  budget : Expr
  left : Form
  right : Form
  strict : Bool
  deriving Inhabited

structure Fact extends Ineq where
  proof : Expr
  deriving Inhabited

structure Cert where
  l : Trie
  r : Trie
  p : Expr
  deriving Inhabited

abbrev Compare := Expr → Expr → Option Expr

def single (cmp : Compare) (b : Expr) (f : Fact) (n : Nat) : Cert :=
  let (l, p) := normalize n f.left
  let (r, q) := normalize n f.right
  let args := #[b, f.budget, num n, f.left.e, f.right.e, l.e, r.e, p, q]
  let rule := if f.strict then call ``leScale' args
              else call ``leScale (args.push (cmp f.budget b).get!)
  ⟨l, r, mkApp rule f.proof⟩

def combine (b : Expr) (x y : Cert) : Cert :=
  let (l, p) := mergeTrie x.l y.l
  let (r, q) := mergeTrie x.r y.r
  ⟨l, r, call ``lePlus #[b, x.l.e, x.r.e, y.l.e, y.r.e, l.e, r.e, p, q, x.p, y.p]⟩

def closeConflict (c : Cert) (f : Fact) (n : Nat) : Expr :=
  let (l, p) := normalize n f.left
  let (r, q) := normalize n f.right
  let (s, u) := mergeTrie l c.l
  let (_, v) := mergeTrie r c.r
  call ``finish #[f.budget, num (n-1), f.left.e, f.right.e, l.e, r.e, c.l.e, c.r.e,
    s.e, p, q, u, v, f.proof, c.p]

-- Dual simplex tableau
-- For each budget B used in strict inequalities, we check feasibility of:
--   * every weak inequality tagged by a budget ≤ B,
--   * every strict inequality, made weak if not tagged by B.
-- In this ordinary LP, strict means gap ≥ 1. There is one slack variable per inequality
-- (required nonnegative); we pivot to make all of these nonnegative. We need not rely on
-- any completeness or termination result for soundness.

abbrev Vec := List (Nat × Int) -- increasing, nonzero

def cons (i : Nat) (c : Int) (xs : Vec) : Vec := if c == 0 then xs else (i, c) :: xs

def insertCoeff (i : Nat) (c : Int) (xs : Vec) : Vec :=
  match xs with
  | [] => cons i c []
  | (j, d) :: tl =>
    if i < j then cons i c xs
    else if i == j then cons i (c+d) tl
    else (j, d) :: insertCoeff i c tl

def Vec.scale (xs : Vec) (c : Int) : Vec := -- c ≠ 0
  if c == 1 then xs else xs.map fun (i, x) => (i, c*x)

partial def Vec.lin (xs ys : Vec) (c d : Int) : Vec :=
  match xs, ys with
  | [], _ => ys.scale d
  | _, [] => xs.scale c
  | (i, x) :: xt, (j, y) :: yt =>
    if i < j then (i, c*x) :: Vec.lin xt ys c d
    else if j < i then (j, d*y) :: Vec.lin xs yt c d
    else cons i (c*x + d*y) (Vec.lin xt yt c d)

def Vec.coeff (xs : Vec) (i : Nat) : Int :=
  match xs with
  | [] => 0
  | (j, d) :: tl => if i > j then Vec.coeff tl i else if i == j then d else 0

def Form.collect (c : Int) (xs : Vec) : Form → Vec
  | .zero => xs
  | .add x y => y.collect c (x.collect c xs)
  | .times n x => x.collect (c*n) xs
  | .var i _ => insertCoeff i c xs

structure Row where
  den : Int
  offset : Int
  vec : Vec -- offset + vec · vars = 0; basic variable coeff -den
  deriving Inhabited

def Row.shrink (r : Row) : Row := Id.run do
  let mut g := r.den.natAbs
  if g == 1 then return r
  g := g.gcd r.offset.natAbs
  for (_, c) in r.vec do
    g := g.gcd c.natAbs
    if g == 1 then return r
  return ⟨r.den.tdiv g, r.offset.tdiv g, r.vec.map fun (i, c) => (i, c.tdiv g)⟩

def Row.elim (r : Row) (i : Nat) (pivot : Row) : Row :=
  let d := r.vec.coeff i
  if d == 0 then r else
  let c := pivot.den
  Row.shrink ⟨c*r.den, c*r.offset + d*pivot.offset, r.vec.lin pivot.vec c d⟩

def Row.pivot (r : Row) (c : Int) : Row :=
  if c < 0 then { r with den := -c } else ⟨c, -r.offset, r.vec.scale (-1)⟩

structure LP where
  n : Nat
  b : Expr
  facts : Array Fact
  rows : Array (Option Row)
  deriving Inhabited

def LP.empty (n : Nat) (b : Expr) : LP := ⟨n, b, #[], .replicate n none⟩
def LP.strict (lp : LP) (f : Fact) : Bool := f.strict && f.budget == lp.b

def LP.add (lp : LP) (cmp : Compare) (f : Fact) : LP := Id.run do
  unless f.strict || (cmp f.budget lp.b).isSome do return lp
  let xs := f.right.collect 1 (f.left.collect (-1) [])
  let mut row : Row := ⟨1, if lp.strict f then -1 else 0, xs ++ [(lp.rows.size, -1)]⟩
  for (i, _) in xs do
    if let some pivot := lp.rows[i]! then row := row.elim i pivot
  return { lp with facts := lp.facts.push f, rows := lp.rows.push (some row) }

def LP.violation (lp : LP) : Option (Nat × Row) := Id.run do
  for h : i in [lp.n:lp.rows.size] do
    if let some r := lp.rows[i] then
      if r.offset < 0 then return some (i, r)
  return none

partial def foldCert (b : Expr) (cs : Array Cert) (lo hi : Nat) : Cert :=
  if lo+1 >= hi then cs[lo]!
  else
    let mid := (lo+hi)/2
    combine b (foldCert b cs lo mid) (foldCert b cs mid hi)

def LP.conflict (lp : LP) (cmp : Compare) (r : Row) : Expr := Id.run do
  -- Here `r` is a combination witnessing 0 > 0: it has only slacks, all coefficients negative,
  -- including a strict one tagged `lp.b` because of the negative offset.
  let mut target : Option (Fact × Nat) := none
  let mut certs := #[]
  for (i, c) in r.vec do
    let f := lp.facts[i - lp.n]!
    if target.isNone && lp.strict f then
      target := some (f, c.natAbs)
    else certs := certs.push (single cmp lp.b f c.natAbs)
  let cert := if certs.isEmpty then ⟨.nil, .nil, call ``leNil #[lp.b]⟩ else
    foldCert lp.b certs 0 certs.size
  let (f, n) := target.get!
  return closeConflict cert f n

partial def LP.solve (lp : LP) (cmp : Compare) : CoreM (Except Expr LP) := do
  let some (i, r) := lp.violation | return .ok lp
  let some (j, c) := r.vec.find? (fun (j, c) => j < lp.n || c > 0)
    | return .error (lp.conflict cmp r)
  checkSystem "ugrow LP"
  let pivot := r.pivot c
  let rows := (((lp.rows.set! i none).map (·.map (·.elim j pivot))).set! j (some pivot))
  LP.solve { lp with rows } cmp

structure System where
  n : Nat
  facts : Array Fact := #[]
  lps : Array LP := #[]
  pending : Nat := 0 -- solved prefix
  deriving Inhabited

def System.add (s : System) (f : Fact) : System := { s with facts := s.facts.push f }
def System.solve (s : System) (cmp : Compare) : CoreM (Except Expr System) := do
  if s.pending == s.facts.size then return .ok s
  let add := fun (lp : LP) (start : Nat) => s.facts.foldl (·.add cmp ·) lp start
  let mut lps := #[]
  for lp in s.lps do
    match ← (add lp s.pending).solve cmp with
    | .error e => return .error e
    | .ok lp => lps := lps.push lp
  for f in s.facts[s.pending:] do
    if f.strict && !(lps.any (·.b == f.budget)) then
      match ← (add (.empty s.n f.budget) 0).solve cmp with
      | .error e => return .error e
      | .ok lp => lps := lps.push lp
  return .ok { s with lps, pending := s.facts.size }

end

lemma cases (p q : Prop) (h : p ∨ q) : (p → False) → (q → False) → False := h.elim

meta section

open Lean

-- Positive forward-rule engine. Input proofs of formulas built from ∧, ∨ and
-- implications from atoms. Conclusions `Le ..` and `¬ Le ..` interact via LP.
-- No completeness aimed at. We backtrack on ∨ (delaying the low-priority ones);
-- backjump over splits that did not contribute to a conflict.

structure Rule where
  type : Expr
  proof : Expr
  priority : Nat := 0
  deriving Inhabited

structure Game where
  proved : PersistentHashMap Expr Expr := {}
  watch : PersistentHashMap Expr (List Rule) := {}
  vars : PersistentHashMap Expr Nat := {}
  numVars : Nat := 0
  pending : Array Rule := #[]
  idx : Nat := 0
  chosen : PersistentHashSet Expr := {}
  split : List Rule := []
  sys : System
  deriving Inhabited

partial def Game.form (s : Game) (e : Expr) : Form × Game := Id.run do
  if e.isConstOf ``nil then return (.zero, s)
  if e.isAppOfArity ``plus 2 then
    let (x, s) := s.form e.appFn!.appArg!
    let (y, s) := s.form e.appArg!
    return (.add x y, s)
  if e.isAppOfArity ``mul 2 then
    if let some n := e.appFn!.appArg!.rawNatLit? then
      let (x, s) := s.form e.appArg!
      return (.times n x, s)
  if let some i := s.vars.find? e then return (.var i e, s)
  return (.var s.numVars e, { s with vars := s.vars.insert e s.numVars, numVars := s.numVars+1 })

def Rule.mp (r : Rule) (p : Expr) : Rule := ⟨r.type.bindingBody!, mkApp r.proof p, r.priority⟩

def Game.add (s : Game) (r : Rule) : Game := { s with pending := s.pending.push r }

partial def Game.fire (s : Game) (r : Rule) : Except Expr Game := do
  let t := r.type
  if t.isForall then
    let k := t.bindingDomain!
    if let some p := s.proved.find? k then s.fire (r.mp p)
    else return { s with watch := s.watch.insert k (r :: s.watch.findD k []) }
  else if t.isAppOfArity ``And 2 then
    let s ← s.fire ⟨t.appFn!.appArg!, .proj ``And 0 r.proof, r.priority⟩
    s.fire ⟨t.appArg!, .proj ``And 1 r.proof, r.priority⟩
  else if t.isAppOfArity ``Or 2 then
    return { s with split := r :: s.split }
  else do
    if t.isConstOf ``False then throw r.proof
    if s.proved.contains t then return s
    let pending := (s.watch.findD t []).foldl (fun ps k => ps.push (k.mp r.proof)) s.pending
    let s := { s with pending, proved := s.proved.insert t r.proof }
    let neg := t.isAppOfArity ``Not 1
    let a := if neg then t.appArg! else t
    if a.isAppOfArity ``Le 3 then
      let (x, s) := s.form a.appFn!.appArg!
      let (y, s) := s.form a.appArg!
      let (x, y) := if neg then (y, x) else (x, y)
      let b := a.appFn!.appFn!.appArg!
      return { s with sys := s.sys.add ⟨⟨b, x, y, neg⟩, r.proof⟩ }
    return s

partial def Game.met (s : Game) (e : Expr) : Bool :=
  if e.isAppOfArity ``Or 2 then s.met e.appFn!.appArg! || s.met e.appArg!
  else if e.isAppOfArity ``And 2 then s.met e.appFn!.appArg! && s.met e.appArg!
  else s.proved.contains e

-- Case splits producing conflicts using both branches get higher priority in
-- subsequent search. This can for example help to process sums outside-in.

structure Stats where
  fuel : Nat := 300
  score : PersistentHashMap Expr Nat := {}

def Game.pick? (s : Game) (st : Stats) : Option Rule := Id.run do
  let mut best := none
  let mut score := 0
  for r in s.split do
    let k := st.score.findD r.type 0
    if let some b := best then
      if score > k || (score == k && b.priority ≤ r.priority) then continue
    unless s.chosen.contains r.type || s.met r.type do
      best := some r
      score := k
  return best

partial def Game.close (s : Game) : Except Expr Game := do
  if h : s.idx < s.pending.size then
    let r := s.pending[s.idx]
    Game.close (← Game.fire { s with idx := s.idx+1 } r)
  else return { s with idx := 0, pending := #[] }

partial def Game.run (s : Game) (cmp : Compare) : StateRefT Stats CoreM Expr := do
  checkSystem "ugrow search"
  withIncRecDepth do
    match s.close with
    | .error p => return p
    | .ok s =>
      let sys := if s.numVars ≤ s.sys.n then s.sys else
        { n := s.numVars*3/2+4, facts := s.sys.facts }
      match ← sys.solve cmp with
      | .error p => return p
      | .ok sys =>
        let s := { s with sys }
        let some r := s.pick? (← get)
          | throwError "ugrow didn't find a contradiction"
        let k+1 := (← get).fuel | throwError "ugrow: too many splits; try breaking it up"
        modify ({ · with fuel := k })
        let s := { s with chosen := s.chosen.insert r.type }
        let a := r.type.appFn!.appArg!
        let b := r.type.appArg!
        let x := mkFVar (← mkFreshFVarId)
        let p := (← (s.add ⟨a, x, r.priority⟩).run cmp).abstract #[x]
        unless p.hasLooseBVars do return p
        let q := (← (s.add ⟨b, x, r.priority⟩).run cmp).abstract #[x]
        unless q.hasLooseBVars do return q
        modify fun st => { st with score := st.score.insert r.type (st.score.findD r.type 0 + 1) }
        return call ``cases #[a, b, r.proof, mkLambda `h .default a p, mkLambda `h .default b q]

def solve (cmp : Compare) (rules : Array Rule) : CoreM Expr :=
  (Game.run { sys := { n := 0 }, pending := rules } cmp).run' {}

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
