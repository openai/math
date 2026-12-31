module

public import OAI.Analysis.Langlands.Growth.World
public meta import OAI.Analysis.Langlands.Growth.Strength

/-!
# Proof reconstruction for the growth tactic

The internal proof DAG records derived inequalities (proof nodes). In the end
we have an impossible positive linear combination of derived inequalities
(a conflict).

Carry out the linear combinations directly, normalizing the sums via
merge trees. Reuse derived inequalities via have-bindings, with scopes
determined by dependency on branch hypotheses.

### Internal types
-/

namespace OAI.Analysis.Langlands.Growth

public meta section

open Lean

/-- Applications of combinators to a `World` instance. -/
structure Kit where
  u : Level
  w : Expr
  deriving Inhabited

def Kit.app (k : Kit) (n : Name) (xs : Array Expr := #[]) : Expr :=
  mkAppN (mkApp (mkConst n [k.u]) k.w) xs

def Kit.zero (k : Kit) : Expr := k.app ``World.zro

def Kit.add (k : Kit) (x y : Expr) : Expr := k.app ``World.plus #[x, y]

def Kit.scale (k : Kit) (n : Nat) (x : Expr) : Expr :=
  k.app ``World.scale #[mkRawNatLit n, x]

def Strength.expr : Strength → Expr
  | .loose => mkConst ``Strength.loose
  | .faint => mkConst ``Strength.faint
  | .sep => mkConst ``Strength.sep
  | .weak => mkConst ``Strength.weak
  | .strict => mkConst ``Strength.strict
  | .gap => mkConst ``Strength.gap

inductive Term where
  | zero
  | atom (index : Nat)
  | add (x y : Term)
  | scale (n : Nat) (x : Term)
  deriving BEq, Inhabited

structure Form where
  lhs : Term
  rhs : Term
  deriving BEq, Inhabited

structure Row where
  s : Strength
  lhs : Term
  rhs : Term
  deriving Inhabited

def Row.flip (r : Row) : Row := ⟨r.s.flip, r.rhs, r.lhs⟩

/-- Bound on the sign of the linear form `rhs - lhs`. -/
structure Bound where
  var : Nat
  /-- Lower bound, as opposed to upper. -/
  lower : Bool
  s : Strength
  deriving BEq, Inhabited

def Bound.flip (b : Bound) : Bound := ⟨b.var, !b.lower, b.s.flip⟩

/-- Guarded lemma. `guards` are jointly inconsistent. For proof generation, the last
one is distinguished: the proof function derives its negation given proofs of the
others. (Must accept open expressions as arguments.) -/
structure Rule (α : Type) where
  guards : Array α
  proof : Array Expr → Expr
  /-- Search priority (smaller first). -/
  prio : Nat := 0
  tag : Name := .anonymous

instance {α : Type} : Inhabited (Rule α) := ⟨⟨#[], default, 0, .anonymous⟩⟩

structure Problem extends Kit where
  atoms : Array Expr
  /-- Variable table; initial segment `0 ≤ atom` in order. -/
  forms : Array Form
  rules : Array (Rule Bound)
  deriving Inhabited

def Problem.term (p : Problem) : Term → Expr
  | .zero => p.zero
  | .atom i => p.atoms[i]!
  | .add x y => p.add (p.term x) (p.term y)
  | .scale n x => p.scale n (p.term x)

def Problem.row (p : Problem) (b : Bound) : Row :=
  let f := p.forms[b.var]!
  if b.lower then ⟨b.s, f.lhs, f.rhs⟩ else ⟨b.s, f.rhs, f.lhs⟩

def Problem.typeOf (p : Problem) (b : Bound) : Expr :=
  let r := p.row b
  p.app ``World.Cmp #[r.s.expr, p.term r.lhs, p.term r.rhs]

/-! ### Recording a proof -/

/-- A bound with justification (proof node number). -/
structure Claim where
  bound : Bound
  reason : Nat
  deriving Inhabited

/-- Linear conflict: claims with positive integer multipliers. After multiplying and
adding, terms match on the two sides and the resulting strength implies strict. -/
abbrev Conflict := Array (Nat × Claim)

inductive Justification where
  /-- Branch local hypothesis. -/
  | hyp
  | refl
  | path (a b : Claim)
  /-- Given all the guards except at position `i`, negate guard `i`.
  Stronger claims may be used. `args` omits that position. -/
  | rule (r i : Nat) (args : Array Claim)
  /-- Derive the negation of the hypothesis at `id`. -/
  | contra (id : Nat) (conflict : Conflict)
  deriving Inhabited

structure ProofNode where
  bound : Bound
  just : Justification
  /-- Hypothesis dependencies (bit set). -/
  deps : Nat
  deriving Inhabited

def conflictDeps (nodes : Array ProofNode) (c : Conflict) : Nat :=
  c.foldl (fun d e => d ||| nodes[e.2.reason]!.deps) 0

end

/-!
### Certifying linear combinations

Equality of two differently presented but balanced sums of terms with
natural number coefficients. Normalize by merging compressed tries on atom IDs.
-/

public section

namespace World

variable (w : World)

lemma nrefl (x : w.K) : x = x := rfl

lemma normPlus (x y a b c : w.K) :
    x = a → y = b → w.plus a b = c → w.plus x y = c := by
  rintro rfl rfl h
  exact h

lemma normScale (n : ℕ) (x a c : w.K) :
    x = a → w.scale n a = c → w.scale n x = c := by
  rintro rfl h
  exact h

lemma pZero (a : w.K) : w.plus a w.zro = a := add_zero _
lemma zeroP (a : w.K) : w.plus w.zro a = a := zero_add _
lemma swapP (a b : w.K) : w.plus a b = w.plus b a := add_comm _ _

lemma mergePL (x y b c : w.K) (h : w.plus x b = c) :
    w.plus (w.plus x y) b = w.plus c y := by rw [← h]; exact add_right_comm ..

lemma mergePR (x y b c : w.K) (h : w.plus y b = c) :
    w.plus (w.plus x y) b = w.plus x c := by rw [← h]; exact add_assoc ..

lemma mergeLP (a x y c : w.K) (h : w.plus a x = c) :
    w.plus a (w.plus x y) = w.plus c y := by rw [← h]; exact (add_assoc ..).symm

lemma mergeRP (a x y c : w.K) (h : w.plus a y = c) :
    w.plus a (w.plus x y) = w.plus x c := by rw [← h]; exact add_left_comm ..

lemma mergePP (x y a b z c : w.K) (h : w.plus x a = z) (g : w.plus y b = c) :
    w.plus (w.plus x y) (w.plus a b) = w.plus z c := by
  rw [← h, ← g]
  exact add_add_add_comm ..

lemma mergeCoeff (x : w.K) (n m : ℕ) :
    w.plus (w.scale n x) (w.scale m x) = w.scale (n + m) x := (add_nsmul ..).symm

lemma mergeCoeffOne (x : w.K) (n : ℕ) :
    w.plus (w.scale n x) x = w.scale (n + 1) x := (succ_nsmul ..).symm

lemma mergeOneCoeff (x : w.K) (n : ℕ) :
    w.plus x (w.scale n x) = w.scale (n + 1) x := (succ_nsmul' ..).symm

lemma mergeTwo (x : w.K) : w.plus x x = w.scale 2 x := (two_nsmul x).symm

lemma sZero (n : ℕ) : w.scale n w.zro = w.zro := smul_zero _
lemma zeroS (x : w.K) : w.scale 0 x = w.zro := zero_nsmul _
lemma oneS (x : w.K) : w.scale 1 x = x := one_nsmul _

lemma scaleCoeff (x : w.K) (n m : ℕ) :
    w.scale n (w.scale m x) = w.scale (n * m) x := (mul_smul ..).symm

lemma scaleP (n : ℕ) (x y a b : w.K) (h : w.scale n x = a) (g : w.scale n y = b) :
    w.scale n (w.plus x y) = w.plus a b := by rw [← h, ← g]; exact smul_add ..

end World

meta section

open Lean

namespace Balance

/-- A branch of height `h` is formed by joining two nonempty trees,
sharing all but the low `h` bits and splitting at bit `h - 1`. -/
private inductive Tree where
  | nil
  | leaf (key n : Nat)
  | node (height key : Nat) (l r : Tree) (val : Expr)
  deriving Inhabited

private def Tree.key : Tree → Nat
  | .nil => 0
  | .leaf k _ | .node _ k .. => k

private def Tree.height : Tree → Nat
  | .node h .. => h
  | _ => 0

variable (p : Problem)

private def val : Tree → Expr
  | .nil => p.zero
  | .leaf k n =>
    let x := p.atoms[k]!
    if n == 1 then x else p.scale n x
  | .node _ _ _ _ e => e

private def join (h : Nat) (l r : Tree) : Tree :=
  .node h l.key l r (p.add (val p l) (val p r))

private def refl (e : Expr) : Expr := p.app ``World.nrefl #[e]

private def leafPair (k n m : Nat) : Tree × Expr :=
  (.leaf k (n + m), pf)
where
  pf :=
    let x := p.atoms[k]!
    if n == 1 then
      if m == 1 then p.app ``World.mergeTwo #[x]
      else p.app ``World.mergeOneCoeff #[x, mkRawNatLit m]
    else
      if m == 1 then p.app ``World.mergeCoeffOne #[x, mkRawNatLit n]
      else p.app ``World.mergeCoeff #[x, mkRawNatLit n, mkRawNatLit m]

private partial def merge (a b : Tree) : Tree × Expr := Id.run do
  let v := val p
  if let .nil := a then return (b, p.app ``World.zeroP #[v b])
  if let .nil := b then return (a, p.app ``World.pZero #[v a])
  if a.key != b.key then
    let h := (a.key ^^^ b.key).log2 + 1
    if h > max a.height b.height then
      if a.key < b.key then
        let t := join p h a b
        return (t, refl p (v t))
      return (join p h b a, p.app ``World.swapP #[v a, v b])
  if a.height > b.height then
    let .node h _ x y _ := a | unreachable!
    if b.key.testBit (h - 1) then
      let (z, g) := merge y b
      return (join p h x z, p.app ``World.mergePR #[v x, v y, v b, v z, g])
    else
      let (z, g) := merge x b
      return (join p h z y, p.app ``World.mergePL #[v x, v y, v b, v z, g])
  if a.height < b.height then
    let .node h _ x y _ := b | unreachable!
    if a.key.testBit (h - 1) then
      let (z, g) := merge a y
      return (join p h x z, p.app ``World.mergeRP #[v a, v x, v y, v z, g])
    else
      let (z, g) := merge a x
      return (join p h z y, p.app ``World.mergeLP #[v a, v x, v y, v z, g])
  match a, b with
  | .leaf k n, .leaf _ m =>
    return leafPair p k n m
  | .node h _ x y _, .node _ _ u w _ =>
    let (z, g) := merge x u
    let (t, f) := merge y w
    return (join p h z t, p.app ``World.mergePP #[v x, v y, v u, v w, v z, v t, g, f])
  | _, _ => unreachable!

private def scaleMany (n : Nat) (e : Expr) (a : Tree) : Tree × Expr :=
  match a with
  | .nil => (.nil, p.app ``World.sZero #[e])
  | .leaf k m =>
    let t := Tree.leaf k (n * m)
    (t, if m == 1 then refl p (val p t) else
        p.app ``World.scaleCoeff #[p.atoms[k]!, e, mkRawNatLit m])
  | .node h _ x y _ =>
    let (u, g) := scaleMany n e x
    let (v, f) := scaleMany n e y
    (join p h u v, p.app ``World.scaleP #[e, val p x, val p y, val p u, val p v, g, f])

private def scale (n : Nat) (a : Tree) : Tree × Expr :=
  if n == 0 then (.nil, p.app ``World.zeroS #[val p a])
  else if n == 1 then (a, p.app ``World.oneS #[val p a])
  else scaleMany p n (mkRawNatLit n) a

private def normalize : Term → Expr × Tree × Expr
  | .zero => (p.zero, .nil, refl p p.zero)
  | .atom k =>
    let x := p.atoms[k]!
    (x, .leaf k 1, refl p x)
  | .add u v =>
    let (x, a, g) := normalize u
    let (y, b, f) := normalize v
    let (c, h) := merge p a b
    let pf :=
      if x == val p a && y == val p b then h
      else p.app ``World.normPlus #[x, y, val p a, val p b, val p c, g, f, h]
    (p.add x y, c, pf)
  | .scale n u =>
    let (x, a, g) := normalize u
    let (c, h) := scale p n a
    let pf :=
      if x == val p a then h
      else p.app ``World.normScale #[mkRawNatLit n, x, val p a, val p c, g, h]
    (p.scale n x, c, pf)

/-- Given proof of strict inequality of balanced terms, derive false. -/
def contradiction (lhs rhs : Term) (h : Expr) : Expr :=
  if lhs == rhs then
    let x := p.term lhs
    p.app ``World.cmp_false #[x, x, x, h, refl p x, refl p x]
  else
    let (x, a, g) := normalize p lhs
    let (y, _, f) := normalize p rhs
    p.app ``World.cmp_false #[x, y, val p a, h, g, f]

end Balance
end

end

/-!
### Proof reconstruction

* Conflicts: positive linear combination; fast path for paths of comparisons.
* Assemble proof DAG; let-bind reused nodes to share even under binders.
-/

meta section

open Lean

namespace Replay

variable (p : Problem)

def weaken (r : Row) (t : Strength) (pf : Expr) : Expr :=
  if r.s == t then pf else
  p.app ``World.weaken #[r.s.expr, t.expr, p.term r.lhs, p.term r.rhs, reflTrue, pf]
where
  reflTrue := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

structure Edge extends Row where
  pf : Expr
  deriving Inhabited

def trans (f g : Edge) : Edge where
  s := f.s.combine g.s
  lhs := f.lhs
  rhs := g.rhs
  pf := p.app ``World.cmp_trans
    #[f.s.expr, g.s.expr, p.term f.lhs, p.term f.rhs, p.term g.rhs, f.pf, g.pf]

def scale (n : Nat) (f : Edge) : Edge :=
  if n == 1 then f else {
    s := f.s
    lhs := .scale n f.lhs
    rhs := .scale n f.rhs
    pf := p.app ``World.cmp_scale
      #[f.s.expr, mkRawNatLit (n - 1), p.term f.lhs, p.term f.rhs, f.pf]
  }

def add (f g : Edge) : Edge where
  s := f.s.combine g.s
  lhs := .add f.lhs g.lhs
  rhs := .add f.rhs g.rhs
  pf := p.app ``World.cmp_plus
    #[f.s.expr, g.s.expr, p.term f.lhs, p.term f.rhs, p.term g.lhs, p.term g.rhs, f.pf, g.pf]

def collapseStep (edges : Array (Nat × Edge)) : Array (Nat × Edge) := Id.run do
  let mut out := #[]
  let mut used := Array.replicate edges.size false
  for i in [:edges.size] do
    unless used[i]! do
      let (n, f) := edges[i]!
      let mut e := f
      for j in [i + 1:edges.size] do
        unless used[j]! do
          let (m, g) := edges[j]!
          if n == m then
            if f.rhs == g.lhs then
              e := trans p f g
              used := used.set! j true
              break
            if f.lhs == g.rhs then
              e := trans p g f
              used := used.set! j true
              break
      out := out.push (n, e)
  return out

def collapse (edges : Array (Nat × Edge)) : Array (Nat × Edge) := Id.run do
  let mut es := edges
  for _ in [1:edges.size] do
    let ts := collapseStep p es
    if ts.size == es.size then break
    es := ts
  return es

partial def weightedSum (edges : Array (Nat × Edge)) (i j : Nat) : Edge :=
  if j ≤ i + 1 then scale p edges[i]!.1 edges[i]!.2 else
  let k := (i + j) / 2
  add p (weightedSum edges i k) (weightedSum edges k j)

def conflict (proofs : Array Expr) (c : Conflict) : Expr :=
  let edges := collapse p <| c.map fun (n, b) =>
    (n, { toRow := p.row b.bound, pf := proofs[b.reason]! })
  let e := weightedSum p edges 0 edges.size
  Balance.contradiction p e.lhs e.rhs (weaken p e.toRow .strict e.pf)

def negate (b : Bound) (body : Expr) : Expr :=
  let lam := mkLambda `h .default (p.typeOf b) body
  let r := p.row b.flip
  p.app ``World.contrap #[r.s.expr, p.term r.lhs, p.term r.rhs, lam]

def clash (b : Bound) (h g : Expr) : Expr :=
  let r := p.row b
  p.app ``World.conflict #[r.s.expr, p.term r.lhs, p.term r.rhs, h, g]

def rule (proofs : Array Expr) (r : Rule Bound) (i : Nat) (args : Array Claim) : Expr :=
  let gs := r.guards.mapIdx fun j b =>
    if i == j then mkBVar 0 else
      let a := args[if i < j then j - 1 else j]!
      weaken p (p.row a.bound) b.s proofs[a.reason]!
  let h := r.proof gs.pop
  if i + 1 == gs.size then h else
    negate p r.guards[i]! (clash p r.guards.back! gs.back! h)

/-! Build the final proof bottom up; maintain a let scope per branch hypothesis.
An assumption must be discharged at most once; dependencies of each node to the
right of a discharge may not mention that assumption. -/

def refCounts (nodes : Array ProofNode) (finalProof : Conflict) : Array Nat := Id.run do
  let mut ns := countConflict (Array.replicate nodes.size 0) finalProof
  for i in [:nodes.size] do
    let i := nodes.size - i - 1
    if ns[i]! != 0 then
      match nodes[i]!.just with
      | .hyp | .refl => pure ()
      | .path a b =>
        ns := ns.modify a.reason (·+1)
        ns := ns.modify b.reason (·+1)
      | .rule _ _ args =>
        for a in args do ns := ns.modify a.reason (·+1)
      | .contra j c =>
        ns := ns.modify j (·+1)
        ns := countConflict ns c
  return ns
where
  countConflict (ns : Array Nat) (c : Conflict) : Array Nat :=
    c.foldl (fun ns e => ns.modify e.2.reason (·+1)) ns

structure Lets where
  vars : Array Expr := #[]
  binds : Array (Expr × Expr) := #[]
  deriving Inhabited

def Lets.push (l : Lets) (fvar type value : Expr) : Lets :=
  { vars := l.vars.push fvar, binds := l.binds.push (type, value) }

def Lets.close (l : Lets) (body : Expr) : Expr := Id.run do
  if l.vars.isEmpty then return body
  let mut e := body.abstract l.vars
  for i in [:l.binds.size] do
    let j := l.binds.size - i - 1
    let (ty, val) := l.binds[j]!
    e := mkHave `h ty (val.abstractRange j l.vars) e
  return e

/-- Reconstruct a proof of false. -/
public def replay (nodes : Array ProofNode) (finalProof : Conflict) : CoreM Expr := do
  let counts := refCounts nodes finalProof
  let mut proofs := Array.emptyWithCapacity nodes.size
  let mut lets := Array.replicate (nodes.size + 1) ({} : Lets)
  for i in [:nodes.size] do
    let n := counts[i]!
    if n == 0 then
      proofs := proofs.push default
      continue
    Core.checkSystem "growth"
    let node := nodes[i]!
    let rhs ← match node.just with
      | .hyp =>
        proofs := proofs.push (mkFVar (← mkFreshFVarId))
        continue
      | .refl =>
        let x := p.term (p.row node.bound).lhs
        pure (p.app ``World.cmp_eq #[x, x, p.app ``World.nrefl #[x]])
      | .path a b =>
        let x := { toRow := p.row a.bound, pf := proofs[a.reason]! : Edge }
        let y := { toRow := p.row b.bound, pf := proofs[b.reason]! : Edge }
        pure (trans p x y).pf
      | .rule r k args =>
        pure (rule p proofs p.rules[r]! k args)
      | .contra j c =>
        let body := lets[j]!.close (conflict p proofs c)
        pure (negate p nodes[j]!.bound (body.abstract #[proofs[j]!]))
    if n > 1 then
      let v := mkFVar (← mkFreshFVarId)
      let scope := if node.deps == 0 then nodes.size else node.deps.log2
      lets := lets.modify scope (·.push v (p.typeOf node.bound) rhs)
      proofs := proofs.push v
    else
      proofs := proofs.push rhs
  return lets.back!.close (conflict p proofs finalProof)

end Replay
end
end OAI.Analysis.Langlands.Growth
