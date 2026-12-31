module

public import OAI.MathematicalPhysics.NewtonianGravity.Est.RingCert.Ring
public import OAI.MathematicalPhysics.NewtonianGravity.LP
public meta import OAI.MathematicalPhysics.NewtonianGravity.Est.Solver.EstSolver
public meta import OAI.MathematicalPhysics.NewtonianGravity.Est.Ring

/-!
# Certificates for `est`

Translate the solver's infeasibility certificate into a proof term. We associate
a real expression and a sign proof to each step used; polynomial identities
(typically one final identity: the strictly positive expression we got is zero)
are justified using the ring normalizer.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Est

open LP

namespace Witness

@[expose] public section

def holds : Rel → ℝ → Prop
  | .ge, x => 0 ≤ x
  | .gt, x => 0 < x
  | .eq, x => x = 0

@[expose] meta def addR : Rel → Rel → Rel
  | .eq, s => s
  | .ge, .gt => .gt
  | .ge, _ => .ge
  | .gt, _ => .gt

@[expose] meta def mulR : Rel → Rel → Rel
  | .eq, _ | _, .eq => .eq
  | .gt, .gt => .gt
  | _, _ => .ge

lemma nn (r : Rel) (x : ℝ) (h : holds r x) : 0 ≤ x := by
  cases r with
  | eq => exact (show x = 0 from h).ge
  | ge => exact h
  | gt => exact (show 0 < x from h).le

lemma add (r s : Rel) (x y : ℝ) (h : holds r x) (g : holds s y) :
    holds (addR r s) (x + y) := by
  cases r with
  | eq => rw [show x = 0 from h, zero_add]; exact g
  | gt => exact add_pos_of_pos_of_nonneg h (nn s y g)

  | ge =>
    have h₀ := add_nonneg (show 0 ≤ x from h) (nn s y g)
    cases s with
    | gt => exact add_pos_of_nonneg_of_pos h g
    | _ => exact h₀

lemma mul (r s : Rel) (x y : ℝ) (h : holds r x) (g : holds s y) :
    holds (mulR r s) (x * y) := by
  have p := mul_nonneg (nn r x h) (nn s y g)
  cases r <;> cases s
  all_goals first | exact p | exact mul_pos h g |
    exact mul_eq_zero.mpr (.inl h) | exact mul_eq_zero.mpr (.inr g)

lemma times (x y : ℝ) (h : x = 0) : x * y = 0 := mul_eq_zero.mpr (.inl h)

lemma sq (x : ℝ) : 0 ≤ x * x := mul_self_nonneg x

lemma antisymm (x y : ℝ) (h : 0 ≤ x) (g : 0 ≤ y) (e : x = -y) : x = 0 :=
  le_antisymm (e.le.trans (neg_nonpos.mpr g)) h

lemma leaf (x : ℝ) (h : 0 < x) (e : x = 0) : False := (ne_of_gt h) e

lemma fork (p q : Prop) (h : p ∨ q) (l : p → False) (r : q → False) : False := h.elim l r

end

end Witness

public lemma witness_zero : (0 : ℝ) = 0 := rfl

namespace Emit

open Solver Lean Meta

meta section

public structure Claim where
  r : Rel
  x : RN
deriving Inhabited

public structure Signed extends Claim where
  /-- Proof of holds r x. -/
  pf : Expr
deriving Inhabited

public structure Clause where
  left : Claim
  right : Claim
  /-- Proof of the disjunction. -/
  pf : Expr
deriving Inhabited

public structure Input where
  /-- Representatives for the atom indices in RN. -/
  atoms : Array Expr := #[]
  units : Array Signed := #[]
  clauses : Array Clause := #[]
  factors : Array (RN × RN) := #[]
  extras : Array Clause := #[]

-- RN to an unsigned solver direction. Return also the nonzero signed scale q
-- s.t. q*x = the resulting polynomial.
private def primitive (x : RN) : Except String (Poly × Rat) := do
  let terms := x.monomials
  if terms.isEmpty then return ([], 1)
  let d := terms.foldl (fun n (q, _) => n.lcm q.den) 1
  let p ← terms.mapM fun (q, m) => do
    if m.foldl (fun n (_, k) => n + k) 0 > 100000000 then throw "total degree too high"
    return (Mono.ofList m, q.num * Int.ofNat (d / q.den))
  let g : Int := p.foldl (fun n (_, k) => n.gcd k.natAbs) (0 : Nat)
  let g := if p.head!.2 < 0 then -g else g
  return (p.map (fun (m, k) => (m, k / g)), d / (g : Rat))

private def Claim.compare (a : Claim) : Except String Comparison := do
  let (p, q) ← primitive a.x
  return (p, ⟨a.r, decide (q < 0)⟩)

public def problem (i : Input) : Except String Problem := do
  return {
    vars := i.atoms.size
    units := ← i.units.mapM fun a => a.toClaim.compare
    clauses := ← i.clauses.mapM fun c => return (← c.left.compare, ← c.right.compare)
    factors := ← i.factors.mapM fun (x, y) => return ((← primitive x).1, (← primitive y).1)
    extras := ← i.extras.mapM fun c => return (← c.left.compare, ← c.right.compare)
  }

private def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

private def rExpr : Rel → Expr
  | .eq => mkConst ``Rel.eq
  | .gt => mkConst ``Rel.gt
  | .ge => mkConst ``Rel.ge

private def Claim.prop (a : Claim) : Expr :=
  app ``Witness.holds #[rExpr a.r, a.x.raw]

namespace Signed

private def of (r : Rel) (x : RN) (pf : Expr) : Signed := ⟨⟨r, x⟩, pf⟩

private def weaker (a : Signed) : Signed := of .ge a.x
  (app ``Witness.nn #[rExpr a.r, a.x.raw, a.pf])

private def zero : Signed := of .eq RN.zero (mkConst ``witness_zero)

private def add (a b : Signed) : Signed :=
  of (Witness.addR a.r b.r) (a.x.add b.x)
    (app ``Witness.add #[rExpr a.r, rExpr b.r, a.x.raw, b.x.raw, a.pf, b.pf])

private def mul (a b : Signed) : Signed :=
  of (Witness.mulR a.r b.r) (a.x.mul b.x)
    (app ``Witness.mul #[rExpr a.r, rExpr b.r, a.x.raw, b.x.raw, a.pf, b.pf])

private def times (a : Signed) (b : RN) : Signed :=
  of .eq (a.x.mul b)
    (app ``Witness.times #[a.x.raw, b.raw, a.pf])

private def sq (a : RN) : Signed :=
  of .ge (a.mul a)
    (app ``Witness.sq #[a.raw])

private def antisymm (a b : Signed) : MetaM Signed := do
  let x := b.x.neg
  if !a.x.same x then throwError "bad antisymmetry"
  return of .eq a.x
    (app ``Witness.antisymm #[a.x.raw, b.x.raw, a.pf, b.pf, a.x.eq x])

private def scale (a : Signed) (q : Rat) : Signed :=
  if q == 1 then a
  else if a.r == .eq then a.times (RN.rat q)
  else (of .gt (RN.rat q) (RN.rat_pos q)).mul a

private def normalize (a : Signed) : Signed :=
  let q := ((primitive a.x).toOption.getD default).2
  a.scale (if q < 0 then -q else q)

private def contradiction (a : Signed) : MetaM Expr := do
  if !a.x.same RN.zero then throwError "bad certificate"
  return app ``Witness.leaf #[a.x.raw, a.pf, a.x.eq RN.zero]

end Signed

private partial def sum (xs : Array Signed) (lo hi : Nat) : Signed :=
  if lo == hi then .zero
  else if hi == lo + 1 then xs[lo]!
  else
    let mid := (lo + hi) / 2
    (sum xs lo mid).add (sum xs mid hi)

-- A fresh polynomial in an inference (e.g., under a square). Use its NF for an expression.
private def polynomial (i : Input) (p : Poly) : RN :=
  let x := p.foldr (fun (m, k) acc =>
    acc.add (m.toList.foldl (fun r (j, n) =>
      ((RN.atom j i.atoms[j]!).pow n).mul r) (RN.rat k))) RN.zero
  ⟨x.nf.e, x.nf, app ``RingCert.refl #[x.nf.e]⟩

private abbrev Cache := Std.HashMap Nat Signed

-- Throughout, use sign proofs on arbitrary RN representatives (e.g. products),
-- deferring ring normalization. A step with polynomial p and orientation ±
-- realizes an expression with polynomial ±p.
--
-- Memoize to preserve proof sharing. Emit inside a tree traversal: a step is only
-- requested with its dependent hypotheses in scope.
private partial def emit (i : Input) (steps : Array Step)
    (hyps : List (Nat × Signed)) (k : Nat) : StateT Cache MetaM Signed := do
  if let some a := (← get)[k]? then return a
  let v := steps[k]!
  let a ← match v.rule with
    | .unit n => pure i.units[n]!.normalize
    | .hyp label => pure ((hyps.lookup label).getD default).normalize
    | .mul u v => pure ((← go u).mul (← go v))
    | .sq p => pure (.sq (polynomial i p))
    | .times u p => pure ((← go u).times (polynomial i p))
    | .antisymm u v => (← go u).antisymm (← go v)
    | .combo cs =>
      let xs ← cs.toArray.mapM fun (q, u) => return (← go u).scale q
      let a := sum xs 0 xs.size
      pure (if a.r != v.fact.2.rel then a.weaker else a)
  modify (·.insert k a)
  return a
where go k := emit i steps hyps k

private partial def loop (i : Input) (steps : Array Step) (hyps : List (Nat × Signed))
    (tree : Tree) : StateT Cache MetaM Expr := do
  match tree with
  | .leaf k => (← emit i steps hyps k).contradiction
  | .fork label s l r =>
    let c := if s < i.clauses.size then i.clauses[s]! else i.extras[s - i.clauses.size]!
    let arm (h : Claim) (t : Tree) := withLocalDeclD `h h.prop fun pf => do
      let e ← loop i steps ((label, ⟨h, pf⟩) :: hyps) t
      mkLambdaFVars #[pf] e
    return app ``Witness.fork
      #[c.left.prop, c.right.prop, c.pf, ← arm c.left l, ← arm c.right r]

public def proof (i : Input) (cert : Cert) : MetaM Expr :=
  (loop i cert.steps [] cert.tree).run' {}

end

end Emit

end OAI.MathematicalPhysics.NewtonianGravity.Est
