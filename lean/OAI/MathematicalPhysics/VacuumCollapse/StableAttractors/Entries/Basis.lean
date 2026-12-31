module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Basis
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import Mathlib.Data.Sym.Sym2

/-!
# Polynomial proof engine for Entries

Sparse Horner DAGs with rational coefficients. Proof construction and
lexicographic polynomial reduction/completion.
Unlike in the Price tactic we want fast expansion and cancellation in
systems with potentially **many** terms but a lot of sharing. Rather than
maintaining sparse linear forms over monomials, work with memoized Horner
forms. We do share the rational coefficient proof primitives with Price.

Two parts:
* Kernel primitives for arithmetic on these forms and for certifying evaluation
  (including some fast paths: small finite sums, sparse addition/multiplication).
* Meta implementation of the polynomial arithmetic and reduction, with proofs.

All internal to the tactic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries

set_option autoImplicit false

/-! ## Polynomial proof primitives

Operations are graphs (e.g. `Add a b c` means that `a + b` evaluates to `c`).
Polynomials in the kernel are represented *directly* by reals — the canonical
Horner shape invariant is only needed in the tactic code.
-/

@[expose] public section
noncomputable section
namespace K

section
open Price.K (Co)

def z : ℝ := Co.val ⟨0, 0, 0⟩
def u : ℝ := Co.val ⟨1, 0, 0⟩

@[simp] theorem z_val : z = 0 := Price.K.Co.val_zero
@[simp] theorem u_val : u = 1 := Price.K.Co.val_one

def node (x a b : ℝ) := x * a + b

def Add (a b c : ℝ) : Prop := a + b = c
def Mul (a b c : ℝ) : Prop := a * b = c

variable (x a b c d r s t : ℝ)

theorem Add.unitR : Add x z x := by simp [Add]
theorem Add.unitL : Add z x x := by simp [Add]
theorem Add.num (e f g : Co) (h : e.addOK f g = true) : Add e.val f.val g.val :=
  e.add f g h

theorem Add.left (h : Add b c d) : Add (node x a b) c (node x a d) := by
  unfold Add node at *
  rw [add_assoc, h]

theorem Add.right (h : Add c b d) : Add c (node x a b) (node x a d) := by
  unfold Add node at *
  rw [add_left_comm, h]

theorem Add.merge (h : Add a c r) (k : Add b d s) :
    Add (node x a b) (node x c d) (node x r s) := by
  unfold Add node at *
  rw [add_add_add_comm, ← mul_add, h, k]

theorem Add.cancel (h : Add a c z) (k : Add b d s) :
    Add (node x a b) (node x c d) s := by
  simpa [node] using Add.merge x a b c d z s h k

theorem Mul.unitR : Mul x u x := by simp [Mul]
theorem Mul.unitL : Mul u x x := by simp [Mul]
theorem Mul.zeroR : Mul x z z := by simp [Mul]
theorem Mul.zeroL : Mul z x z := by simp [Mul]

theorem Mul.num (e f g : Co) (h : e.mulOK f g = true) : Mul e.val f.val g.val :=
  e.mul f g h

theorem Mul.left (h : Mul a c r) (k : Mul b c s) :
    Mul (node x a b) c (node x r s) := by
  unfold Mul node at *
  rw [add_mul, mul_assoc, h, k]

theorem Mul.right (h : Mul c a r) (k : Mul c b s) :
    Mul c (node x a b) (node x r s) := by
  unfold Mul node at *
  rw [mul_add, mul_left_comm, h, k]

theorem Mul.merge (h : Mul a c r) (k : Mul b c s) (l : Add (node x r z) s t) :
    Mul (node x a b) c t := by
  unfold Mul Add node at *
  rw [add_mul, mul_assoc, h, k]
  simpa using l

theorem Mul.trans (h : Mul a b c) (k : c = d) : Mul a b d := Eq.trans h k

/-! Reduction: a Row says the leading term `x * p` can be replaced by `r`.
We also store the whole polynomial as a zero equality. -/

theorem redZero : node x z b = b := by simp [node]

theorem redNode (h : a = c) (k : b = d) (l : node x c d = s) : node x a b = s := by
  cases h; cases k; exact l

-- u' = p * c,  u' + d = a

theorem redStep (x p r : ℝ) (hrow : Mul x p r)
    (c u' d a : ℝ) (hm : Mul p c u') (ha : Add u' d a)
    (s : ℝ) (hr : Mul r c s)
    (b e t : ℝ) (hd : node x d b = e) (ht : Add s e t) :
    node x a b = t := by
  unfold Add Mul node at *
  rw [← ha, mul_add, ← hm, ← mul_assoc, hrow, hr, add_assoc, hd, ht]

theorem reduceEq (h : a = z) (k : a = b) : b = z := Eq.trans (Eq.symm k) h

theorem mulEq (h : a = z) (k : Mul a b c) : c = z := by
  unfold Mul at *
  rw [← k, h, z_val, zero_mul]

theorem subEq (h : a = z) (k : b = z) (l : Add b c a) : c = z := by
  unfold Add at *
  rw [h, k, z_val, zero_add] at l
  simpa using l

-- node mono = full (a) + rhs (r)

theorem rowEq (x p a r : ℝ) (h : a = z) (k : Add a r (node x p z)) : Mul x p r := by
  unfold Add Mul node at *
  rw [h, z_val, zero_add, add_zero] at k
  exact k.symm

theorem impossible (h : u = z) : False := by simp at h

/-! Inversion on polynomials -/

def recip (p : ℝ) := p⁻¹
def Inverse (a b : ℝ) : Prop := a⁻¹ = b

theorem Inverse.zero : Inverse z z := by simp [Inverse]
theorem Inverse.rat (h : Mul a b u) : Inverse a b :=
  inv_eq_of_mul_eq_one_right (Eq.trans h u_val)

theorem Inverse.atom : Inverse x (node (recip x) u z) := by simp [Inverse, recip, node]
theorem Inverse.atom2 : Inverse (node (recip x) u z) x := by simp [Inverse, recip, node]

theorem Inverse.mul (h : Mul a b c) (ha : Inverse a r) (hb : Inverse b s)
    (k : Mul r s t) : Inverse c t := by
  unfold Inverse Mul at *
  rw [← h, mul_inv, ha, hb, k]

end

/-! ## Lemmas used by the Entries evaluator -/

namespace Eval

variable (x y a b c : ℝ)

theorem atom : x = node x u z := by simp [node]
theorem zero : 0 = z := z_val.symm
theorem one : 1 = u := u_val.symm

theorem castNat (n : Nat) : (n : ℝ) = Price.K.Co.val ⟨n, 0, 0⟩ := by simp [Price.K.Co.val]

theorem eq (hx : x = a) (hy : y = a) : x = y := Eq.trans hx (Eq.symm hy)

theorem plus (hx : x = a) (hy : y = b) (h : Add a b c) : x + y = c := by
  cases hx; cases hy; exact h

theorem plusL (hx : x = a) (hy : y = z) : x + y = a :=
  plus x y a z a hx hy (Add.unitR _)

theorem plusR (hx : x = z) (hy : y = a) : x + y = a :=
  plus x y z a a hx hy (Add.unitL _)

theorem minus (hx : x = a) (hy : y = b) (h : Add b c a) : x - y = c := by
  cases hx; cases hy
  exact sub_eq_iff_eq_add'.mpr (Eq.symm h)

theorem neg (hx : x = a) (h : Add a b z) : -x = b := by
  cases hx; exact neg_eq_of_add_eq_zero_right (Eq.trans h z_val)

theorem times (hx : x = a) (hy : y = b) (h : Mul a b c) : x * y = c := by
  cases hx; cases hy; exact h

-- Argument order optimizes sparse proofs.

theorem zeroL (x : ℝ) (h : x = z) (y : ℝ) : x * y = z := by simp [h]
theorem zeroR (y : ℝ) (h : y = z) (x : ℝ) : x * y = z := by simp [h]

theorem inv (hx : x = a) (h : Inverse a b) : x⁻¹ = b := by cases hx; exact h

theorem div (h : x * y⁻¹ = a) : x / y = a := Eq.trans (div_eq_mul_inv x y) h

theorem powZero : x ^ 0 = u := by simp

theorem powOne (hx : x = a) : x ^ 1 = a := by rw [pow_one]; exact hx

theorem powEven (n : Nat) (hx : x ^ n = a) (h : Mul a a b) : x ^ (n + n) = b := by
  rw [pow_add]
  exact times _ _ _ _ _ hx hx h

theorem powSucc (n : Nat) (hx : x = a) (hn : x ^ n = b) (h : Mul a b c) :
    x ^ (n + 1) = c := by
  rw [pow_succ']
  exact times _ _ _ _ _ hx hn h

theorem fromEq (e : x = y) (hx : x = a) (hy : y = b) (h : Add b c a) : c = z := by
  unfold Add at *
  rw [← hy, ← hx, e] at h
  simpa using h

end Eval

theorem nzDiff (x y : ℝ) (h : x ≠ y) : (x - y) * (x - y)⁻¹ = 1 :=
  mul_inv_cancel₀ (sub_ne_zero.mpr h)

/-! Concrete sums. Index representation small, defeq at each element. -/

def ix (n i : Nat) (h : Nat.ble (i + 1) n = true) : Fin n :=
  ⟨i, Nat.ble_eq.mp h⟩

theorem sum4 (f : Fin 4 → ℝ) (a : ℝ)
    (h : f 0 + f 1 + (f 2 + f 3) = a) :
    Finset.univ.sum f = a := by rw [Fin.sum_univ_four, add_assoc]; exact h

theorem sum3 (f : Fin 3 → ℝ) (a : ℝ)
    (h : f 0 + f 1 + f 2 = a) :
    Finset.univ.sum f = a := by rw [Fin.sum_univ_three]; exact h

theorem sum2 (f : Fin 2 → ℝ) (a : ℝ) (h : f 0 + f 1 = a) :
    Finset.univ.sum f = a := by rw [Fin.sum_univ_two]; exact h

theorem sum0 (f : Fin 0 → ℝ) : Finset.univ.sum f = 0 := by simp
theorem sumSucc (n : Nat) (f : Fin (n + 1) → ℝ) :
    Finset.univ.sum f = f 0 + ∑ i, f (Fin.succ i) := Fin.sum_univ_succ _
theorem sumBool (f : Bool → ℝ) : Finset.univ.sum f = f true + f false := Fintype.sum_bool _

theorem sumApp (ι A B : Type) [AddCommMonoid B] (s : Finset ι) (f : ι → A → B) (a : A) :
    s.sum f a = ∑ i ∈ s, f i a := Finset.sum_apply _ _ _

/-! Forall, decidability. -/

theorem all4 (P : Fin 4 → Prop) (h : P 0) (i : P 1) (j : P 2) (k : P 3) :
    ∀ t, P t := by simpa [Fin.forall_fin_succ] using And.intro h ⟨i, j, k⟩

theorem all3 (P : Fin 3 → Prop) (h : P 0) (i : P 1) (j : P 2) :
    ∀ t, P t := by simpa [Fin.forall_fin_succ] using And.intro h ⟨i, j⟩

theorem all2 (P : Fin 2 → Prop) (h : P 0) (i : P 1) : ∀ t, P t :=
  Fin.forall_fin_two.mpr ⟨h, i⟩

theorem allBool (P : Bool → Prop) (h : P false) (k : P true) : ∀ t, P t :=
  Bool.forall_bool.mpr ⟨h, k⟩

theorem allSym (A : Type) (P : Sym2 A → Prop) (h : ∀ i j, P s(i, j)) : ∀ t, P t :=
  fun t => Sym2.inductionOn t h

theorem symUse (A : Type) (P : Sym2 A → Prop) (h : ∀ x, P x) :
    ∀ i j, P s(i, j) := fun _ _ => h _

theorem swapSym (A : Type) (f : Sym2 A → ℝ) (i j : A) :
    f s(i, j) = f s(j, i) := congrArg f Sym2.eq_swap

-- Generic large Fin enumeration via prefix

def Below (n : Nat) (P : Fin n → Prop) (m : Nat) : Prop :=
  ∀ i, i.val < m → P i

theorem below0 (n : Nat) (P : Fin n → Prop) : Below n P 0 := by simp [Below]

theorem belowSucc (n : Nat) (P : Fin n → Prop) (i : Nat) (h : Nat.ble (i + 1) n = true)
    (prev : Below n P i) (p : P (ix n i h)) : Below n P (i + 1) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h' | h'
  · exact prev j h'
  · exact (show j = ix n i h from Fin.ext h').symm ▸ p

theorem allFin (n : Nat) (P : Fin n → Prop) (h : Below n P n) : ∀ t, P t :=
  fun t => h _ t.isLt

theorem impPos (P : Prop) (Q : P → Prop) (h : P) (k : Q h) : ∀ p, Q p :=
  fun _ => k

theorem impNeg (P : Prop) (Q : P → Prop) (h : ¬P) : ∀ p, Q p :=
  fun p => False.elim (h p)

theorem funextEq (A : Type) (B : A → Type) (f g : ∀ i, B i) (h : ∀ i, f i = g i) :
    f = g := funext h

theorem appEq (A : Type) (B : A → Type) (f g : ∀ i, B i) (h : f = g) : ∀ i, f i = g i :=
  congrFun h

theorem pos (P : Prop) (d : Decidable P) (h : true = @decide P d) : P :=
  of_decide_eq_true h.symm

theorem neg (P : Prop) (d : Decidable P) (h : false = @decide P d) : ¬P :=
  of_decide_eq_false h.symm

end K
end
end

/-! ## Polynomial engine -/

public meta section

open Lean Meta Std

structure Var where
  rank : Int
  e : Expr
  deriving Inhabited

/-- Normal form. Variables interned by `fresh`, coefficients canonical.
Invariant on `node x a b` (meaning `x * a + b`): a is nonzero and has variables
of rank ≤ x.rank; b has variables of rank < x.rank.
The last constructor argument keeps the represented Lean expression
available in O(1). Nodes interned by `node`. -/
inductive Poly where
  | num (q : Rat) (e : Expr)
  | node (x : Var) (a b : Poly) (e : Expr)
  deriving Inhabited

def Poly.e : Poly → Expr
  | .num _ e => e
  | .node _ _ _ e => e

instance : BEq Poly := ⟨fun a b => a.e == b.e⟩
instance : Hashable Poly := ⟨fun a => hash a.e⟩

def z : Poly := .num 0 (mkConst ``K.z)
def u : Poly := .num 1 (mkConst ``K.u)

def Poly.isZero : Poly → Bool
  | .num q _ => q == 0
  | _ => false

/-- A normal form and accompanying proof:
* `K.Add` or `K.Mul` for the result of addition or multiplication; similarly
  `K.Inverse` for the result of inversion
* equality for e.g. reduction or scalar evaluation
* in each case, the expressions in the predicate are raw reals,
  typically `p.e` for a `Poly` p. -/
structure Cert where
  p : Poly
  pf : Expr
  deriving Inhabited

def Cert.e (c : Cert) := c.p.e

def refl (a : Poly) : Cert :=
  ⟨a, mkApp2 (mkConst ``Eq.refl [.one]) Price.realE a.e⟩

structure Row where
  /-- Leading monomial is `x * tail`. -/
  x : Var
  rest : List Var
  tail : Poly
  rhs : Poly
  /-- `K.Mul x tail rhs`; `rhs` has only strictly smaller monomials. -/
  pf : Expr
  /-- Monic equation (`full.p = z`). -/
  full : Cert
  deriving Inhabited

abbrev Cache (α β : Type) [BEq α] [Hashable α] := IO.Ref (HashMap α β)

@[inline] def Cache.memo {α β : Type} [BEq α] [Hashable α]
    {m : Type → Type} [Monad m] [MonadLiftT (ST IO.RealWorld) m]
    (r : Cache α β) (k : α) (miss : Unit → m β) : m β := do
  if let some v := (← r.get)[k]? then return v
  let v ← miss ()
  r.modify (·.insert k v)
  return v

structure System where
  rows : Array Row := #[]
  byVar : HashMap Int (List Row) := {}
  impossible? : Option Expr := none

-- Private to a single tactic run (as is `EState` in the evaluator).

structure State where
  vars : Cache Expr Var
  /-- During facts/ideal building: earlier variable = higher priority to eliminate.
  During goals: newer = higher, so adding a term is cheap. -/
  inGoal : Bool := false
  nums : Cache Rat Poly
  nodes : Cache (Int × Poly × Poly) Poly
  adds : Cache (Poly × Poly) Cert
  muls : Cache (Poly × Poly) Cert
  invs : Cache Poly Cert
  quots : Cache (Poly × Poly) Poly
  system : IO.Ref System
  red : Cache Poly Cert -- invalidated each time we add an equation

def State.new : BaseIO State := do
  let nums := ((∅ : HashMap ..).insert 0 z).insert 1 u
  return {
    vars := ← IO.mkRef {}, nums := ← IO.mkRef nums, nodes := ← IO.mkRef {}
    adds := ← IO.mkRef {}, muls := ← IO.mkRef {}, invs := ← IO.mkRef {}
    quots := ← IO.mkRef {}, system := ← IO.mkRef {}, red := ← IO.mkRef {}
  }

abbrev M := ReaderT State MetaM

def fresh (e : Expr) : M Var := do
  let s ← read
  s.vars.memo e fun _ => do
    let n : Int := (← s.vars.get).size + 1
    return ⟨if s.inGoal then n else -n, e⟩

open Price (coE yesE)

def number (q : Rat) : M Poly := do
  (← read).nums.memo q fun _ => do
    if q.num.natAbs.log2 > 65536 || q.den.log2 > 65536 then
      throwError "entries: huge coefficient"
    return .num q (mkApp (mkConst ``Price.K.Co.val) (coE q))

def node (x : Var) (a b : Poly) : M Poly := do
  if a.isZero then return b
  (← read).nodes.memo (x.rank, a, b) fun _ =>
    pure (.node x a b (mkApp3 (mkConst ``K.node) x.e a.e b.e))

def atom (x : Var) := node x u z

def mono (vs : List Var) : M Poly := vs.foldrM (fun x p => node x p z) u

def topCmp : Poly → Poly → Ordering
  | .node x .., .node y .. => compare x.rank y.rank
  | .num .., .num .. => .eq
  | .num .., _ => .lt
  | _, .num .. => .gt

/-- Addition modulo the canonical Horner representation. Recursing down
the DAG of one or both operands at each step (similarly for multiplication). -/
partial def add (p q : Poly) : M Cert := do
  if p.isZero then return ⟨q, mkApp (mkConst ``K.Add.unitL) q.e⟩
  if q.isZero then return ⟨p, mkApp (mkConst ``K.Add.unitR) p.e⟩
  (← read).adds.memo (p, q) fun _ => withIncRecDepth step
where
  step : M Cert := do
    checkSystem "entries"
    match topCmp p q, p, q with
    | _, .num r _, .num s _ =>
      let t := r + s
      return ⟨← number t, mkApp4 (mkConst ``K.Add.num) (coE r) (coE s) (coE t) yesE⟩
    | .gt, .node x a b _, q =>
      let r ← add b q
      return ⟨← node x a r.p, mkApp6 (mkConst ``K.Add.left) x.e a.e b.e q.e r.e r.pf⟩
    | .lt, p, .node x a b _ =>
      let r ← add p b
      return ⟨← node x a r.p, mkApp6 (mkConst ``K.Add.right) x.e a.e b.e p.e r.e r.pf⟩
    | .eq, .node x a b _, .node _ c d _ =>
      let r ← add a c
      let s ← add b d
      let pf :=
        if r.p.isZero then mkApp8 (mkConst ``K.Add.cancel) x.e a.e b.e c.e d.e s.e r.pf s.pf
        else mkApp9 (mkConst ``K.Add.merge) x.e a.e b.e c.e d.e r.e s.e r.pf s.pf
      return ⟨← node x r.p s.p, pf⟩
    | _, _, _ => unreachable!

-- When multiplying nonzero polynomials, the leading monomial multiplies
-- and in particular survives. In a tie for the top variable in both operands,
-- we decompose one operand; we'll need addition if both recursive products
-- contribute terms in that variable.

partial def mul (p q : Poly) : M Cert := do
  if p.isZero then return ⟨z, mkApp (mkConst ``K.Mul.zeroL) q.e⟩
  if q.isZero then return ⟨z, mkApp (mkConst ``K.Mul.zeroR) p.e⟩
  if p == u then return ⟨q, mkApp (mkConst ``K.Mul.unitL) q.e⟩
  if q == u then return ⟨p, mkApp (mkConst ``K.Mul.unitR) p.e⟩
  (← read).muls.memo (p, q) fun _ => withIncRecDepth step
where
  step : M Cert := do
    checkSystem "entries"
    match topCmp p q, p, q with
    | _, .num r _, .num s _ =>
      let t := r * s
      return ⟨← number t, mkApp4 (mkConst ``K.Mul.num) (coE r) (coE s) (coE t) yesE⟩
    | .lt, p, .node x a b _ =>
      let r ← mul p a
      let s ← mul p b
      return ⟨← node x r.p s.p,
        mkApp8 (mkConst ``K.Mul.right) x.e a.e b.e p.e r.e s.e r.pf s.pf⟩
    | cmp, .node x a b _, q =>
      let r ← mul a q
      let s ← mul b q
      if cmp == .gt || b.isZero then
        return ⟨← node x r.p s.p,
          mkApp8 (mkConst ``K.Mul.left) x.e a.e b.e q.e r.e s.e r.pf s.pf⟩
      let t ← add (← node x r.p z) s.p
      return ⟨t.p, mkApp10 (mkConst ``K.Mul.merge) x.e a.e b.e q.e r.e s.e t.e r.pf s.pf t.pf⟩
    | _, _, _ => unreachable!

/-- Returns c and Add q c p. -/
def sub (p q : Poly) : M Cert := do
  let r ← if p == q then pure z else do
    let n ← mul q (← number (-1))
    pure (← add p n.p).p
  return ⟨r, (← add q r).pf⟩

def lead (p : Poly) : List Var × Rat :=
  match p with
  | .num q _ => ([], q)
  | .node x a _ _ => let (m, c) := lead a; (x :: m, c)

/-- Inverses. Distribute out leading coefficient and common leading variables.
For a nonconstant polynomial, factor out one variable or pass to monic,
recursing only on these simpler factors; or use a single atom.
-/
partial def inverse (p : Poly) : M Cert := do
  if p.isZero then return ⟨z, mkConst ``K.Inverse.zero⟩
  (← read).invs.memo p fun _ => withIncRecDepth step
where
  factor (a b : Poly) : M Cert := do
    let r ← inverse a
    let s ← inverse b
    let t ← mul r.p s.p
    return ⟨t.p, mkApp10 (mkConst ``K.Inverse.mul) a.e b.e p.e r.e s.e t.e
      (← mul a b).pf r.pf s.pf t.pf⟩
  step : M Cert := do
    match p with
    | .num c _ =>
      let q ← number c⁻¹
      return ⟨q, mkApp3 (mkConst ``K.Inverse.rat) p.e q.e (← mul p q).pf⟩
    | .node x a b _ =>
      if b.isZero && a != u then return ← factor (← atom x) a
      let c := (lead p).2
      if c != 1 then return ← factor (← number c) (← mul p (← number c⁻¹)).p
      let v ← fresh (mkApp (mkConst ``K.recip) p.e)
      let q ← atom v
      (← read).invs.modify (·.insert q ⟨p, mkApp (mkConst ``K.Inverse.atom2) p.e⟩)
      return ⟨q, mkApp (mkConst ``K.Inverse.atom) p.e⟩

/-! ### Lexicographic reduction -/

/-- Keep terms of p divisible by monomial m, dividing it out. -/
partial def quotient (p m : Poly) : M Poly := do
  let .node y t _ _ := m | return p
  let .node x a b _ := p | return z
  if x.rank == y.rank then return ← quotient a t
  if x.rank < y.rank then return z
  (← read).quots.memo (p, m) fun _ => withIncRecDepth do
    checkSystem "entries"
    node x (← quotient a m) (← quotient b m)

/--
Normalize modulo current polynomial equations.

For `node x a b`, reduce `a` and `b`, then see what rules can still fire when we
multiply by `x`. For already-reduced `a`, a rule matching a term in `x * a` must
have leading variable `x`. With the rules for `x` in priority order, for each
rule split off the terms divisible by its leading monomial, and recursively
reduce their replacements.

This terminates since for a fixed finite set of variables (all we use in a
single reduction), recursive calls are on polynomials with strictly smaller
leading monomial: the arguments `a`, `b`, or replacements for some terms (and
each rewrite step strictly decreases monomial). In `shift` we loop through
a finite list of rules.
-/
partial def reduce (p : Poly) : M Cert := do
  let .node x a b _ := p | return refl p
  let s ← read
  let sys ← s.system.get
  if sys.rows.isEmpty then return refl p
  s.red.memo p fun _ => withIncRecDepth do
    checkSystem "entries"
    let f ← reduce a
    let g ← reduce b
    let h ← shift x f.p g.p (sys.byVar[x.rank]?.getD [])
    if a == f.p && b == g.p then return h
    return ⟨h.p, mkApp9 (mkConst ``K.redNode) x.e a.e b.e f.e g.e h.e f.pf g.pf h.pf⟩
where
  shift (x : Var) (a b : Poly) (rs : List Row) : M Cert := do
    if a.isZero then return ⟨b, mkApp2 (mkConst ``K.redZero) x.e b.e⟩
    let r :: rs := rs | return refl (← node x a b)
    let c ← quotient a r.tail
    if c.isZero then return ← shift x a b rs
    withIncRecDepth do
      let h ← mul r.tail c
      let d ← sub a h.p
      let g ← mul r.rhs c
      let s ← reduce g.p
      let e ← shift x d.p b rs
      let t ← add s.p e.p
      let hr := if s.p == g.p then g.pf else
        mkApp6 (mkConst ``K.Mul.trans) r.rhs.e c.e g.e s.e g.pf s.pf
      return ⟨t.p, mkAppN (mkConst ``K.redStep) #[
        x.e, r.tail.e, r.rhs.e, r.pf, c.e, h.e, d.e, a.e, h.pf, d.pf,
        s.e, hr, b.e, e.e, t.e, e.pf, t.pf]⟩

def mulEq (a : Cert) (b : Poly) : M Cert := do
  if b == u then return a
  let c ← mul a.p b
  return ⟨c.p, mkApp5 (mkConst ``K.mulEq) a.e b.e c.e a.pf c.pf⟩

/-- Add equation `a.p = 0` (with proof `a.p = z`). -/
def pushEq (a : Cert) : M Unit := do
  let s ← read
  let b ← reduce a.p
  if b.p.isZero then return
  let pf := if a.p == b.p then a.pf else mkApp4 (mkConst ``K.reduceEq) a.e b.e a.pf b.pf
  let (m, c) := lead b.p
  let eq ← mulEq ⟨b.p, pf⟩ (← number c⁻¹)
  let x :: xs := m | do
    let pf := mkApp (mkConst ``K.impossible) eq.pf
    s.system.modify fun t => { t with impossible? := some pf }
    return
  let tail ← mono xs
  let h ← sub (← node x tail z) eq.p
  let pf := mkApp6 (mkConst ``K.rowEq) x.e tail.e eq.e h.e eq.pf h.pf
  let r : Row := ⟨x, xs, tail, h.p, pf, eq⟩
  s.system.modify fun t => { t with
    rows := t.rows.push r
    byVar := t.byVar.alter x.rank fun l => some (r :: l.getD [])
  }
  s.red.set {}

partial def diff : List Var → List Var → List Var
  | [], _ => []
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.rank == y.rank then diff xs ys
    else if x.rank < y.rank then diff (x :: xs) ys
    else x :: diff xs (y :: ys)

/-- Optional Buchberger completion. Each round tries pairs of available
equations not already both present at the previous round. -/
def complete (rounds : Nat) : M Unit := do
  let sys := (← read).system
  let mut start := 0
  for _ in [:rounds] do
    let n := (← sys.get).rows.size
    if start == n then break
    for i in [start:n] do
      for j in [:i] do
        if (← sys.get).impossible?.isSome then return
        checkSystem "entries"
        let x := (← sys.get).rows[i]!
        let y := (← sys.get).rows[j]!
        let m := x.x :: x.rest
        let n := y.x :: y.rest
        let f := diff m n
        if f.length == m.length then continue
        let a ← mulEq y.full (← mono f)
        let b ← mulEq x.full (← mono (diff n m))
        let c ← sub a.p b.p
        pushEq ⟨c.p, mkApp6 (mkConst ``K.subEq) a.e b.e c.e a.pf b.pf c.pf⟩
    start := n

def firstAux (p : Poly) (vars : List Var) (n : Nat)
    (ts : Array (List Var × Rat)) : Array (List Var × Rat) :=
  if ts.size >= n then ts else
    match p with
    | .num q _ => if q == 0 then ts else ts.push (vars.reverse, q)
    | .node x a b _ => firstAux b vars n (firstAux a (x :: vars) n ts)

def first (p : Poly) (n := 5) : MessageData := Id.run do
  let ts := firstAux p [] (n + 1) #[]
  if ts.isEmpty then return m!"0"
  let mut out := m!""
  for (xs, q) in ts.take n do
    out := out ++ m!"\n {toString q}"
    for x in xs do out := out ++ m!" * ({x.e})"
  if ts.size > n then out := out ++ m!"\n ..."
  return out

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
