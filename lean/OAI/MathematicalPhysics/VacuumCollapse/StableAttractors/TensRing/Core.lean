module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public meta import Lean.Meta.Basic

/-!
# Proof combinators for `tens_ring`

In generated proofs a monomial is represented by `val q I f`, a rational
coefficient times **one sum**, over the product `I` of all dummy-index types,
of a product `f` of factors. Thus, for example, an arbitrary permutation of
the dummy indices is justified by one application of `reindex`.

This file includes:

* the lemmas for generating proofs, in `TensRing.L`. To minimize
  overhead we instantiate these directly, so argument order, matching
  syntax of instances and operations, `omit` etc. can be significant.
* the core language of the tactic (see overview in section "The
  intermediate language of tens_ring"), its translation to Lean
  expressions, and some operations on polynomials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace L

universe u

-- For extracting operation expressions with matching instances.

def plus (R : Type u) [CommRing R] : R → R → R := HAdd.hAdd
def minus (R : Type u) [CommRing R] : R → R → R := HSub.hSub
def times (R : Type u) [CommRing R] : R → R → R := HMul.hMul
def neg (R : Type u) [CommRing R] : R → R := Neg.neg
def power (R : Type u) [CommRing R] : R → ℕ → R := HPow.hPow
def zero (R : Type u) [CommRing R] : R := 0
def one (R : Type u) [CommRing R] : R := 1

-- Encoding of coefficient literals for generated terms.

def qlit (n : ℤ) (d : ℕ) : ℚ := Rat.divInt n d

-- Canonical syntax also for 0 and 1 to maximize sharing.

def qzero : ℚ := 0
def qone : ℚ := 1

variable {R : Type u} [CommRing R] [Algebra ℚ R]

def sm (I : Type) [Fintype I] (f : I → R) : R := ∑ i, f i

def c (q : ℚ) : R := algebraMap ℚ R q

def val (q : ℚ) (I : Type) [Fintype I] (f : I → R) : R :=
  c q * sm I f

theorem atom (a : R) : a = val qone Unit (fun _ => a) := by
  simp [val, sm, qone, c]

theorem literal (q : ℚ) : (c q : R) = val q Unit (fun _ => 1) := by
  simp [val, sm]

theorem val_add (p q : ℚ) (I : Type) [Fintype I] (f : I → R)
    (r : ℚ) (hr : (p + q == r) = true) :
    val p I f + val q I f = val r I f := by
  rw [← eq_of_beq hr]
  simp [val, c, add_mul]

theorem val_neg (p : ℚ) (I : Type) [Fintype I] (f : I → R)
    (q : ℚ) (hq : (-p == q) = true) :
    -val p I f = val q I f := by
  rw [← eq_of_beq hq]
  simp [val, c]

theorem val_zero (I : Type) [Fintype I] (f : I → R) : val qzero I f = 0 := by
  simp [val, qzero, c]

theorem val_mul (p : ℚ) (I : Type) [Fintype I] (f : I → R)
    (q : ℚ) (J : Type) [Fintype J] (g : J → R)
    (r : ℚ) (hr : (p * q == r) = true) :
    val p I f * val q J g = val r (I × J) (fun z => f z.1 * g z.2) := by
  rw [← eq_of_beq hr]
  unfold val sm c
  rw [Fintype.sum_prod_type, map_mul, mul_mul_mul_comm,
    Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem val_mul_left (p : ℚ) (f : Unit → R)
    (q : ℚ) (J : Type) [Fintype J] (g : J → R)
    (r : ℚ) (hr : (p * q == r) = true) :
    val p Unit f * val q J g = val r J (fun z => f () * g z) := by
  rw [← eq_of_beq hr]
  unfold val sm c
  rw [Fintype.sum_unique, map_mul, mul_mul_mul_comm, ← Finset.mul_sum]

theorem val_mul_right (p : ℚ) (I : Type) [Fintype I] (f : I → R)
    (q : ℚ) (g : Unit → R)
    (r : ℚ) (hr : (p * q == r) = true) :
    val p I f * val q Unit g = val r I (fun z => f z * g ()) := by
  rw [← eq_of_beq hr]
  unfold val sm c
  rw [Fintype.sum_unique (ι := Unit), map_mul, mul_mul_mul_comm, ← Finset.sum_mul]

theorem sm_val (I : Type) [Fintype I] (q : ℚ)
    (J : Type) [Fintype J] (f : I → J → R) :
    sm I (fun i => val q J (f i)) = val q (I × J) (fun z => f z.1 z.2) := by
  unfold val sm
  rw [Fintype.sum_prod_type, Finset.mul_sum]

theorem sm_val_unit (I : Type) [Fintype I] (q : ℚ) (f : I → Unit → R) :
    sm I (fun i => val q Unit (f i)) = val q I (fun z => f z ()) := by
  unfold val sm
  rw [Finset.mul_sum]
  simp

/-- Multiplying an equation by a coefficient and some factors, and summing. -/
def ctx (p : ℚ) (I : Type) [Fintype I] (g f : I → R) : R :=
  val p I (fun i => g i * f i)

theorem ctx_zero (p : ℚ) (I : Type) [Fintype I] (g f : I → R)
    (h : ∀ i, f i = 0) : ctx p I g f = 0 := by
  simp [ctx, val, sm, h]

theorem ctx_add (p : ℚ) (I : Type) [Fintype I] (g f f' : I → R)
    (x y : R) (h : ctx p I g f = x) (h' : ctx p I g f' = y) :
    ctx p I g (fun i => f i + f' i) = x + y := by
  rw [← h, ← h']
  simp only [ctx, val, sm, mul_add, Finset.sum_add_distrib]

theorem ctx_val (p : ℚ) (I : Type) [Fintype I] (g : I → R)
    (q : ℚ) (J : Type) [Fintype J] (f : I → J → R)
    (r : ℚ) (hr : (p * q == r) = true) :
    ctx p I g (fun i => val q J (f i)) =
      val r (I × J) (fun z => g z.1 * f z.1 z.2) := by
  rw [← eq_of_beq hr]
  unfold ctx val sm c
  rw [Fintype.sum_prod_type, map_mul, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    dsimp only
    rw [← Finset.mul_sum, mul_left_comm]

section
omit [Algebra ℚ R]

theorem add_congr (a b x y : R) (h : a = x) (k : b = y) :
    a + b = x + y := by rw [h, k]

theorem mul_congr (a b x y : R) (h : a = x) (k : b = y) :
    a * b = x * y := by rw [h, k]

theorem neg_congr (a x : R) (h : a = x) : -a = -x := by rw [h]

theorem sm_congr (I : Type) [Fintype I] (f g : I → R) (h : ∀ i, f i = g i) :
    sm I f = sm I g := by rw [funext h]

theorem sub (a b : R) : a - b = a + -b := sub_eq_add_neg ..

theorem pow0 (a : R) : a ^ 0 = 1 := pow_zero ..
theorem pow1 (a : R) : a ^ 1 = a := pow_one ..
theorem powS (a : R) (n : ℕ) : a ^ n.succ = a ^ n * a := pow_succ ..

theorem dist_left (a b c x y : R) (h : a * c = x) (k : b * c = y) :
    (a + b) * c = x + y := by rw [add_mul, h, k]

theorem dist_right (a b c x y : R) (h : a * b = x) (k : a * c = y) :
    a * (b + c) = x + y := by rw [mul_add, h, k]

theorem dist_neg (a b x y : R) (h : -a = x) (k : -b = y) :
    -(a + b) = x + y := by rw [neg_add, h, k]

theorem sm_add (I : Type) [Fintype I] (f g : I → R) (x y : R)
    (h : sm I f = x) (k : sm I g = y) :
    sm I (fun i => f i + g i) = x + y := by
  rw [← h, ← k]
  exact Finset.sum_add_distrib

theorem of_eq (a b : R) (h : a = b) : a + -b = 0 := by simp [h]
theorem to_eq (a b : R) (h : a + -b = 0) : a = b := sub_eq_zero.mp (by rwa [sub_eq_add_neg])

end

-- Use an abbrev and iota so e.g. 'signed false (val ...) =?= val ...'
-- favors reducing the left side, to avoid unfolding too much in 'val'.

abbrev signed (s : Bool) (x : R) : R := Bool.rec x (-x) s

omit [Algebra ℚ R] in
theorem sign_mul (a b x y : R) (s t : Bool)
    (h : a = signed s x) (k : b = signed t y) :
    a * b = signed (s ^^ t) (x * y) := by
  cases s <;> cases t <;> simp [h, k, signed]

omit [Algebra ℚ R] in
theorem sign_trans (a b c : R) (s t : Bool)
    (h : a = signed s b) (k : b = signed t c) :
    a = signed (s ^^ t) c := by
  cases s <;> cases t <;> simp [h, k, signed]

omit [Algebra ℚ R] in
theorem turn (a b : R) (h : a = -b) : b = -a := by simp [h]

theorem kill (a b : R) (h : a = b) (k : a = -b) : a = 0 := by
  have hz : a + a = 0 := (add_congr a a b (-b) h k).trans (add_neg_cancel _)
  rw [← inv_smul_smul₀ (show (2 : ℚ) ≠ 0 by decide) a, two_smul, hz, smul_zero]

/-- Permute all sums and at the same time rewrite the body (up to a sign). -/
theorem reindex (p : ℚ) (I : Type) [Fintype I] (f : I → R)
    (J : Type) [Fintype J] (g : J → R)
    (u : I → J) (v : J → I)
    (left : ∀ i, v (u i) = i) (right : ∀ j, u (v j) = j)
    (s : Bool) (body : ∀ i, f i = signed s (g (u i))) :
    val p I f = signed s (val p J g) := by
  unfold val sm
  let e : I ≃ J := ⟨u, v, left, right⟩
  rw [Fintype.sum_equiv e f (fun j => signed s (g j)) body]
  cases s <;> simp [signed]

-- Faster case of just rewriting under the sum.

theorem changeBody (p : ℚ) (I : Type) [Fintype I] (f g : I → R)
    (s : Bool) (body : ∀ i, f i = signed s (g i)) :
    val p I f = signed s (val p I g) :=
  reindex p I f I g id id (fun _ => rfl) (fun _ => rfl) s body

/-! Kronecker deltas and vacuous sums -/

def delta (R : Type u) [CommRing R] (I : Type) (i j : I) : R := by
  classical
  exact if i = j then 1 else 0

section
omit [Algebra ℚ R]

theorem delta_in (I : Type) (i j : I) [Decidable (i = j)] :
    (if i = j then 1 else 0) = delta R I i j := by
  by_cases h : i = j <;> simp [delta, h]

theorem delta_flip (I : Type) (i j : I) :
    delta R I i j = delta R I j i := by
  by_cases h : i = j
  · rw [h]
  · simp [delta, h, Ne.symm h]

theorem delta_refl (I : Type) (i : I) (x : R) :
    delta R I i i * x = x := by simp [delta]

theorem delta_rw (I : Type) (i j : I) (f : I → R) :
    delta R I i j * f i = delta R I i j * f j := by
  by_cases h : i = j <;> simp [delta, h]

end

theorem delta_sum (p : ℚ) (I : Type) [Fintype I]
    (J : Type) [Fintype J] (i : J → I) (f : J → I → R) :
    val p (J × I) (fun z => delta R I z.2 (i z.1) * f z.1 z.2) =
      val p J (fun j => f j (i j)) := by
  classical
  unfold val sm
  rw [Fintype.sum_prod_type]
  simp [delta]

def card (R : Type u) [CommRing R] (I : Type) [Fintype I] : R :=
  (Fintype.card I : ℕ)

theorem vacuous (p : ℚ) (I : Type) [Fintype I] (a : R) (h : card R I = a)
    (J : Type) [Fintype J] (f : J → R) :
    val p (J × I) (fun z => f z.1) = val p J (fun j => a * f j) := by
  rw [← h]
  unfold card val sm
  rw [Fintype.sum_prod_type]
  simp

theorem vacuous_q (p : ℚ) (I : Type) [Fintype I]
    (q : ℚ) (h : card R I = c q)
    (J : Type) [Fintype J] (f : J → R)
    (r : ℚ) (hr : (p * q == r) = true) :
    val p (J × I) (fun z => f z.1) = val r J f := by
  rw [vacuous p I _ h J f, ← eq_of_beq hr]
  unfold val sm c
  rw [map_mul, mul_assoc, ← Finset.mul_sum]

/-! Coefficients -/

def castNat (R : Type u) [CommRing R] : ℕ → R := Nat.cast

def castInt (R : Type u) [CommRing R] : ℤ → R := Int.cast

omit [Algebra ℚ R] in
theorem card_fin (n : ℕ) (inst : Fintype (Fin n)) :
    @card R _ (Fin n) inst = castNat R n := by
  rw [Subsingleton.elim inst (Fin.fintype n)]
  simp [card, castNat]

theorem of_zero : (0 : R) = c qzero := by simp [c, qzero]

theorem of_one : (1 : R) = c qone := by simp [c, qone]

theorem of_nat (n : ℕ) (q : ℚ) (h : ((n : ℚ) == q) = true) :
    castNat R n = c q := by
  rw [← eq_of_beq h]
  simp [castNat, c]

theorem of_int (n : ℤ) (q : ℚ) (h : ((n : ℚ) == q) = true) :
    castInt R n = c q := by
  rw [← eq_of_beq h]
  simp [castInt, c]

theorem of_neg (x : R) (a : ℚ) (hx : x = c a)
    (q : ℚ) (h : (-a == q) = true) :
    -x = c q := by rw [hx, ← eq_of_beq h]; simp [c]

def qsmul (R : Type u) [CommRing R] [Algebra ℚ R] : ℚ → R → R := HSMul.hSMul

theorem of_smul (a : ℚ) (x : R) : a • x = c a * x := Algebra.smul_def ..

section

abbrev fieldRing (F : Type u) [Field F] : CommRing F := inferInstance
def divide (F : Type u) [Field F] : F → F → F := HDiv.hDiv
def inv (F : Type u) [Field F] : F → F := Inv.inv
def castRat (F : Type u) [Field F] : ℚ → F := Rat.cast

variable {F : Type u} [Field F]

theorem div (x y : F) : x / y = x * y⁻¹ := div_eq_mul_inv ..

variable [Algebra ℚ F]

theorem of_inv (x : F) (a : ℚ) (hx : x = c a)
    (q : ℚ) (h : (a⁻¹ == q) = true) :
    x⁻¹ = c q := by
  rw [hx, ← eq_of_beq h]
  exact (map_inv₀ (algebraMap ℚ F) _).symm

theorem of_rat (q : ℚ) : castRat F q = c q :=
  (eq_ratCast (algebraMap ℚ F) _).symm

end

/-! AC permutations by recursive binary partition. -/

omit [CommRing R] [Algebra ℚ R] in
structure Laws (op : R → R → R) : Prop where
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a

section
omit [Algebra ℚ R]

theorem addLaws : Laws (plus R) := ⟨add_assoc, add_comm⟩
theorem mulLaws : Laws (times R) := ⟨mul_assoc, mul_comm⟩

theorem add_l (a : R) : 0 + a = a := zero_add _
theorem add_r (a : R) : a + 0 = a := add_zero _
theorem mul_l (a : R) : 1 * a = a := one_mul _
theorem mul_r (a : R) : a * 1 = a := mul_one _

omit [CommRing R]

variable {op : R → R → R} (h : Laws op)
include h

local infixl:70 " ⋆ " => op

theorem splitLM (a b x y : R) (e : b = x ⋆ y) :
    a ⋆ b = (a ⋆ x) ⋆ y := by rw [e, h.assoc]

theorem splitRM (a b x y : R) (e : b = x ⋆ y) :
    a ⋆ b = x ⋆ (a ⋆ y) := by rw [e, ← h.assoc, h.comm a, h.assoc]

theorem splitML (a b x y : R) (e : a = x ⋆ y) :
    a ⋆ b = (x ⋆ b) ⋆ y := by rw [e, h.assoc, h.comm y, ← h.assoc]

theorem splitMR (a b x y : R) (e : a = x ⋆ y) :
    a ⋆ b = x ⋆ (y ⋆ b) := by rw [e, h.assoc]

theorem splitMM (a b x y u v : R) (e : a = x ⋆ y) (f : b = u ⋆ v) :
    a ⋆ b = (x ⋆ u) ⋆ (y ⋆ v) := by
  rw [e, f, h.assoc, ← h.assoc y, h.comm y, h.assoc u, ← h.assoc]

end

end L

end
end

/-!
# The intermediate language of `tens_ring`

A `Poly` (polynomial) is an addition tree whose leaves are `Piece`s (rational
coefficient + monomial). A `Mono` is a sum, over a product of index types, of
a product of atoms. Each `Atom` is a symbol applied to `Term`s from a
many-sorted first-order language for indices.

This file also provides core proof-generation utilities and operations that
maintain an equality between a Lean expression and its polynomial expansion
(`Expansion`).
-/

public meta section
set_option autoImplicit false

open Lean

/-! ## Internal language -/

abbrev SortId := Nat
abbrev SymId := Nat

/-- Dummy variables are bound by the whole monomial. Parameters are bound by
an input identity, or by sums external to the current polynomial. Both use
absolute positions (levels). -/
inductive Term
  | param (i : Nat)
  | dummy (i : Nat)
  | app (fn : SymId) (args : List Term)
deriving Inhabited, BEq, Ord, Hashable

inductive Head
  | fn (id : SymId)
  | delta (s : SortId)
deriving Inhabited, BEq, Ord, Hashable

structure Atom where
  head : Head
  args : List Term
deriving Inhabited, BEq, Ord, Hashable

def Atom.delta (s : SortId) (x y : Term) : Atom := ⟨.delta s, [x, y]⟩

/-- Domain of a monomial's sum. -/
inductive Dom
  | unit
  | leaf (s : SortId)
  | pair (l r : Dom)
deriving Inhabited, BEq, Hashable

inductive Tree (α : Type)
  | leaf (a : α)
  | node (l r : Tree α)
deriving Inhabited, BEq, Hashable

variable {α β : Type}

namespace Tree

def map (f : α → β) : Tree α → Tree β
  | .leaf a => .leaf (f a)
  | .node l r => .node (map f l) (map f r)

def foldl (f : β → α → β) (b : β) : Tree α → β
  | .leaf a => f b a
  | .node l r => r.foldl f (l.foldl f b)

/-- Build balanced tree; requires nonempty input. -/
partial def ofArray [Inhabited α] (xs : Array α) : Tree α := go 0 xs.size
where
  go (i j : Nat) : Tree α :=
    if i+1 ≥ j then .leaf xs[i]!
    else
      let k := (i+j) / 2
      .node (go i k) (go k j)

end Tree

/-- A sum of products; `none` represents factor 1. -/
structure Mono where
  dom : Dom
  factors : Tree (Option Atom)
deriving Inhabited, BEq, Hashable

structure Piece where
  q : Rat
  m : Mono
deriving Inhabited, BEq, Hashable

abbrev Poly := Tree Piece

partial def Term.subst (p d : Nat → Term) : Term → Term
  | .param i => p i
  | .dummy i => d i
  | .app f xs => .app f (xs.map (subst p d))

def Atom.map (f : Term → Term) (a : Atom) : Atom :=
  {a with args := a.args.map f}

def Atom.subst (p d : Nat → Term) (a : Atom) : Atom :=
  a.map (Term.subst p d)

def Dom.size : Dom → Nat
  | .unit => 0
  | .leaf _ => 1
  | .pair l r => l.size + r.size

def Dom.sorts (d : Dom) : Array SortId := go #[] d
where
  go (acc : Array SortId) : Dom → Array SortId
    | .unit => acc
    | .leaf s => acc.push s
    | .pair l r => go (go acc l) r

def Dom.prod : Dom → Dom → Dom
  | .unit, d => d
  | d, .unit => d
  | d, e => .pair d e

def Dom.ofSorts (xs : Array SortId) : Dom :=
  if xs.isEmpty then .unit else go (Tree.ofArray xs)
where
  go : Tree SortId → Dom
    | .leaf s => .leaf s
    | .node l r => .pair (go l) (go r)

abbrev Factors := Tree (Option Atom)

def Factors.ofAtoms (as : Array Atom) : Factors :=
  if as.isEmpty then .leaf none else Tree.ofArray (as.map some)

def Mono.atoms (m : Mono) : Array Atom :=
  m.factors.foldl (fun acc a => if let some a := a then acc.push a else acc) #[]

def Mono.substFactors (p d : Nat → Term) (m : Mono) : Factors :=
  m.factors.map (Option.map (Atom.subst p d))

def Piece.mul (a b : Piece) : Piece :=
  let n := a.m.dom.size
  let r := if n == 0 then b.m.factors else
    b.m.substFactors .param (fun i => .dummy (n+i))
  ⟨a.q * b.q, a.m.dom.prod b.m.dom, .node a.m.factors r⟩

/-- Bind a sum for the last parameter (number `k`). -/
def Piece.bindSum (k : Nat) (s : SortId) (b : Piece) : Piece :=
  let fs := b.m.substFactors (fun i => if i == k then .dummy 0 else .param i)
    (fun i => .dummy (i+1))
  ⟨b.q, Dom.prod (.leaf s) b.m.dom, fs⟩

/-- An application of an input identity inside a monomial context.
Instantiate parameters, multiply by remaining factors, sum. -/
structure Use where
  fact : Nat
  context : Mono
  args : Array Term
deriving Inhabited, BEq, Hashable

def Use.apply (u : Use) (scale : Rat) (b : Piece) : Piece :=
  let n := u.context.dom.size
  let r := b.m.substFactors (fun i => u.args[i]!) (fun i => .dummy (n+i))
  ⟨scale * b.q, .pair u.context.dom b.m.dom, .node u.context.factors r⟩

/-! ## Building proofs

We generate proof expressions directly, calling fixed lemmas and threading
both endpoints of equalities. `Eqn` also allows skipping identical steps.
Variable contexts for the original parameter and sum scopes are handled by
fvars and closing them into lambdas; local dummy-index contexts (elements of
a monomial's domain) use loose bvars.
-/

structure Eqn where
  lhs : Expr
  rhs : Expr
  /-- None: the sides are defeq. -/
  pf? : Option Expr
deriving Inhabited

def Eqn.rfl (e : Expr) : Eqn := ⟨e, e, none⟩

def oneLevel : Level := .succ .zero

def refl (u : Level) (type value : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [u.succ]) type value

def ttPf : Expr := refl .zero (mkConst ``Bool) (mkConst ``Bool.true)

def mkLam1 (type body : Expr) : Expr :=
  .lam `i type body .default

def closeLam (x type body : Expr) : Expr := mkLam1 type (body.abstract #[x])

def closeLams (xs tys : Array Expr) (body : Expr) : Expr :=
  tys.foldr mkLam1 (body.abstract xs)

def unitVal : Expr := mkConst ``PUnit.unit [oneLevel]

def intExpr : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)

def qExpr (q : Rat) : Expr :=
  if q == 0 then mkConst ``L.qzero
  else if q == 1 then mkConst ``L.qone
  else mkApp2 (mkConst ``L.qlit) (intExpr q.num) (mkRawNatLit q.den)

structure Ops where
  level : Level
  type : Expr
  ring : Expr
  alg : Expr
  add : Expr
  sub : Expr
  mul : Expr
  neg : Expr
  power : Expr
  zero : Expr
  one : Expr
deriving Inhabited

def opExpr (u : Level) (decl : Name) (args : Array Expr) : CoreM Expr := do
  return (← Core.instantiateValueLevelParams (← getConstInfo decl) [u]) |>.beta args

namespace Ops

def make (level : Level) (type ring alg : Expr) : CoreM Ops := do
  let args := #[type, ring]
  return {
    level, type, ring, alg
    add := ← opExpr level ``L.plus args
    sub := ← opExpr level ``L.minus args
    mul := ← opExpr level ``L.times args
    neg := ← opExpr level ``L.neg args
    power := ← opExpr level ``L.power args
    zero := ← opExpr level ``L.zero args
    one := ← opExpr level ``L.one args
  }

variable (o : Ops)

/-- A proof-combinator constant applied to the ring parameters. -/
def R (name : Name) : Expr := mkApp2 (mkConst name [o.level]) o.type o.ring
/-- Likewise including `Algebra ℚ`. -/
def A (name : Name) : Expr := mkApp (o.R name) o.alg

def c (q : Rat) : Expr := mkApp (o.A ``L.c) (qExpr q)

def pf (e : Eqn) : Expr := match e.pf? with
  | some p => p
  | none => refl o.level o.type e.lhs

def trans (e f : Eqn) : Eqn := ⟨e.lhs, f.rhs, match e.pf?, f.pf? with
  | none, p => p
  | p, none => p
  | some p, some q => some <| mkApp6 (mkConst ``Eq.trans [o.level.succ]) o.type
      e.lhs e.rhs f.rhs p q⟩

def symm (e : Eqn) : Eqn :=
  ⟨e.rhs, e.lhs, e.pf?.map fun p =>
    mkApp4 (mkConst ``Eq.symm [o.level.succ]) o.type e.lhs e.rhs p⟩

def congrBin (op : Expr) (thm : Name) (e f : Eqn) : Eqn :=
  ⟨mkApp2 op e.lhs f.lhs, mkApp2 op e.rhs f.rhs,
    if e.pf?.isNone && f.pf?.isNone then none else
      some <| mkApp6 (o.R thm) e.lhs f.lhs e.rhs f.rhs (o.pf e) (o.pf f)⟩

def addEq : Eqn → Eqn → Eqn := o.congrBin o.add ``L.add_congr
def mulEq : Eqn → Eqn → Eqn := o.congrBin o.mul ``L.mul_congr

def negEq (e : Eqn) : Eqn :=
  ⟨mkApp o.neg e.lhs, mkApp o.neg e.rhs, e.pf?.map fun p =>
    mkApp3 (o.R ``L.neg_congr) e.lhs e.rhs p⟩

end Ops

/-! ## Translation of terms and monomials -/

/-- Potential index type. For dummy variables it is in `Type` and we
have picked a Fintype instance (`fin?`). -/
structure SortInfo where
  type : Expr
  fin? : Option Expr
deriving Inhabited

/-- Type with a Fintype instance, e.g. a product indexing a sum. -/
structure Ix where
  type : Expr
  fin : Expr
deriving Inhabited

def SortInfo.asIx! (s : SortInfo) : Ix :=
  ⟨s.type, s.fin?.get!⟩

def Ix.unit : Ix :=
  ⟨mkConst ``Unit, mkConst ``PUnit.fintype [.zero]⟩

def prodConst (name : Name) (x y : Ix) : Expr :=
  mkApp2 (mkConst name [.zero, .zero]) x.type y.type

def Ix.prod (x y : Ix) : Ix :=
  ⟨prodConst ``Prod x y, mkApp2 (prodConst ``instFintypeProd x y) x.fin y.fin⟩

def Ops.sm (o : Ops) (ix : Ix) : Expr :=
  mkApp2 (o.R ``L.sm) ix.type ix.fin

/-- Interpretation of the sorts, the symbols, and the current parameters. -/
structure Env extends Ops where
  sorts : Array SortInfo
  syms : Array Expr
  ps : Array Expr := #[]
deriving Inhabited

/-- Translation of a monomial, ready for `L.val`. -/
structure Body where
  ix : Ix
  f : Expr
deriving Inhabited

def Body.args (b : Body) (fn : Expr) : Expr :=
  mkApp3 fn b.ix.type b.ix.fin b.f

def Ops.val (o : Ops) (q : Rat) (b : Body) : Expr :=
  b.args (mkApp (o.A ``L.val) (qExpr q))

namespace Env

variable (e : Env)

def ix : Dom → Ix
  | .unit => .unit
  | .leaf s => e.sorts[s]!.asIx!
  | .pair l r => (ix l).prod (ix r)

/-- Unpack a tuple into expressions for the dummies. -/
def unpack (d : Dom) (x : Expr) : Array Expr := go d x #[]
where
  -- projections use the compact raw form
  go : Dom → Expr → Array Expr → Array Expr
    | .unit, _, a => a
    | .leaf _, z, a => a.push z
    | .pair l r, z, a =>
      go r (.proj ``Prod 1 z) (go l (.proj ``Prod 0 z) a)

def pack (d : Dom) (xs : Array Expr) : Expr := (go d 0).1
where
  go : Dom → Nat → Expr × Nat
    | .unit, i => (unitVal, i)
    | .leaf _, i => (xs[i]!, i+1)
    | .pair l r, i =>
      let (x, j) := go l i
      let (y, k) := go r j
      (mkApp2 (prodConst ``Prod.mk (e.ix l) (e.ix r)) x y, k)

partial def term (ds : Array Expr) : Term → Expr
  | .param i => e.ps[i]!
  | .dummy i => ds[i]!
  | .app f xs => xs.foldl (fun a x => mkApp a (term ds x)) e.syms[f]!

def atom (ds : Array Expr) (a : Atom) : Expr :=
  let fn := match a.head with
    | .fn id => e.syms[id]!
    | .delta s => mkApp (e.R ``L.delta) e.sorts[s]!.type
  a.args.foldl (fun v t => mkApp v (e.term ds t)) fn

def factors (ds : Array Expr) : Factors → Expr
  | .leaf none => e.one
  | .leaf (some a) => e.atom ds a
  | .node l r => mkApp2 e.mul (factors ds l) (factors ds r)

/-- Extend under a binder (no-op unless parameters include loose bvars). -/
def lift : Env := {e with ps := e.ps.map (·.liftLooseBVars 0 1)}

def body (m : Mono) : Body :=
  let i := e.ix m.dom
  ⟨i, mkLam1 i.type (e.lift.factors (unpack m.dom (.bvar 0)) m.factors)⟩

end Env

/-- A tree with the Lean expression at each node cached. -/
inductive Cached (α : Type)
  | leaf (val : Expr) (a : α)
  | node (val : Expr) (l r : Cached α)
deriving Inhabited

def Cached.val : Cached α → Expr
  | .leaf v .. | .node v .. => v

def Cached.join (op : Expr) (l r : Cached α) : Cached α :=
  .node (mkApp2 op l.val r.val) l r

structure Leaf extends Piece where
  body : Body
deriving Inhabited

def Leaf.args (l : Leaf) (fn : Expr) : Expr :=
  l.body.args (mkApp fn (qExpr l.q))

abbrev Expanded := Cached Leaf

def Ops.leaf (o : Ops) (a : Piece) (b : Body) : Expanded :=
  .leaf (o.val a.q b) ⟨a, b⟩

def Env.expand (e : Env) : Poly → Expanded
  | .leaf a => e.leaf a (e.body a.m)
  | .node l r => .join e.add (Env.expand e l) (Env.expand e r)

def Expanded.poly : Expanded → Poly
  | .leaf _ a => .leaf a.toPiece
  | .node _ l r => .node (poly l) (poly r)

/-- A tree and a proof of equality to it. -/
structure Expansion where
  tree : Expanded
  eqn : Eqn
deriving Inhabited

def Expansion.expr (p : Expansion) : Expr := p.eqn.lhs

def Expansion.poly (p : Expansion) : Poly := Expanded.poly p.tree

def Expansion.via (o : Ops) (p : Expansion) (e : Eqn) : Expansion :=
  ⟨p.tree, o.trans e p.eqn⟩

def Expansion.ofProof (tree : Expanded) (lhs pf : Expr) : Expansion :=
  ⟨tree, lhs, tree.val, some pf⟩

def Ops.finishTwo (o : Ops) (l r : Expansion) (lhs fn : Expr) : Expansion :=
  .ofProof (.join o.add l.tree r.tree) lhs
    (mkApp4 fn l.tree.val r.tree.val (o.pf l.eqn) (o.pf r.eqn))

/-! ## Expanding over addition -/

namespace Ops

variable (o : Ops)

def literal (q : Rat) : Expansion :=
  .ofProof
    (o.leaf ⟨q, .unit, .leaf none⟩ ⟨.unit, mkLam1 Ix.unit.type o.one⟩)
    (o.c q) (mkApp (o.A ``L.literal) (qExpr q))

def plus (p q : Expansion) : Expansion :=
  ⟨.join o.add p.tree q.tree, o.addEq p.eqn q.eqn⟩

def negativeTree : Expanded → Expansion
  | .leaf x a =>
    .ofProof (o.leaf ⟨-a.q, a.m⟩ a.body) (mkApp o.neg x)
      (mkApp2 (a.args (o.A ``L.val_neg)) (qExpr (-a.q)) ttPf)
  | .node x l r =>
    o.finishTwo (negativeTree l) (negativeTree r) (mkApp o.neg x)
      (mkApp2 (o.R ``L.dist_neg) l.val r.val)

def negative (p : Expansion) : Expansion :=
  (o.negativeTree p.tree).via o (o.negEq p.eqn)

def plusNeg (p q : Expansion) : Expansion := o.plus p (o.negative q)

def minus (p q : Expansion) : Expansion :=
  let r := o.plusNeg p q
  r.via o ⟨mkApp2 o.sub p.expr q.expr, r.expr,
    some <| mkApp2 (o.R ``L.sub) p.expr q.expr⟩

end Ops

namespace Env

variable (e : Env)

def atomic (a : Atom) : Expansion :=
  let x := e.atom #[] a
  .ofProof
    (e.leaf ⟨1, .unit, .leaf (some a)⟩
      ⟨.unit, mkLam1 Ix.unit.type (x.liftLooseBVars 0 1)⟩)
    x (mkApp (e.A ``L.atom) x)

partial def productTree (l r : Expanded) : Expansion :=
  let lhs := mkApp2 e.mul l.val r.val
  match l, r with
  | .node _ x y, _ =>
    e.finishTwo (productTree x r) (productTree y r) lhs
      (mkApp3 (e.R ``L.dist_left) x.val y.val r.val)
  | _, .node _ x y =>
    e.finishTwo (productTree l x) (productTree l y) lhs
      (mkApp3 (e.R ``L.dist_right) l.val x.val y.val)
  | .leaf _ a, .leaf _ b =>
    let fn :=
      if a.m.dom matches .unit then
        b.args (mkApp2 (e.A ``L.val_mul_left) (qExpr a.q) a.body.f)
      else if b.m.dom matches .unit then
        mkApp2 (a.args (e.A ``L.val_mul_right)) (qExpr b.q) b.body.f
      else b.args (a.args (e.A ``L.val_mul))
    let c := a.toPiece.mul b.toPiece
    .ofProof (e.leaf c (e.body c.m)) lhs (mkApp2 fn (qExpr c.q) ttPf)

def product (p q : Expansion) : Expansion :=
  (e.productTree p.tree q.tree).via e.toOps (e.mulEq p.eqn q.eqn)

def sumTree (s : SortId) (x : Expr) (p : Expanded) : Expansion :=
  let i := e.sorts[s]!.asIx!
  let close := closeLam x i.type
  let lhs := mkApp (e.sm i) (close p.val)
  match p with
  | .leaf _ a =>
    let b := a.toPiece.bindSum e.ps.size s
    let pf := if a.m.dom matches .unit then
        mkApp4 (e.A ``L.sm_val_unit) i.type i.fin (qExpr a.q) (close a.body.f)
      else
        mkApp6 (e.A ``L.sm_val) i.type i.fin (qExpr a.q)
          a.body.ix.type a.body.ix.fin (close a.body.f)
    .ofProof (e.leaf b (e.body b.m)) lhs pf
  | .node _ l r =>
    e.finishTwo (sumTree s x l) (sumTree s x r) lhs
      (mkApp4 (e.R ``L.sm_add) i.type i.fin (close l.val) (close r.val))

/-- Sum the expansion over `x` (last parameter in `p`, not in `e.ps`). -/
def sum (s : SortId) (x : Expr) (p : Expansion) : Expansion :=
  let i := e.sorts[s]!.asIx!
  let close := closeLam x i.type
  let f := close p.expr
  let q := e.sumTree s x p.tree
  q.via e.toOps ⟨mkApp (e.sm i) f, q.expr, some <|
    mkApp5 (e.R ``L.sm_congr) i.type i.fin f (close p.tree.val) (close (e.pf p.eqn))⟩

end Env

/-! ## Problem data -/

/-- A user identity used as a rewrite trigger. The polynomial is `lhs + -rhs`. -/
structure Fact where
  arity : Nat
  poly : Poly
  /-- Proof of `∀ parameters, poly = 0`. -/
  proof : Expr
deriving Inhabited

/-- A (possibly conditional via a pattern) argument permutation. -/
structure Symm where
  arity : Nat
  lhs : Atom
  rhs : Atom
  neg : Bool
  /-- Proof of `∀ parameters, lhs = ± rhs`. -/
  proof : Expr
deriving Inhabited

structure Card where
  value : Rat ⊕ Atom
  /-- Proof of `L.card ... =` either `L.c q` or an atom. -/
  proof : Expr
deriving Inhabited

/-- Fixed data for solving and proving. -/
structure Problem extends Env where
  facts : Array Fact
  symsEq : Array Symm
  /-- Card computation for each sort with a Fintype instance. -/
  cards : Array (Option Card)
deriving Inhabited

structure Task where
  data : Problem
  /-- The difference lhs − rhs (as lhs + -rhs). -/
  norm : Expansion
  lhs : Expr
  rhs : Expr

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing
