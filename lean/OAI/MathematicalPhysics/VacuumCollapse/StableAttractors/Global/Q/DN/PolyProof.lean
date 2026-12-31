module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Formal
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Formal
public meta import Lean.Meta.Eval
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Std.Data.TreeMap.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Reflection for polynomial consequences

Automation for the formal jet equations. The statements certified this
way can be substantial; e.g., `subsidiary` covers all components of
a subsidiary PDE. The tactic searches for ideal membership
certificates by elementary polynomial reduction. It does not matter
for soundness how this search works: we give a checker and prove its
correctness (`reflect`), and all certificates are checked by the kernel.

Works on batches of equations already in a small object language
(`Formal` file), and proves membership in any ideal satisfying the
premises — not a general-purpose tactic for algebraic goals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.PolyProof

set_option autoImplicit false

@[expose] public section

variable {V : Type}

noncomputable section
namespace Check

/-! ## Sparse polynomial checking

Horner-form normalizer specialized to `Exp`. Almost entirely an
implementation for reduction: compiled evaluation isn't used here.
`Bool.rec` has arguments false branch, true branch, condition.
Most proofs are one induction, mirroring the corresponding computation.

Literal arithmetic doesn't normalize (denominator etc.): used for
verifying explicit polynomial identities where coefficient growth isn't
a problem. Just normalize zero. -/

-- Use Nat primitives directly to reduce overhead under kernel reduction.

def lm (a b : Lit) : Lit :=
  ⟨Nat.add (Nat.mul a.pos b.pos) (Nat.mul a.neg b.neg),
   Nat.add (Nat.mul a.pos b.neg) (Nat.mul a.neg b.pos),
   Nat.add a.d (Nat.mul (Nat.add a.d 1) b.d)⟩

def la (a b : Lit) : Lit :=
  ⟨Nat.add (Nat.mul a.pos (Nat.add b.d 1)) (Nat.mul b.pos (Nat.add a.d 1)),
   Nat.add (Nat.mul a.neg (Nat.add b.d 1)) (Nat.mul b.neg (Nat.add a.d 1)),
   Nat.add a.d (Nat.mul (Nat.add a.d 1) b.d)⟩

def ln (a : Lit) : Lit := ⟨a.neg, a.pos, a.d⟩

private theorem prod_d (a b : ℝ) :
    a + (a + 1) * b + 1 = (a+1) * (b+1) := by ring

private theorem val_lm (a b : Lit) : (lm a b).val = a.val * b.val := by
  simp only [Lit.val, lm, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    prod_d]
  field_simp
  ring

private theorem val_la (a b : Lit) : (la a b).val = a.val + b.val := by
  simp only [Lit.val, la, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    prod_d]
  field_simp
  ring

private theorem val_ln (a : Lit) : (ln a).val = -a.val := by
  simp [Lit.val, ln, ← neg_div]

/-- Sparse Horner tree. `coeff c` for a nonzero scalar;
`node i a b` for variable `i` times `a` (nonzero) plus `b`.
Children's indices, if present, should be `≤ i` in the left subtree,
`< i` in the right subtree. Correctness doesn't require these invariants.
Use recursors directly to keep checking fast. -/
inductive Poly
  | zero
  | coeff (c : Lit)
  | node (i : Nat) (a b : Poly)

namespace Poly

def literal (c : Lit) : Poly :=
  Bool.rec (coeff c) zero (Nat.beq c.pos c.neg)

def isZero : Poly → Bool :=
  Poly.rec true (fun _ => false) (fun _ _ _ _ _ => false)

def emit (i : Nat) (a b : Poly) : Poly :=
  Bool.rec (node i a b) b a.isZero

def neg : Poly → Poly :=
  Poly.rec zero (fun c => coeff (ln c)) (fun i _ _ => node i)

/-- Add scalar to the constant coefficient. -/
def plus (c : Lit) : Poly → Poly :=
  Poly.rec (coeff c) (fun d => literal (la c d))
    (fun i a _ _ t => node i a t)

-- Merge at a double node. For adding x = i · a + b
-- and y = j · c + d:
-- * i < j → j · c + (x+d)
-- * i > j → i · a + (b+y)
-- * i = j → i · (a+c) + (b+d); check for zero left.
-- Double recursion for addition. Here x = (i,a,b) is first
-- argument and s,t are recursive calls on a,b respectively.

def double (i : Nat) (a : Poly) (s t : Poly → Poly)
    (j : Nat) (c d : Poly) (tail : Poly) : Poly :=
  Bool.rec
    (Bool.rec (node j c tail) (node i a (t (node j c d))) (Nat.ble j i))
    (emit i (s c) (t d))
    (Nat.beq i j)

def addNode (i : Nat) (a b : Poly) (s t : Poly → Poly) : Poly → Poly :=
  Poly.rec (node i a b) (fun d => node i a (t (coeff d)))
    (fun j c d _ => double i a s t j c d)

def add : Poly → Poly → Poly :=
  Poly.rec id plus addNode

/-- Multiply by a variable. -/
def shift (i : Nat) : Poly → Poly :=
  Poly.rec zero (fun c => node i (coeff c) zero)
    (fun j a b s t =>
      Bool.rec (node j s t) (node i (node j a b) zero) (Nat.ble j i))

/-- Multiply by a scalar. -/
def scale (c : Lit) : Poly → Poly :=
  Poly.rec zero (fun d => coeff (lm c d)) (fun i _ _ => node i)

/-- Multiply by y on the right: `(i·a+b)*y = i·(a*y)+(b*y)`. -/
def timesRight (y : Poly) : Poly → Poly :=
  Poly.rec zero (fun c => scale c y)
    (fun i _ _ s t => add (shift i s) t)

def mul (x y : Poly) : Poly :=
  -- Avoid recursing with zero, or forcing y if x = 0.
  Bool.rec (Bool.rec (timesRight y x) zero y.isZero) zero x.isZero

variable (w : Nat → ℝ)

private def val : Poly → ℝ
  | zero => 0
  | coeff c => c.val
  | node i a b => w i * val a + val b

private theorem val_literal (c : Lit) : val w (literal c) = c.val := by
  rw [literal]
  cases h : Nat.beq c.pos c.neg
  · rfl
  · change 0 = _
    simp [Lit.val, Nat.eq_of_beq_eq_true h]

private theorem val_zero {x : Poly} (h : x.isZero = true) : val w x = 0 := by
  cases x
  · rfl
  all_goals contradiction

private theorem val_emit (i : Nat) (a b : Poly) :
    val w (emit i a b) = w i * val w a + val w b := by
  rw [emit]
  cases h : a.isZero
  · rfl
  · rw [val_zero w h, mul_zero, zero_add]

private theorem val_neg (x : Poly) : val w (neg x) = -val w x := by
  induction x with
  | zero => exact (neg_zero).symm
  | coeff c => exact val_ln c
  | node i a b ha hb =>
    change val w (node i (neg a) (neg b)) = _
    rw [val, ha, hb, mul_neg, val, neg_add]

private theorem val_plus (c : Lit) (y : Poly) :
    val w (plus c y) = c.val + val w y := by
  induction y with
  | zero => exact (add_zero _).symm
  | coeff d => exact (val_literal w _).trans (val_la c d)
  | node i a b _ h =>
    change val w (node i a (plus c b)) = _
    rw [val, h, val, add_left_comm]

private theorem val_add (x y : Poly) : val w (add x y) = val w x + val w y := by
  induction x generalizing y with
  | zero => exact (zero_add _).symm
  | coeff c => exact val_plus w c y
  | node i a b ha hb =>
    induction y with
    | zero => exact (add_zero _).symm
    | coeff c =>
      change val w (node i a (add b (coeff c))) = _
      simp only [val, hb, add_assoc]
    | node j c d _ ht =>
      change val w (double i a (add a) (add b) j c d (add (node i a b) d)) = _
      rw [double]
      cases h : Nat.beq i j
      · cases Nat.ble j i
        · change val w (node j c (add _ d)) = _
          rw [val, ht]
          exact add_left_comm _ (val w (node i a b)) _
        · change val w (node i a (add b _)) = _
          simp only [val, hb, add_assoc]
      · obtain rfl := Nat.eq_of_beq_eq_true h
        change val w (emit i _ _) = _
        simp only [val_emit, ha, hb, mul_add, val]
        exact add_add_add_comm ..

private theorem val_shift (i : Nat) (x : Poly) :
    val w (shift i x) = w i * val w x := by
  induction x with
  | zero => exact (mul_zero _).symm
  | coeff => exact add_zero _
  | node j a b ha hb =>
    change val w (Bool.rec (node j (shift i a) (shift i b)) _ (Nat.ble j i)) = _
    cases Nat.ble j i
    · change val w (node j _ _) = _
      rw [val, ha, hb, val, mul_add, mul_left_comm]
    · exact add_zero _

private theorem val_scale (c : Lit) (y : Poly) :
    val w (scale c y) = c.val * val w y := by
  induction y with
  | zero => exact (mul_zero _).symm
  | coeff d => exact val_lm c d
  | node i a b ha hb =>
    change val w (node i (scale c a) (scale c b)) = _
    rw [val, ha, hb, val, mul_add, mul_left_comm]

private theorem val_timesRight (x y : Poly) :
    val w (timesRight y x) = val w x * val w y := by
  induction x with
  | zero => exact (zero_mul _).symm
  | coeff c => exact val_scale w c y
  | node i a b ha hb =>
    change val w (add (shift i (timesRight y a)) (timesRight y b)) = _
    rw [val_add, hb, val_shift, ha, val, add_mul, mul_assoc]

private theorem val_mul (x y : Poly) : val w (mul x y) = val w x * val w y := by
  rw [mul]
  cases hx : x.isZero
  · cases hy : y.isZero
    · exact val_timesRight ..
    · rw [val_zero w hy, mul_zero]
      rfl
  · rw [val_zero w hx, zero_mul]
    rfl

end Poly

variable (code : V ↪ Nat)

/-- Compute normal form. -/
def normal : Exp V → Poly :=
  Exp.rec (fun v => Poly.node (code.toFun v) (.coeff ⟨1, 0, 0⟩) .zero)
    Poly.literal (fun _ => Poly.neg) (fun _ _ => Poly.add) (fun _ _ => Poly.mul)

/-- Variable decoding extended arbitrarily outside the image of `code`. -/
private def key (i : Nat) : Exp V :=
  Function.extend code Exp.var (fun _ => 0) i

private def weight (ρ : V → ℝ) (i : Nat) : ℝ :=
  (key code i).eval ρ

private def readPoly : Poly → Exp V
  | .zero => 0
  | .coeff c => .lit c
  | .node i a b => key code i * readPoly a + readPoly b

private theorem eval_readPoly (ρ : V → ℝ) (p : Poly) :
    (readPoly code p).eval ρ = Poly.val (weight code ρ) p := by
  induction p <;> simp [readPoly, Poly.val, weight, *]

private theorem val_normal (ρ : V → ℝ) (p : Exp V) :
    Poly.val (weight code ρ) (normal code p) = p.eval ρ := by
  induction p with
  | var v =>
    change Poly.val _ (Poly.node (code v) (.coeff ⟨1, 0, 0⟩) .zero) = _
    simp [Poly.val, Lit.val, weight, key, code.injective.extend_apply]
  | lit c => exact Poly.val_literal _ c
  | neg p h => exact (Poly.val_neg _ _).trans (congrArg Neg.neg h)
  | add p q h k => exact (Poly.val_add ..).trans (congrArg₂ (· + ·) h k)
  | mul p q h k => exact (Poly.val_mul ..).trans (congrArg₂ (· * ·) h k)

/-! ## Certificate checking

Inputs are premise equations (`hy`) and conclusions (`g`), as trees.
For each conclusion, we supply a `Combo` (linear combination of
premises) that should add with the conclusion to zero; check this
identity by normalization. For the soundness proof we freely pass
from Horner form back to expressions (`readPoly`). -/

/-- A binary sum of multiples of hypothesis polynomials.
The path is a binary number, LSB first (0 left, 1 right). -/
inductive Combo
  | zero
  | term (path : Nat) (multiplier : Poly)
  | add (l r : Combo)

def lookup : Tree (Exp V) → Nat → Exp V :=
  Tree.rec (fun _ => 0) (fun p _ => p)
    (fun _ _ l r i =>
      Bool.rec r l (Nat.beq (Nat.mod i 2) 0) (Nat.div i 2))

def combine (t : Tree (Exp V)) : Combo → Poly :=
  Combo.rec .zero
    (fun i c => c.mul (normal code (lookup t i)))
    (fun _ _ => Poly.add)

/-- Verify a whole batch. -/
def verify (hy : Tree (Exp V)) : Tree (Exp V) → Tree Combo → Bool
  | .nil, _ => true
  | .leaf e, .leaf c => ((normal code e).add (combine code hy c)).isZero
  | .node a b, .node c d => verify hy a c && verify hy b d
  | _, _ => false

variable {P : Exp V → Prop}

private theorem lookup_mem (hp : IsIdeal P)
    {t : Tree (Exp V)} (h : t.All P) (i : Nat) : P (lookup t i) := by
  induction t generalizing i with
  | nil => exact hp.zero
  | leaf => exact h
  | node l r ih j =>
    change P (Bool.rec (lookup r) (lookup l) (Nat.beq (i%2) 0) (i/2))
    cases Nat.beq (i%2) 0
    · exact j h.2 _
    · exact ih h.1 _

private theorem combine_mem (hp : IsIdeal P)
    {t : Tree (Exp V)} (h : t.All P) (c : Combo) :
    P (readPoly code (combine code t c)) := by
  induction c with
  | zero => exact hp.zero
  | term i a =>
    refine hp.congr ?_ (hp.mul (readPoly code a) (lookup_mem hp h i))
    intro ρ
    rw [Exp.eval_mul, eval_readPoly, eval_readPoly]
    exact ((Poly.val_mul _ a (normal code (lookup t i))).trans
      (congrArg (_ * ·) (val_normal code ρ _))).symm
  | add l r ih j =>
    refine hp.congr ?_ (hp.add ih j)
    intro ρ
    rw [Exp.eval_add, eval_readPoly, eval_readPoly, eval_readPoly]
    exact (Poly.val_add ..).symm

private theorem cancel (hp : IsIdeal P)
    {p : Exp V} {q : Poly} (hq : P (readPoly code q))
    (h : ((normal code p).add q).isZero = true) : P p := by
  refine hp.congr ?_ (hp.mul (-1) hq)
  intro ρ
  rw [Exp.eval_mul, Exp.eval_neg, Exp.eval_one, neg_one_mul,
      ← val_normal code ρ p, eval_readPoly]
  symm
  apply eq_neg_of_add_eq_zero_left
  rw [← Poly.val_add]
  exact Poly.val_zero _ h

private theorem verify_sound (hp : IsIdeal P)
    {hy g : Tree (Exp V)} (h : hy.All P) (cert : Tree Combo)
    (ok : verify code hy g cert = true) : g.All P := by
  induction g generalizing cert with
  | nil => trivial
  | leaf e =>
    cases cert <;> simp only [verify, Bool.false_eq_true] at ok
    exact cancel code hp (combine_mem code hp h _) ok
  | node l r ih j =>
    cases cert <;> simp only [verify, Bool.false_eq_true, Bool.and_eq_true] at ok
    exact ⟨ih _ ok.1, j _ ok.2⟩

end Check

end

open Check in
/-- Reflection principle. -/
theorem reflect (V : Type) (code : V ↪ Nat) (Γ Δ : Eqs V) (cert : Tree Combo)
    (ok : verify code Γ.tree Δ.tree cert = true) : Proves Γ Δ :=
  fun {_} hp h => (Δ.all _).mp (verify_sound _ hp ((Γ.all _).mpr h) _ ok)

end

/-!
## A polynomial certificate generator

Tactic for goals `Proves Γ Δ` for finite equation lists on variables V.

It uses a simple monomial reduction algorithm with lex elimination
order. Variables and hypothesis order in each application are chosen
expecting this to succeed (it doesn't even attempt Gröbner completion).

The computed certificates are checked via reflection; the kernel
needn't redo the reduction search.
-/

public meta section

namespace Tactic

open Lean Meta Check

/-! ### Solver input

Variable number determines elimination priority (highest first). -/

structure Input where
  hy : Tree (Exp Nat)
  g : Tree (Exp Nat)

@[noinline, nospecialize] def input (V : Type) (code : V ↪ Nat) (hy g : Eqs V) : Input :=
  let map := Tree.map (Exp.bind fun v => .var (code v))
  ⟨map hy.tree, map g.tree⟩

/-! ### Polynomial arithmetic

Here we want easy leading-term access and no coefficient growth from
e.g. cancellations. Ordinary sparse monomial dictionary with reduced
rational coefficients. Compare the Horner form used by the checker.
-/

/-- List of variables in decreasing (not strictly) order. -/
private abbrev Mon := List Nat

private abbrev Sparse := Std.TreeMap Mon Rat

private def mulM (a b : Mon) : Mon := List.merge a b (· ≥ ·)

private def divM? : (a b : Mon) → Option Mon
  | a, [] => some a
  | [], _ => none
  | i :: a, j :: b =>
    if i == j then divM? a b
    else if i < j then none
    else (i :: ·) <$> divM? a (j :: b)

private def update (s : Sparse) (m : Mon) (c : Rat) : Sparse :=
  s.alter m fun old =>
    let r := if let some d := old then d+c else c
    if r == 0 then none else some r

/-- Add a scalar monomial multiple of s to acc. -/
private def saxpy (m : Mon) (c : Rat) (s : Sparse) (acc : Sparse) : Sparse :=
  s.foldl (fun t n d => update t (mulM m n) (c*d)) acc

private def add (a b : Sparse) : Sparse :=
  if a.size < b.size then a.foldl update b else b.foldl update a

private def mul (a b : Sparse) : Sparse :=
  if b.isEmpty then ∅ else a.foldl (fun acc m c => saxpy m c b acc) ∅

private def expand : Exp Nat → Sparse
  | .lit l => update ∅ [] (((l.pos : Rat) - l.neg) / ((l.d : Rat) + 1))
  | .var v => update ∅ [v] 1
  | .neg p => saxpy [] (-1) (expand p) ∅
  | .add p q => add (expand p) (expand q)
  | .mul p q => mul (expand p) (expand q)

/-! ### Reduction

Keep track of a representation `a = h + ∑ pr[i] * premises[i]`,
where `h` is zero (for rules) or the current goal. Reduce `a` by
subtracting multiples of the rules, updating `pr`. Ideally for
goals this ends at `a = 0`; then `pr` gives our `Combo`.
-/

/-- Maps premise path to multiplier polynomial. -/
private abbrev Proof := Std.TreeMap Nat Sparse

private def saxpyProof (m : Mon) (c : Rat) (s : Proof) (acc : Proof) : Proof :=
  s.foldl (fun t i p => t.alter i fun old =>
    let new := saxpy m c p (old.getD ∅)
    if new.isEmpty then none else some new) acc

private structure Rule where
  lead : Mon
  coeff : Rat
  tail : Sparse
  proof : Proof

private structure Rules where
  -- Most rules eliminate a single variable.
  singleton : Std.TreeMap Nat Rule
  others : List Rule

private def Rules.insert (rs : Rules) (r : Rule) : Rules :=
  if let [i] := r.lead then {rs with singleton := rs.singleton.insert i r}
  else {rs with others := r :: rs.others}

private def Rules.find? (rs : Rules) (m : Mon) : Option (Rule × Mon) := do
  if let some r := m.findSome? (rs.singleton.get? ·) then
    return (r, ← divM? m r.lead)
  rs.others.findSome? fun r => (r, ·) <$> divM? m r.lead

/-- Reduce until either zero or irreducible leading monomial.
Descent: leading monomial (lex on exponent vectors, indexing
from largest of the finitely many variables involved). -/
private partial def reduce (rs : Rules) (a : Sparse) (pr : Proof) : Sparse × Proof :=
  if let some (m, c) := a.maxEntry? then
    if let some (r, q) := rs.find? m then
      let d := -c / r.coeff
      reduce rs (saxpy q d r.tail (a.erase m)) (saxpyProof q d r.proof pr)
    else (a, pr)
  else (a, pr)

/-- Process premises in order; reduce each as far as possible
using the rules so far. If nonzero, add as a new rule. -/
private def insertAll (hy : Tree (Exp Nat)) (rs : Rules) (path bit : Nat) : Rules :=
  match hy with
  | .nil => rs
  | .leaf p =>
    let proof : Proof := (∅ : Proof).insert path (update ∅ [] 1)
    let (s, pr) := reduce rs (expand p) proof
    if let some (m, c) := s.maxEntry? then rs.insert ⟨m, c, s.erase m, pr⟩
    else rs
  | .node l r =>
    insertAll r (insertAll l rs path (bit*2)) (path+bit) (bit*2)

/-! ### Encode certificates -/

private def literalExpr (c : Rat) : Expr :=
  mkApp3 (mkConst ``Lit.mk) (mkRawNatLit c.num.toNat)
    (mkRawNatLit (-c.num).toNat) (mkRawNatLit (c.den-1))

private partial def sumExpr (zero add : Name) (terms : List Expr) : Expr :=
  match terms with
  | [] => mkConst zero
  | [e] => e
  | _ =>
    let (l, r) := terms.splitAt (terms.length/2)
    mkApp2 (mkConst add) (sumExpr zero add l) (sumExpr zero add r)

private def polyExpr (s : Sparse) : Expr :=
  sumExpr ``Poly.zero ``Poly.add <| s.toList.map fun (m, c) =>
    let coeff := mkApp (mkConst ``Poly.coeff) (literalExpr c)
    m.foldr (fun i a => mkApp3 (mkConst ``Poly.node) (mkRawNatLit i) a (mkConst ``Poly.zero)) coeff

private def comboExpr (pr : Proof) : Expr :=
  sumExpr ``Combo.zero ``Combo.add <| pr.toList.map fun (i, s) =>
    mkApp2 (mkConst ``Combo.term) (mkRawNatLit i) (polyExpr s)

private def solveAll (rs : Rules) (goals : Tree (Exp Nat))
    (path : List Bool) : Except String Expr := do
  let α := mkConst ``Combo
  match goals with
  | .nil => return mkApp (mkConst ``Tree.nil) α
  | .leaf p =>
    let (rem, pr) := reduce rs (expand p) ∅
    unless rem.isEmpty do
      let lead := rem.maxEntry? |>.getD ([], 0)
      throw <| s!"polynomial reduction failed at goal path {path.reverse}: " ++
        s!"irreducible leading term {lead.2} * {lead.1}"
    return mkApp2 (mkConst ``Tree.leaf) α (comboExpr pr)
  | .node l r =>
    return mkApp3 (mkConst ``Tree.node) α
      (← solveAll rs l (false :: path)) (← solveAll rs r (true :: path))

private def solve (i : Input) : Except String Expr :=
  solveAll (insertAll i.hy ⟨∅, []⟩ 0 1) i.g []

/-! ### Tactic -/

open Lean.Elab.Tactic

/-- Prove a goal of polynomial consequence by reduction, using reflection. -/
scoped elab "poly_conseq" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  unless goal.isAppOfArity ``Proves 3 do throwError "expected Proves goal"
  let #[v, hy, g] := goal.getAppArgs | throwError "ill-formed Proves goal"
  let codec ← synthInstance (mkApp (mkConst ``Choices) v)
  let code ← instantiateMVars <| mkApp2 (mkConst ``Choices.encoder) v codec
  let problem := mkApp4 (mkConst ``input) v code hy g
  if problem.hasFVar || problem.hasMVar then throwError "expected closed problem"
  -- Standard compile-time evaluation at the fixed type Input,
  -- only to generate the certificate. evalExpr' is unsafe because
  -- we must ensure the type and its name match; here Input
  -- (monomorphic) and its own quoted name.
  let i ← unsafe evalExpr' Input ``Input problem
  let cert ← Lean.ofExcept (solve i)
  -- The expensive reduction verifying this reflexivity proof
  -- is left directly to the kernel.
  let pf := mkApp6 (mkConst ``reflect) v code hy g cert (← mkEqRefl (toExpr true))
  (← getMainGoal).assign pf
  replaceMainGoal []

end Tactic
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.PolyProof
