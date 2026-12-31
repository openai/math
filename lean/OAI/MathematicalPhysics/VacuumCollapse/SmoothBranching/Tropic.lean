module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow.Linear
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fast size arithmetic on ℝ

`tropic`: a restricted solver for **tropical** bounds with constants.
Most effective on nonnegative quantities with large factors to spare.
Use **`tropic [h₁,h₂,...]`** with explicit hints. For example:

```lean
example (x y H L : ℝ) (a : 1000000 ≤ H) (b : H^10000000 ≤ L)
    (d : 0 ≤ x) (e : y ≤ H * x) :
    H * x + 100 * y ≤ L * x := by
  tropic [a, b, d, e]
```

* Goals: `≤`, `<` (also `≥`, `>`) on ℝ, or `False`.
  Hints: proofs of comparisons, equalities on ℝ, and conjunctions of such.
* Real expressions: `*`, `/`, inverse, `^` literal natural power,
  `Real.sqrt`, `+`, `max`, numerals, decimal notation (keep literals
  reasonably small). Other expressions are atoms. Tries to use
  nonnegativity for norms and absolute values. No unfolding.
  Syntactic (use standard notation, instances and type `ℝ`);
  tries instance-transparency defeq for atoms with the same head.
* Incomplete, by design! Include positivity/nonnegativity hints.
  Doesn't reason with negatives: rules can typically operate
  with a signed quantity on the *lesser* side of bounds (and
  sums), but otherwise prefer all terms to be nonnegative. For
  example, if goal is `x ≤ B`, ensure `0 ≤ B` or `0 < x`
  can be propagated somehow. Handles zeros.
* Sums: `x+y` can cost **2 times** the max of the terms.
  Numeral bounds rounded in log₂ (typically to 1/64).
  Don't expect e.g. `x ≤ X`, `y ≤ Y` to give `x+y ≤ X+Y`
  without a slack factor; or exact arithmetic like
  `x ≤ 1 → 3*x ≤ 6/2` for `0 ≤ x`.
* Mechanism: `ugrow`'s LP backend (`Ultra.Grow.Linear`), on
  log-magnitudes. Branching for sums. Simpler rules; exact bounds,
  no budget losses. Forward propagation of positivity,
  triggering rules; no case splits on signs.
* Performance: useful for a lot of small bounds; still, keep inputs
  small. Branching can get expensive; especially avoid many sums.
  Definitional equality is used, so as elsewhere beware e.g.
  closed natural arithmetic on large numbers.
* Hooks for metaprogramming: `Tropic.prove`, `Tropic.evalWith`.
  Can supply extra hints via triggers on opaque atoms.

Other tactics may be more suited if you need e.g. additive
reasoning, NSA, powers with variable exponents or signed
comparisons. Cf. `ugrow`, `aprice`, `rarith`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tropic

set_option autoImplicit false

open Ultra
open Ultra.Grow (Le Tolerance Seq nil plus mul)

@[expose] public section
noncomputable section

def nn (x : ℝ) := 0 ≤ x
def pos (x : ℝ) := 0 < x

def product (x y : ℝ) := x * y
def inv (x : ℝ) := x⁻¹
def pow (x : ℝ) (n : ℕ) := x ^ n
def sum (x y : ℝ) := x + y
def sup (x y : ℝ) := max x y

/-- LP variable. Grow represents sequences; we only use constants. -/
def L (x : ℝ) : Seq := fun _ => Real.log x

local notation x:50 " ≪ₗ " y:50 => Le Tolerance.exact x y
local notation x:50 " ≗ₗ " y:50 => Le Tolerance.exact x y ∧ Le Tolerance.exact y x

lemma le_lp {a b : Seq} (h : ∀ i, a i ≤ b i) : a ≪ₗ b :=
  Ev.of_forall (h _)
lemma not_le_lp {a b : Seq} (h : ∀ i, b i < a i) : ¬ (a ≪ₗ b) :=
  ev_not.mp (.of_forall (not_le.mpr (h _)))
lemma eq_lp {a b : Seq} (h : ∀ i, a i = b i) : a ≗ₗ b :=
  ⟨le_lp fun i => (h i).le, le_lp fun i => (h i).ge⟩

/-! ### Forward rules -/

lemma weaken (x : ℝ) (h : pos x) : nn x := le_of_lt h

local notation x:50 " ◁ " y:50 =>
  (nn x → nn y) ∧ (pos x → pos y ∧ (L x ≪ₗ L y))
local notation x:50 " ◁ₛ " y:50 =>
  (nn x → pos y) ∧ (pos x → ¬ (L y ≪ₗ L x))

lemma ofLE (x y : ℝ) (h : x ≤ y) : x ◁ y :=
  ⟨fun a => le_trans a h, fun a => ⟨lt_of_lt_of_le a h, le_lp fun _ => Real.log_le_log a h⟩⟩
lemma ofLT (x y : ℝ) (h : x < y) : x ◁ₛ y :=
  ⟨fun a => lt_of_le_of_lt a h, fun a => not_le_lp fun _ => Real.log_lt_log a h⟩
lemma ofEQ (x y : ℝ) (h : x = y) : (x ◁ y) ∧ (y ◁ x) :=
  ⟨ofLE _ _ h.le, ofLE _ _ h.ge⟩
lemma goalLE (x y : ℝ) (h : ¬ x ≤ y) : y ◁ₛ x := ofLT _ _ (lt_of_not_ge h)
lemma goalLT (x y : ℝ) (h : ¬ x < y) : y ◁ x := ofLE _ _ (le_of_not_gt h)
lemma done (p : Prop) (h : ¬p → False) : p := Classical.byContradiction h

lemma prod_rev {x y : ℝ} (h : 0 < x * y) (h' : 0 ≤ x ∨ 0 ≤ y) : pos x ∧ pos y :=
  (mul_pos_iff.mp h).resolve_right fun a => h'.elim (not_le.mpr a.1) (not_le.mpr a.2)

lemma product_rule (x y : ℝ) :
    (nn x → nn y → nn (product x y)) ∧
    (pos x → pos y → pos (product x y)) ∧
    (pos (product x y) →
      (L (product x y) ≗ₗ plus (L x) (L y)) ∧
      (nn x → pos x ∧ pos y) ∧ (nn y → pos x ∧ pos y)) := by
  refine ⟨mul_nonneg, mul_pos, fun h => ⟨?_, fun hx => prod_rev h (.inl hx),
    fun hy => prod_rev h (.inr hy)⟩⟩
  change 0 < x * y at h
  exact eq_lp fun _ => Real.log_mul (left_ne_zero_of_mul h.ne') (right_ne_zero_of_mul h.ne')

lemma inv_rule (x : ℝ) :
    (nn x → nn (inv x)) ∧ (nn (inv x) → nn x) ∧
    (pos x → pos (inv x)) ∧ (pos (inv x) → pos x) ∧
    (plus (L x) (L (inv x)) ≗ₗ nil) :=
  ⟨inv_nonneg.mpr, inv_nonneg.mp, inv_pos.mpr, inv_pos.mp, eq_lp fun _ => by
    change Real.log x + Real.log x⁻¹ = 0
    rw [Real.log_inv, add_neg_cancel]⟩

lemma pow_rule (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (nn x → nn (pow x n)) ∧
    (pos x → pos (pow x n)) ∧
    (nn x → pos (pow x n) → pos x) ∧
    (L (pow x n) ≗ₗ mul n (L x)) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, fun h h' => ?_,
    eq_lp fun _ => Real.log_pow x n⟩
  have hn0 : n ≠ 0 := Nat.ne_zero_of_lt (Nat.le_of_ble_eq_true hn)
  exact lt_of_le_of_ne h (by rintro rfl; simp [pos, pow, hn0] at h')

lemma pow_zero_rule (x : ℝ) :
    pos (pow x (nat_lit 0)) ∧ (L (pow x (nat_lit 0)) ≗ₗ nil) := by
  change (0:ℝ) < x ^ 0 ∧ (L (x ^ 0) ≗ₗ nil)
  rw [pow_zero]
  exact ⟨zero_lt_one, eq_lp fun _ => Real.log_one⟩

lemma sqrt_rule (x : ℝ) :
    nn (Real.sqrt x) ∧
    (pos (Real.sqrt x) → pos x) ∧
    (pos x → pos (Real.sqrt x) ∧
      (plus (L (Real.sqrt x)) (L (Real.sqrt x)) ≗ₗ L x)) := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_pos.mp, fun h => ?_⟩
  have h' := Real.sqrt_pos.mpr h
  refine ⟨h', eq_lp fun _ => ?_⟩
  change Real.log _ + Real.log _ = Real.log x
  rw [← Real.log_mul h'.ne' h'.ne', Real.mul_self_sqrt (le_of_lt h)]

lemma sup_rule (x y : ℝ) :
    (x ◁ sup x y) ∧ (y ◁ sup x y) ∧
    (pos (sup x y) →
      (pos x ∧ (L (sup x y) ≪ₗ L x)) ∨ (pos y ∧ (L (sup x y) ≪ₗ L y))) :=
  ⟨ofLE _ _ (le_max_left ..), ofLE _ _ (le_max_right ..), fun h =>
    (max_choice x y).imp (fun hx => (ofLE _ _ hx.le).2 h) (fun hy => (ofLE _ _ hy.le).2 h)⟩

def B : Seq := L 2

lemma Bpos : ¬ (B ≪ₗ nil) := not_le_lp fun _ => Real.log_pos one_lt_two

lemma via_half {z x : ℝ} (hz : pos z) (hx : z ≤ x + x) :
    pos x ∧ (L z ≪ₗ plus B (L x)) := by
  rw [← two_mul] at hx
  have h := pos_of_mul_pos_right (lt_of_lt_of_le hz hx) zero_le_two
  exact ⟨h, le_lp fun _ =>
    (Real.log_le_log hz hx).trans_eq (Real.log_mul two_ne_zero h.ne')⟩

lemma sum_rule (x y : ℝ) :
    (nn x → (y ◁ sum x y)) ∧ (nn y → (x ◁ sum x y)) ∧
    (pos x → (y ◁ₛ sum x y)) ∧ (pos y → (x ◁ₛ sum x y)) ∧
    (pos (sum x y) →
      (pos x ∧ (L (sum x y) ≪ₗ plus B (L x))) ∨
      (pos y ∧ (L (sum x y) ≪ₗ plus B (L y)))) :=
  ⟨fun h => ofLE _ _ (le_add_of_nonneg_left h), fun h => ofLE _ _ (le_add_of_nonneg_right h),
   fun h => ofLT _ _ (lt_add_of_pos_left _ h), fun h => ofLT _ _ (lt_add_of_pos_right _ h),
   fun h => (le_total y x).imp (fun e => via_half h (add_le_add le_rfl e))
     (fun e => via_half h (add_le_add e le_rfl))⟩

/-! ### Literals -/

def zero : ℝ := 0
def one : ℝ := 1
def num (p : ℕ) : ℝ := p
def sci (m : ℕ) (b : Bool) (d : ℕ) : ℝ := OfScientific.ofScientific m b d

lemma zero_rule : nn zero ∧ (pos zero → False) := ⟨le_rfl, lt_irrefl _⟩
lemma one_rule : pos one ∧ (L one ≗ₗ nil) := ⟨zero_lt_one, eq_lp fun _ => Real.log_one⟩

def enc (x : ℝ) (p q : ℕ) := x = p / (q : ℝ) ∧ 0 < (q : ℝ)

lemma num_enc (p : ℕ) : enc (num p) p 1 := by simp [enc, num]
lemma dec_enc (m d : ℕ) : enc (sci m true d) m (10 ^ d) := by
  simp [enc, sci, NNRatCast.ofScientific_eq_ite, pow_pos]
lemma shift_enc (m d : ℕ) : enc (sci m false d) (m * 10 ^ d) 1 := by
  simp [enc, sci, NNRatCast.ofScientific_eq_ite]

lemma rflBool : true = true := rfl

lemma enc_zero (x : ℝ) (q : ℕ) (h : enc x 0 q) : nn x ∧ (pos x → False) := by
  rw [h.1, Nat.cast_zero, zero_div]
  exact zero_rule

/-- Kernel certificate for enclosing the logarithm, in a range
`[(l-e)/n,(u-e)/n]` in base 2. -/
lemma enc_rule (x : ℝ) (p q n e l u : ℕ) (h : enc x p q)
    (hp : Nat.ble 1 p = true)
    (hl : Nat.ble (2 ^ l * q ^ n) (2 ^ e * p ^ n) = true)
    (hu : Nat.ble (2 ^ e * p ^ n) (2 ^ u * q ^ n) = true) :
    pos x ∧ (mul l B ≪ₗ plus (mul e B) (mul n (L x))) ∧
    (plus (mul e B) (mul n (L x)) ≪ₗ mul u B) := by
  have hp' := Nat.le_of_ble_eq_true hp
  have hx : 0 < x := h.1.symm ▸ div_pos (Nat.cast_pos.mpr hp') h.2
  have key : Real.log (2 ^ e * (p : ℝ)^n / q^n) =
      e * Real.log 2 + n * Real.log x := by
    rw [mul_div_assoc, ← div_pow, ← h.1,
      Real.log_mul (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hx.ne'),
      Real.log_pow, Real.log_pow]
  have h1 : (2:ℝ)^l ≤ 2 ^ e * p ^ n / q ^ n := by
    apply (le_div_iff₀ (pow_pos h.2 _)).mpr
    exact_mod_cast Nat.le_of_ble_eq_true hl
  have h2 : 2 ^ e * p ^ n / q ^ n ≤ (2:ℝ)^u := by
    apply (div_le_iff₀ (pow_pos h.2 _)).mpr
    exact_mod_cast Nat.le_of_ble_eq_true hu
  have a := Real.log_le_log (pow_pos zero_lt_two _) h1
  have b := Real.log_le_log ((pow_pos zero_lt_two _).trans_le h1) h2
  rw [key, Real.log_pow] at a b
  exact ⟨hx, le_lp fun _ => a, le_lp fun _ => b⟩

lemma abs_hint (x : ℝ) : 0 ≤ |x| := abs_nonneg x

end
end

meta section

open Lean Meta Ultra.Grow

/-! ### Parse positive-tropical fragment -/

structure State where
  cached : Std.HashMap Expr Expr := {}
  atoms : Array Expr := #[]
  seen : Std.HashSet Expr := {}
  rules : Array Rule := #[]

abbrev M := StateRefT State MetaM

def rule (name : Name) (args : Array Expr) : M Unit := do
  let proof := call name args
  let type ← inferType proof
  modify fun s => { s with rules := s.rules.push ⟨type, proof, 0⟩ }

def learn (x : Expr) (facts : M Unit) : M Expr := do
  unless (← get).seen.contains x do
    if (← get).seen.size > 400 then throwError "tropic: too many expressions"
    modify fun s => { s with seen := s.seen.insert x }
    rule ``weaken #[x]
    facts
  return x

def rflTrue := mkConst ``rflBool
def lit := mkRawNatLit

def literal (x : Expr) (p q : Nat) (enc : Expr) : M Expr := learn x do
  if p == 0 then rule ``enc_zero #[x, lit q, enc]; return
  let n := min 64 (max 1 (4096 / ((max p q).log2 + 1)))
  let left := p ^ n
  let right := q ^ n
  let e := if p < q then right.log2 + 1 - left.log2 else 0
  let shifted := 2 ^ e * left
  let l := (shifted / right).log2
  let u := if 2 ^ l * right == shifted then l else l+1
  rule ``enc_rule #[x, lit p, lit q, lit n, lit e, lit l, lit u, enc,
    rflTrue, rflTrue, rflTrue]

def numeral (p : Nat) : M Expr :=
  if p == 0 then learn (mkConst ``zero) (rule ``zero_rule #[])
  else if p == 1 then learn (mkConst ``one) (rule ``one_rule #[])
  else literal (call ``Tropic.num #[lit p]) p 1 (call ``num_enc #[lit p])

def decimal (m : Nat) (b : Bool) (d : Nat) : M Expr :=
  let x := call ``sci #[lit m, toExpr b, lit d]
  if b then literal x m (10 ^ d) (call ``dec_enc #[lit m, lit d])
  else literal x (m * 10 ^ d) 1 (call ``shift_enc #[lit m, lit d])

def power (x : Expr) (n : Nat) : M Expr :=
  learn (call ``Tropic.pow #[x, lit n]) <|
    if n == 0 then rule ``pow_zero_rule #[x]
    else rule ``pow_rule #[x, lit n, rflTrue]

def atomic (x : Expr) : M Expr := do
  for a in (← get).atoms do
    if a.getAppFn == x.getAppFn then
      if ← withImplicit <| isDefEqGuarded x a then return a
  modify fun s => { s with atoms := s.atoms.push x }
  learn x (pure ())

def node (name lemmaName : Name) (args : Array Expr) : M Expr :=
  learn (call name args) (rule lemmaName args)

def real (a : Expr) := a.isConstOf ``Real

partial def parse (e : Expr) : M Expr := do
  let e := e.headBeta.consumeMData
  if let some x := (← get).cached[e]? then return x
  let x ← withIncRecDepth <| process e
  modify fun s => { s with cached := s.cached.insert e x }
  return x
where
  process (e : Expr) : M Expr := do
    let prod := node ``product ``product_rule
    let inv := node ``Tropic.inv ``inv_rule
    match_expr e with
    | OfNat.ofNat _ n _ =>
      if let some n := n.rawNatLit? then
        if n.log2 < 4096 then return ← numeral n
    | OfScientific.ofScientific _ _ m b d =>
      if let (some m, some d) := (m.rawNatLit?, d.rawNatLit?) then
        if m.log2 < 4096 && d < 200 then
          if b.isConstOf ``Bool.true then return ← decimal m true d
          if b.isConstOf ``Bool.false then return ← decimal m false d
    | HMul.hMul a b _ _ x y =>
      if real a && real b then return ← prod #[← parse x, ← parse y]
    | Inv.inv _ _ x => return ← inv #[← parse x]
    | HDiv.hDiv a b _ _ x y =>
      if real a && real b then return ← prod #[← parse x, ← inv #[← parse y]]
    | HPow.hPow a b _ _ x y =>
      if real a && b.isConstOf ``Nat then
        if let some n := y.nat? then return ← power (← parse x) n
    | Real.sqrt x => return ← node ``Real.sqrt ``sqrt_rule #[← parse x]
    | HAdd.hAdd a b _ _ x y =>
      if real a && real b then
        return ← node ``sum ``sum_rule #[← parse x, ← parse y]
    | Max.max _ _ x y => return ← node ``Tropic.sup ``sup_rule #[← parse x, ← parse y]
    | _ => pure ()
    atomic e

def addCmp (name : Name) (t h a x y : Expr) (goal : Bool) : M Unit := do
  unless real a do throwError "tropic: expected comparison on ℝ"
  let x ← parse x
  let y ← parse y
  let expected := (← inferType (call name #[x, y])).bindingDomain!
  unless ← isDefEqGuarded expected (if goal then mkNot t else t) do
    throwError "tropic: failed to match instances in{indentExpr t}"
  rule name #[x, y, h]

partial def input (t h : Expr) (goal : Bool) : M Unit := withIncRecDepth do
  let le := if goal then ``goalLE else ``ofLE
  let lt := if goal then ``goalLT else ``ofLT
  match_expr t.headBeta.consumeMData with
  | LE.le a _ x y => return ← addCmp le t h a x y goal
  | GE.ge a _ x y => return ← addCmp le t h a y x goal
  | LT.lt a _ x y => return ← addCmp lt t h a x y goal
  | GT.gt a _ x y => return ← addCmp lt t h a y x goal
  | False => if goal then return
  | Eq a x y => if !goal then return ← addCmp ``ofEQ t h a x y false
  | And p q =>
    if !goal then
      input p (.proj ``And 0 h) false
      input q (.proj ``And 1 h) false
      return
  | _ => pure ()
  throwError "tropic: unexpected input{indentExpr t}"

def hyp (h : Expr) : M Unit := do
  let h ← instantiateMVars h
  input (← instantiateMVars (← inferType h)) h false

/-- Extra hints for each opaque real atom encountered. Return
well-typed proofs. Take care to avoid looping. -/
public abbrev Hook := Expr → MetaM (Array Expr)

def extras (hook : Hook) : M Unit := do
  let mut i := 0
  repeat
    let some a := (← get).atoms[i]? | break
    checkSystem "tropic"
    if a.isAppOfArity ``abs 4 then
      hyp (call ``abs_hint #[a.appArg!])
    if a.isAppOfArity ``Norm.norm 3 then
      if let some h ← (observing? (mkAppM ``norm_nonneg #[a.appArg!]) : MetaM _) then
        hyp h
    for h in ← hook a do hyp h
    i := i+1

/-- Backend: prove the target proposition using well-typed hints. -/
public def prove (target : Expr) (hs : Array Expr) (hook : Hook := fun _ => pure #[]) :
    MetaM Expr := do
  let target ← instantiateMVars target
  unless ← isProp target do throwError "tropic: expected a proposition"
  withLocalDeclD `hn (mkNot target) fun hn => withNewMCtxDepth do
    let (_, s) ← StateRefT'.run (m := MetaM) (s := ({} : State)) do
      rule ``Bpos #[]
      for h in hs do hyp h
      input target hn true
      extras hook
    let cmp : Compare := fun b _ => some (call ``Tolerance.sub_self #[b])
    let pf ← solve cmp s.rules
    return call ``done #[target, ← mkLambdaFVars #[hn] pf]

open Elab Tactic

public def evalWith (hook : Hook) (hs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `tropic fun t _ => do
    let hints ← hs.mapM fun h => elabTerm h none
    prove t hints hook

/-- Try tropical size arithmetic with explicit hints. -/
scoped elab &"tropic" "[" hs:term,* "]" : tactic => evalWith (fun _ => pure #[]) hs.getElems

end

example (x y H L : ℝ) (a : 1000000 ≤ H)
    (b : H^10000000 ≤ L)
    (d : 0 ≤ x) (e : y ≤ H * x) :
    H * x + 100 * y ≤ L * x := by
  tropic [a, b, d, e]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tropic
