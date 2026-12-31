module

public import OAI.MathematicalPhysics.NewtonianGravity.Est.Cert
public import Mathlib.Analysis.InnerProductSpace.Basic
meta import Mathlib.Util.ElabWithoutMVars

/-!
# `est`: a tactic for real arithmetic and estimates

See tactic docstring below.

* Algorithm: `OAI.MathematicalPhysics.NewtonianGravity.Est.Solver.EstSolver`, using also `OAI.MathematicalPhysics.NewtonianGravity.LP`.
* Real polynomial normalization: `OAI.MathematicalPhysics.NewtonianGravity.Est.Ring`.
* Connecting these and building kernel proofs: `OAI.MathematicalPhysics.NewtonianGravity.Est.Cert`.
* This file: front-end, including the heuristics about which extra inequalities and
  case splits to feed the solver. It also parses the expressions and ring-normalizes
  them, distributing inverses into products on the way.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Est

/-! ### Lemmas used in processing the inputs -/

namespace Facts
@[expose] public section
noncomputable section

lemma one : (0 : ℝ) < 1 := zero_lt_one

lemma le (x y : ℝ) (h : x ≤ y) : 0 ≤ y - x := sub_nonneg.mpr h
lemma lt (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h
lemma nle (x y : ℝ) (h : ¬ x ≤ y) : 0 < x - y := lt _ _ (not_le.mp h)
lemma nlt (x y : ℝ) (h : ¬ x < y) : 0 ≤ x - y := le _ _ (not_lt.mp h)
lemma eq (x y : ℝ) (h : x = y) : x - y = 0 := sub_eq_zero.mpr h
lemma ne (x y : ℝ) (h : x ≠ y) : 0 < y - x ∨ 0 < x - y :=
  (lt_or_gt_of_ne h).imp (lt x y) (lt y x)
lemma nn (P : Prop) (h : ¬ ¬ P) : P := not_not.mp h

lemma sciTrue (m e : ℕ) :
    (OfScientific.ofScientific m true e : ℝ) = m / (↑((10 : ℕ) ^ e) : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat]

lemma sciFalse (m e : ℕ) :
    (OfScientific.ofScientific m false e : ℝ) = (↑(m * (10 : ℕ) ^ e) : ℝ) := by
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_right Bool.false_ne_true]
  simp

lemma pow1 (x : ℝ) : x ^ 1 = x := pow_one x
lemma pow0 (x : ℝ) : x ^ 0 = 1 := pow_zero x
lemma evenPow (x : ℝ) (n : ℕ) : x ^ (n + n) = x ^ n * x ^ n := pow_add _ _ _
lemma succPow (x : ℝ) (n : ℕ) : x ^ (n + 1) = x ^ n * x := pow_succ _ _

lemma div (x y : ℝ) : x / y = x * y⁻¹ := div_eq_mul_inv x y
lemma invDiv (x y : ℝ) : (x / y)⁻¹ = x⁻¹ * y := by rw [inv_div, div, mul_comm]
lemma invInv (x : ℝ) : x⁻¹⁻¹ = x := inv_inv x
lemma invMul (x y : ℝ) : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by rw [mul_inv_rev, mul_comm]
lemma invNeg (x : ℝ) : (-x)⁻¹ = -x⁻¹ := neg_inv.symm
lemma invPow (x : ℝ) (n : ℕ) : (x ^ n)⁻¹ = x⁻¹ ^ n := (inv_pow x n).symm

lemma inv1 (x : ℝ) : x = 0 ∨ x * x⁻¹ - 1 = 0 :=
  (em _).imp id fun h => eq _ _ (mul_inv_cancel₀ h)

lemma inv2 (x : ℝ) : x⁻¹ = 0 ∨ x * x⁻¹ - 1 = 0 :=
  (inv1 x).imp (by rintro rfl; exact inv_zero) id

lemma inv3 (x : ℝ) : 0 ≤ -x ∨ 0 < x⁻¹ :=
  (le_or_gt x 0).imp neg_nonneg.mpr inv_pos.mpr

lemma inv4 (x : ℝ) : 0 ≤ x ∨ 0 < -x⁻¹ :=
  (le_or_gt 0 x).imp id fun h => neg_pos.mpr (inv_neg''.mpr h)

def mx (x y : ℝ) := max x y

lemma max1 (x y : ℝ) : 0 ≤ mx x y - x := le _ _ (le_max_left _ _)
lemma max2 (x y : ℝ) : 0 ≤ mx x y - y := le _ _ (le_max_right _ _)
lemma max3 (x y : ℝ) : mx x y - x = 0 ∨ mx x y - y = 0 :=
  (max_choice x y).imp (eq _ _) (eq _ _)
lemma maxL (x y : ℝ) : mx x y - x = 0 ∨ 0 < y - x :=
  (le_or_gt y x).imp (fun h => eq _ _ (max_eq_left h)) (lt _ _)
lemma maxR (x y : ℝ) : mx x y - y = 0 ∨ 0 < x - y :=
  (le_or_gt x y).imp (fun h => eq _ _ (max_eq_right h)) (lt _ _)
lemma minEq (x y : ℝ) : min x y = -mx (-x) (-y) := by
  unfold mx
  rcases le_total x y with h|h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
lemma absEq (x : ℝ) : |x| = mx x (-x) := abs_eq_max_neg
lemma normEq (x : ℝ) : ‖x‖ = mx x (-x) := (Real.norm_eq_abs _).trans (absEq x)

lemma sqrt1 (x : ℝ) : 0 ≤ √x := Real.sqrt_nonneg x
lemma sqrt2 (x : ℝ) : 0 ≤ √x * √x - x := by
  rcases le_total x 0 with h|h
  · exact le _ _ (h.trans (mul_self_nonneg _))
  · exact le _ _ (Real.mul_self_sqrt h).ge

lemma sqrt3 (x : ℝ) : 0 < -x ∨ √x * √x - x = 0 :=
  (lt_or_ge x 0).imp neg_pos.mpr fun h => eq _ _ (Real.mul_self_sqrt h)

lemma sqrt4 (x : ℝ) : √x = 0 ∨ √x * √x - x = 0 := by
  exact (le_total x 0).imp Real.sqrt_eq_zero_of_nonpos fun h => eq _ _ (Real.mul_self_sqrt h)

lemma castNonneg (n : ℕ) : 0 ≤ (n : ℝ) := Nat.cast_nonneg _

variable {E : Type*} [SeminormedAddCommGroup E]

lemma normAdd (x y : E) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ ∧ ‖x‖ ≤ ‖x + y‖ + ‖y‖ ∧ ‖y‖ ≤ ‖x + y‖ + ‖x‖ :=
  ⟨norm_add_le _ _,
   by simpa only [add_sub_cancel_right] using norm_sub_le (x + y) y,
   by simpa only [add_sub_cancel_left] using norm_sub_le (x + y) x⟩

lemma normSub (x y : E) :
    ‖x - y‖ ≤ ‖x‖ + ‖y‖ ∧ ‖x‖ ≤ ‖x - y‖ + ‖y‖ ∧ ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using normAdd x (-y)

lemma innerBound [InnerProductSpace ℝ E] (x y : E) :
    -(‖x‖ * ‖y‖) ≤ inner ℝ x y ∧ inner ℝ x y ≤ ‖x‖ * ‖y‖ :=
  abs_le.mp (abs_real_inner_le_norm _ _)

end
end
end Facts

open Lean Meta
open Emit

meta section

/-- Options for `est`. -/
public structure Config where
  /-- Resource limit for proof search, in heuristic units. -/
  limit : Nat := 20000
  /-- Unfold let-bound variables when parsing arithmetic. -/
  zeta : Bool := false
  /-- Try harder (and dearer) definitional equality checks to identify atoms. -/
  full : Bool := false
  /-- Include some facts on norms etc. -/
  enrich : Bool := true
deriving Inhabited

private structure State extends Input where
  cfg : Config
  cache : Std.HashMap (Bool × Expr) RN := {}

private abbrev M := StateT State MetaM

private def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

private def unit (r : LP.Rel) (x : RN) (pf : Expr) : M Unit :=
  modify fun s => { s with units := s.units.push ⟨⟨r, x⟩, pf⟩ }

private def clause (a b : Claim) (pf : Expr) : M Unit :=
  modify fun s => { s with clauses := s.clauses.push ⟨a, b, pf⟩ }

/-! ### Arithmetic -/

-- Oversize expression guards: just precautions, not guarantees
private def weight : RN.NF → Nat
  | .coeff q _ => if q.num.natAbs.log2 + q.den.log2 > 32768 then 4096 else 1
  | .cons _ _ _ a b _ => weight a + weight b

private def mul (x y : RN) : M RN := do
  let m := weight x.nf
  let n := weight y.nf
  if m + n > 1024 || m * n > 16384 then throwError "polynomial product too big"

  if m > 1 && n > 1 then
    modify fun s => { s with factors := s.factors.push (x, y) }
  return x.mul y

private partial def pow (x : RN) (n : Nat) : M RN := do
  let e := app ``RingCert.pow #[x.raw, mkRawNatLit n]
  if n == 0 then return RN.one.replace e (app ``Facts.pow0 #[x.raw])
  if n == 1 then return x.replace e (app ``Facts.pow1 #[x.raw])
  if n % 2 == 0 then
    let y ← pow x (n / 2)
    return (← mul y y).replace e (app ``Facts.evenPow #[x.raw, mkRawNatLit (n / 2)])
  return (← mul (← pow x (n - 1)) x).replace e
    (app ``Facts.succPow #[x.raw, mkRawNatLit (n - 1)])

private def isReal (α : Expr) : MetaM Bool :=
  withReducibleAndInstances <| isDefEq α (mkConst ``Real)

private def atom (e : Expr) : M RN := do
  let { atoms, cfg, .. } ← get
  let f := e.getAppFn
  for a in atoms, i in [:atoms.size] do
    if a == e then return RN.atom i a
  for a in atoms, i in [:atoms.size] do
    if !cfg.full && f != a.getAppFn then continue
    if ← withTransparency (if cfg.full then .default else .reducible) (isDefEq a e) then
      return { RN.atom i a with raw := e }
  modify fun s => { s with atoms := atoms.push e }
  return RN.atom atoms.size e

private def invRaw (e : Expr) := app ``RingCert.inv #[e]

private def inv (x : RN) : M RN := do
  if x.constant?.isSome then return x.invConst
  let y ← atom (invRaw x.raw)
  let c : Claim := ⟨.eq, (← mul x y).sub .one⟩
  clause ⟨.eq, x⟩ c (app ``Facts.inv1 #[x.raw])
  clause ⟨.eq, y⟩ c (app ``Facts.inv2 #[x.raw])
  clause ⟨.ge, x.neg⟩ ⟨.gt, y⟩ (app ``Facts.inv3 #[x.raw])
  clause ⟨.ge, x⟩ ⟨.gt, y.neg⟩ (app ``Facts.inv4 #[x.raw])
  return y

private def mx (x y : RN) : M RN := do
  let a := #[x.raw, y.raw]
  let u ← atom (app ``Facts.mx a)
  let p := u.sub x
  let q := u.sub y
  unit .ge p (app ``Facts.max1 a)
  unit .ge q (app ``Facts.max2 a)
  clause ⟨.eq, p⟩ ⟨.eq, q⟩ (app ``Facts.max3 a)
  let l : Clause := ⟨⟨.eq, p⟩, ⟨.gt, y.sub x⟩, app ``Facts.maxL a⟩
  let r : Clause := ⟨⟨.eq, q⟩, ⟨.gt, x.sub y⟩, app ``Facts.maxR a⟩
  modify fun s => { s with extras := (s.extras.push l).push r }
  return u

private def sqrt (x : RN) : M RN := do
  let a := #[x.raw]
  let s ← atom (app ``Real.sqrt a)
  let p := (← mul s s).sub x
  unit .ge s (app ``Facts.sqrt1 a)
  unit .ge p (app ``Facts.sqrt2 a)
  clause ⟨.gt, x.neg⟩ ⟨.eq, p⟩ (app ``Facts.sqrt3 a)
  clause ⟨.eq, s⟩ ⟨.eq, p⟩ (app ``Facts.sqrt4 a)
  return s

/-! ### Parsing -/

private partial def head (e : Expr) : M Expr := do
  let f := e.getAppFn
  match f with
  | .mdata _ g => head (mkAppN g e.getAppArgs)
  | .letE _ _ v b _ => head (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .lam .. => if e.isApp then head e.headBeta else return e
  | .fvar id =>
    if (← get).cfg.zeta then
      if let some v := (← id.getDecl).value? then
        return ← head (mkAppN (← instantiateMVars v) e.getAppArgs)
    return e
  | _ => return e

private def natLit (e : Expr) : Option Nat :=
  let e := e.consumeMData
  e.rawNatLit? <|> e.nat?

private def sci (e m b k : Expr) : Option RN := do
  let a ← natLit m
  let n ← natLit k
  if n > 4096 then return ← none
  if b.isConstOf ``Bool.true then
    return ((RN.natCast a).divConst (.natCast (10 ^ n))).replace e
      (app ``Facts.sciTrue #[m, k])
  if b.isConstOf ``Bool.false then
    return (RN.natCast (a * 10 ^ n)).replace e (app ``Facts.sciFalse #[m, k])
  none

private def basic (parse : Expr → M RN) (e : Expr) : M RN := do
  match_expr e with
  | HAdd.hAdd α β _ _ x y =>
    if ← isReal α <&&> isReal β then return (← parse x).add (← parse y)
  | Add.add _ _ x y => return (← parse x).add (← parse y)
  | HSub.hSub α β _ _ x y =>
    if ← isReal α <&&> isReal β then return (← parse x).sub (← parse y)
  | Sub.sub _ _ x y => return (← parse x).sub (← parse y)
  | OfNat.ofNat _ n _ =>
    if let some k := natLit n then return .natLit k
  | Zero.zero _ _ => return .zero
  | One.one _ _ => return .one
  | Nat.cast _ _ n =>
    if let some k := natLit n then return .natCast k
    let x ← atom e
    unit .ge x (app ``Facts.castNonneg #[n])
    return x
  | Int.cast _ _ n =>
    if let some k := n.int? then return .intCast k
  | OfScientific.ofScientific _ _ m b k =>
    if let some x := sci e m b k then return x
  | Max.max _ _ x y => return ← mx (← parse x) (← parse y)
  | Min.min _ _ x y =>
    let r ← mx (← parse x).neg (← parse y).neg
    return r.neg.replace e (app ``Facts.minEq #[x, y])
  | abs _ _ _ x =>
    let r ← parse x
    return (← mx r r.neg).replace e (app ``Facts.absEq #[x])
  | Norm.norm α _ x =>
    if ← isReal α then
      let r ← parse x
      return (← mx r r.neg).replace e (app ``Facts.normEq #[x])
  | Real.sqrt x => return ← sqrt (← parse x)
  | _ => pure ()
  atom e

/-- Also parses the inverse, distributing it into products syntactically. -/
private def step (parse : Bool → Expr → M RN) (iv : Bool) (e : Expr) : M RN := do
  let flip (n : Name) (args : Array Expr) (x : RN) :=
    if iv then x.replace (invRaw e) (app n args) else x
  let times (x y : Expr) := do
    return flip ``Facts.invMul #[x, y] (← mul (← parse iv x) (← parse iv y))
  let divide (x y : Expr) := do
    let r ← mul (← parse iv x) (← parse (!iv) y)
    return if iv then r.replace (invRaw e) (app ``Facts.invDiv #[x, y])
      else r.replace e (app ``Facts.div #[x, y])
  match_expr e with
  | Neg.neg _ _ x =>
    return flip ``Facts.invNeg #[x] (← parse iv x).neg
  | Inv.inv _ _ x =>
    return flip ``Facts.invInv #[x] (← parse (!iv) x)
  | HMul.hMul α β _ _ x y =>
    if ← isReal α <&&> isReal β then return ← times x y
  | Mul.mul _ _ x y => return ← times x y
  | HDiv.hDiv α β _ _ x y =>
    if ← isReal α <&&> isReal β then return ← divide x y
  | Div.div _ _ x y => return ← divide x y
  | HSMul.hSMul α β _ _ x y =>
    if ← isReal α <&&> isReal β then return ← times x y
  | HPow.hPow α β _ _ x k =>
    if β.isConstOf ``Nat then
      if let some n := natLit k then
        if n ≤ 1000000 && (← isReal α) then
          return flip ``Facts.invPow #[x, k] (← pow (← parse iv x) n)
  | _ => pure ()
  if iv then inv (← parse false e)
  else basic (parse false) e

private partial def parse (iv : Bool) (e : Expr) : M RN := do
  let e ← head e
  if let some r := (← get).cache[(iv, e)]? then return r
  let r ← step parse iv e
  if weight r.nf > 1024 then throwError "polynomial too big"
  let r := { r with raw := if iv then invRaw e else e }
  modify fun s => { s with cache := s.cache.insert (iv, e) r }
  return r

/-- Add an assumption. `h` proves `p` or (with `neg`) its negation. -/
private partial def ingest (h p : Expr) (neg := false) : M Unit := do
  let p ← head p
  let mustReal (α : Expr) : M Unit := do
    unless ← isReal α do throwError "expected real comparison: {p}"
  let ineq (α x y : Expr) (strict : Bool) : M Unit := do
    mustReal α
    let a ← parse false x
    let b ← parse false y
    if neg then
      if strict then unit .ge (a.sub b) (app ``Facts.nlt #[x, y, h])
      else unit .gt (a.sub b) (app ``Facts.nle #[x, y, h])
    else
      if strict then unit .gt (b.sub a) (app ``Facts.lt #[x, y, h])
      else unit .ge (b.sub a) (app ``Facts.le #[x, y, h])
  let flip (q : Expr) : M Unit :=
    if neg then ingest (app ``Facts.nn #[q, h]) q false
    else ingest h q true
  match_expr p with
  | LE.le α _ x y => return ← ineq α x y false
  | LT.lt α _ x y => return ← ineq α x y true
  | GE.ge α _ x y => return ← ineq α y x false
  | GT.gt α _ x y => return ← ineq α y x true

  | Eq α x y =>
    mustReal α
    let a ← parse false x
    let b ← parse false y
    if neg then
      return ← clause ⟨.gt, b.sub a⟩ ⟨.gt, a.sub b⟩ (app ``Facts.ne #[x, y, h])
    return ← unit .eq (a.sub b) (app ``Facts.eq #[x, y, h])
  | Ne _ x y => return ← flip (← mkEq x y)
  | Not q => return ← flip q
  | And a b =>
    if !neg then
      ingest (app ``And.left #[a, b, h]) a false
      return ← ingest (app ``And.right #[a, b, h]) b false
  | _ => pure ()
  throwError "expected real comparison: {p}"


/-! ### Extra facts -/

-- These don't need special proof generation: apply a lemma and feed the result to
-- the same parser. Thus it isn't crucial that the trigger appearance reappears
-- (e.g., if instance synthesis doesn't match).
private def addLemma (n : Name) (args : Array Expr) : M Unit := do
  if let some h ← (observing? (mkAppM n args) : MetaM (Option Expr)) then
    ingest h (← inferType h)

private def enrich (e : Expr) : M Unit := do
  match_expr e with
  | Norm.norm _ _ a =>
    addLemma ``norm_nonneg #[a]
    match_expr ← head a with
    | Neg.neg _ _ x => addLemma ``norm_neg #[x]
    | HAdd.hAdd _ _ _ _ x y => addLemma ``Facts.normAdd #[x, y]
    | HSub.hSub _ _ _ _ x y => addLemma ``Facts.normSub #[x, y]
    | HSMul.hSMul _ _ _ _ x y => addLemma ``norm_smul #[x, y]
    | _ => pure ()
  | Inner.inner _ _ _ x y =>
    if x == y then addLemma ``real_inner_self_eq_norm_sq #[x]
    else addLemma ``Facts.innerBound #[x, y]
  | Dist.dist _ _ x y => addLemma ``dist_eq_norm #[x, y]
  | NNReal.toReal x => addLemma ``NNReal.coe_nonneg #[x]
  | _ => pure ()

private def enrichAll : M Unit := do
  let mut i := 0
  while i < (← get).atoms.size do
    if i ≥ 1024 then throwError "too many atoms"
    enrich (← get).atoms[i]!
    i := i + 1

/-! ### Driver -/

initialize registerTraceClass `est

private def refute (cfg : Config) (hs : Array Expr) : MetaM Expr := do
  let m : M Unit := do
    unit .gt .one (mkConst ``Facts.one)
    for h in hs do
      ingest h (← instantiateMVars (← inferType h))
    if cfg.enrich then enrichAll
  let (_, s) ← m.run { cfg }
  trace[est] "atoms:{indentD <| .ofList <| s.atoms.toList.map (fun e => m!"\n{e}")}"
  let p ← match problem s.toInput with
  | .error msg => throwError "est: {msg}"
  | .ok p => pure p
  trace[est] "{p.units.size} unit constraints, {p.clauses.size} disjunctions"
  let r := Solver.solve p cfg.limit
  trace[est] "{repr r.stats}"
  match r.outcome with
  | .ok cert => proof s.toInput cert
  | .error msg => throwError "est: {msg}"

/-- Like `est [hs]` on a goal with given type. -/
public def prove (cfg : Config) (type : Expr) (hs : Array Expr) : MetaM Expr :=
  withNewMCtxDepth do
    let type ← instantiateMVars type
    let hs ← hs.mapM instantiateMVars
    if type.consumeMData.headBeta.consumeMData.isConstOf ``False then return ← refute cfg hs
    unless ← isProp type do throwError "expected proposition"
    withLocalDeclD `h (mkNot type) fun h => do
      let e ← refute cfg (hs.push h)
      return app ``Classical.byContradiction #[type, ← mkLambdaFVars #[h] e]

open Lean.Elab Tactic

declare_config_elab elabConfig Config

public section
open Lean.Parser.Tactic
/--
`est [h₁, ..., hₙ]` proves inequalities and equalities on `ℝ`. Like
`linarith only [h₁, ..., hₙ]` (explicit facts; `est` means `est []`).

Useful for estimates: can often do in one fast step what would usually involve
a mix of `nlinarith`, `positivity`, `ring`, `gcongr`, `field_simp`, etc.

Scope (all heuristic, not a decision procedure):

* Comparisons `=`, `≤`, `<`, `≥`, `>`, `≠`, their negations. Also accepts `And`
  of such hypotheses; goal may also be `False`.
* Ordinary `ℝ` arithmetic (+ - * /, literal natural powers up to a bound; also decimal
  literals), and `|.|`, min/max, `Real.sqrt`. Other expressions are atoms.
* Non-linear reasoning aims especially for:
  * positivity and monotonicity estimates
  * linear combinations of polynomial relations and products (including higher degrees)
  * cancellation and division.
* Adds a few facts automatically. For instance:
  * Norm nonnegativity; triangle inequalities at `‖x+y‖`, `‖x-y‖`; `‖c • x‖ = ‖c‖ * ‖x‖`.
  * `dist_eq_norm`. Cauchy-Schwarz on a real inner product.
  * Nonnegativity of naturals cast to `ℝ`.
* See `OAI.MathematicalPhysics.NewtonianGravity.Est.Solver.EstSolver` for the algorithm (exact LP relaxations; heuristic
  saturation, multiplying polynomial inequalities/equalities; splits for piecewise
  definitions, etc.).

Examples:

```
example (x y z : ℝ) (hy : y > 0) (h : x / y ≤ 2) (hz : y ≤ z) : x ≤ 2 * z := by
  est [hy, h, hz]

example (a b : ℝ) : 2 * a * b ≤ a^2 + b^2 := by
  est [sq_nonneg (a-b)]

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (a b c : ℝ) (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) (hc : 0 < c) :
    ‖c • x + y‖ ≤ c * a + b := by
  est [hx, hy, hc]
```

Tips:

* Bring expressions to standard syntax (including atoms; matching is conservative).
  Use standard instances/operations (assumes these; otherwise the generated proof term
  may be ill-typed!). Finish metavariable inference before `est`.
* Provide the relevant facts (including signs). Strict / positivity / nonzero hypotheses
  are supported, but `x>0` may work much better than `x≠0`. If needed, give additional
  inequalities or do a case split on a sign.
* Best for modest polynomial estimates, not big expansions, many atoms, high powers,
  difficult sums-of-squares, many absolute values/divisions (potential exponential
  splitting), or large numbers. Use intermediate steps/lemmas for complicated
  estimates. Simplify, generalize. Avoid goals that could cause huge computations
  (either tactic code or generated proof terms, including kernel definitional equality).
  Profile!
* `set_option trace.est true` for atoms and some stats.
* Optional configuration (`OAI.MathematicalPhysics.NewtonianGravity.Est.Config`) before hypotheses:
  * `+zeta` to expand let-bound variables in parsing arithmetic.
  * `+full` to try harder (potentially expensive) defeq on atoms.
  * `-enrich` to disable extra facts on norms etc.
  * `(limit := ...)` to adjust search budget.
-/
syntax (name := est) &"est" optConfig (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| est $cfg:optConfig $[[$hs,*]]?) => withMainContext do
  let g ← getMainGoal
  let cfg ← elabConfig cfg
  let args ← ((hs.map (·.getElems)).getD #[]).mapM (elabTermWithoutNewMVars `est)
  unless (← getMainGoal) == g do throwError "goal changed"
  closeMainGoalUsing `est fun type _ => prove cfg type args

end

end
end OAI.MathematicalPhysics.NewtonianGravity.Est
