module

public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.Analysis.AsymptoticField.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics


open OAI.Analysis.AsymptoticField.SeparatedParameters

namespace OAI.Analysis.AsymptoticField

namespace Tropical

open Filter
@[expose] public noncomputable section

namespace BankTac

abbrev dust (p : Params) := p.S 100000
abbrev ceiling (p : Params) := p.B 100000

def margin : ℕ := 10 ^ 30

end BankTac

open BankTac

class Funded [Scale] [p : Params] (i : ℕ) : Prop where
  bits : 2 ≤ scalePower (dust p) i
  line : 1 ≤ Real.log (scalePower (dust p) i)
  reserve : margin ≤ scalePower (dust p) i
  stretch : Real.log (scalePower (ceiling p) i) < scalePower (dust p) i

theorem eventually_funded [Scale] [p : Params] : Ev i, Funded i := by
  have hd : 0 < dust p := p.S_pos _
  have hl := tendsto_atTop.mp (Real.tendsto_log_atTop.comp (scalePower_tendsto hd)) 1
  have h : Ev i, Real.log (scalePower (ceiling p) i) < scalePower (dust p) i := by
    have hi := ((isLittleO_log_rpow_atTop hd).const_mul_left (ceiling p)).bound
      (show (0 : ℝ) < 1 / 2 from one_half_pos)
    filter_upwards [Scale.tendsto.eventually hi] with i hi
    rw [scalePower, Real.log_rpow (Scale.pos i)]
    refine (le_trans (le_abs_self _) hi).trans_lt ?_
    change _ * ‖scalePower (dust p) i‖ < _
    rw [Real.norm_eq_abs, abs_scalePower]
    exact mul_lt_of_lt_one_left (scalePower_pos ..) one_half_lt_one
  filter_upwards [holds_le_scalePower hd 2, hl, holds_le_scalePower hd margin, h]
  exact fun _ a b c d => ⟨a, b, c, d⟩

namespace BankTac

section

variable [Scale] [p : Params] (i : ℕ) [Funded i]

lemma spaced (a b : ℝ) (h : dust p + a < b) :
    margin * scalePower a i < scalePower b i :=
  (mul_le_mul_of_nonneg_right Funded.reserve (scalePower_pos a i).le).trans_lt <|
    (scalePower_add_apply _ _ i).symm.trans_lt (scalePower_lt h i)

lemma high (a : ℝ) (h : dust p < a) :
    Real.log (scalePower (ceiling p) i) < scalePower a i :=
  Funded.stretch.trans (scalePower_lt h i)

lemma low (a : ℝ) (h : a < 0) :
    scalePower a i ≤ Real.log (scalePower (dust p) i) := by
  refine (scalePower_mono h.le i).trans ?_
  rw [scalePower_zero]
  exact Funded.line

lemma low' (a : ℝ) (h : a = 0) :
    scalePower a i ≤ Real.log (scalePower (dust p) i) := by
  rw [h, scalePower_zero]
  exact Funded.line

end

lemma same [Scale] (i : ℕ) (a b : ℝ) (h : a = b) :
    scalePower a i = scalePower b i :=
  congrArg (scalePower · i) h

/-!
A `Balance` stores the same residual linear combination in two ways:
in units of log N (and reified), and directly in terms of log columns.
-/

open Separate

structure Balance where
  code : Code
  read : Scale → Params → ℕ → ℝ
  ok (s : Scale) (p : Params) (i : ℕ) :
    read s p i = code.val p * Real.log (s.n i)

def coin (t : Code) : Balance where
  code := t
  read s p i := Real.log (@scalePower s (t.val p) i)
  ok _ _ i := Real.log_rpow (Scale.pos i) _

def neg (a : Balance) : Balance where
  code := a.code.neg
  read s p i := -a.read s p i
  ok s p i := by
    rw [a.ok, ← neg_mul]
    rfl

def add (a b : Balance) : Balance where
  code := a.code.add b.code
  read s p i := a.read s p i + b.read s p i
  ok s p i := by
    rw [a.ok, b.ok, ← add_mul]
    rfl

def smul (n : ℤ) (a : Balance) : Balance where
  code := (Code.int n).mul a.code
  read s p i := n * a.read s p i
  ok s p i := by
    rw [a.ok, ← mul_assoc]
    rfl

lemma balance_pos [s : Scale] [p : Params] [Separated p] (i : ℕ)
    (b : Balance) (h : Test.lt.check (Code.zero.cmp b.code p)) :
    0 < b.read s p i := by
  rw [b.ok]
  exact mul_pos (Code.valid p .lt .zero b.code h)
    (Real.log_pos (Scale.one_lt i))

lemma balance_eq [s : Scale] [p : Params] [Separated p] (i : ℕ)
    (b : Balance) (h : Test.eq.check (Code.zero.cmp b.code p)) :
    0 = b.read s p i := by
  have e : 0 = b.code.val p := Code.valid p .eq .zero b.code h
  rw [b.ok, ← e, zero_mul]

end BankTac

end -- public

namespace BankTac
meta section

open Lean Meta Trop Trop.Internal

structure Env where
  parser : Scalar.Parser
  scale : Expr
  p : Expr
  sep : Expr
  i : Expr

def localFunding? (parser : Scalar.Parser) (scale p sep : Expr) :
    MetaM (Option (Env × Array Expr)) := do
  for id in (← getLCtx).getFVarIds.reverse do
    let decl ← id.getDecl
    if decl.isImplementationDetail then continue
    let type ← instantiateMVars decl.type
    let_expr Funded s p' i := type | continue
    if !type.hasMVar && (← isDefEq s scale) && (← isDefEq p' p) then
      return some (⟨parser, scale, p, sep, i⟩, #[scale, p, i, .fvar id])
  return none

def extra (x : Expr) : MetaM (Array Expr) := do
  let_expr scalePower s a i := x | Pay.extra x
  return #[app ``scalePower_pos #[s, a, i]]

/-!
For the LP solver **mark as scalar** any columns log(Npow a i) for
separated scalars `a`, and no others. Sign queries are now queries on
linear combinations of `a` (divide by log N).
For proof production we turn the scalar codes into Balances.
-/

def certifier (e : Env) : Certifier where
  atom t := app ``coin #[t]
  neg x := app ``BankTac.neg #[x]
  add x y := app ``BankTac.add #[x, y]
  smul n x := app ``BankTac.smul #[intE n, x]
  certify pos _ b :=
    app (if pos then ``balance_pos else ``balance_eq) #[e.scale, e.p, e.sep, e.i, b, okE]

/-- LP column (`col`) for `scalePower expr i`, or its log; `s` is the
separated scalar `expr`. -/
structure Rate where
  col : Nat
  expr : Expr
  s : Scalar

def rate? (e : Env) (col : Nat) (x : Expr) : MetaM (Option Rate) := do
  let_expr scalePower scale a i := ← head x | return none
  unless (← isDefEq i e.i) && (← isDefEq scale e.scale) do return none
  let some s ← Scalar.parse e.parser a | return none
  return some ⟨col, a, s⟩

/-!
Handle stretched rates: if a column contains Npow itself (typically
from the linear language inside exp), bound it relative to other
such columns and to the ordinary rate columns.
-/

abbrev Aug := StateRefT Problem MetaM

def fact (x : Form) (rel : Rel) (y : Form) (proof : Expr) : Aug Unit :=
  modify fun p => { p with rules := p.rules.push ⟨[], .lp ⟨x, rel, y⟩, proof⟩ }

def cmp (x y : Scalar) : MetaM Ordering := do
  let some o := (x.sub y).bind (·.val.sign)
    | throwError "bank: stretch comparison too large"
  return o

def cert (e : Env) (lt : Bool) (x y : Scalar) : Expr :=
  Scalar.certify lt x.code y.code e.parser.point?

/-- Add a fixed column for `log (scalePower b i)`, given `dust` or `ceiling`. -/
def bridge (e : Env) (name : Name) : Aug Rate := do
  let col := (← get).cols.size
  let pow := app ``scalePower #[e.scale, app name #[e.p], e.i]
  let some a ← rate? e col pow | throwError "internal error in bank: bridge"
  modify fun p => { p with cols := p.cols.push ⟨app ``Real.log #[pow], a.s⟩ }
  return a

def insert (x : Rate) : List Rate → MetaM (List Rate)
  | [] => return [x]
  | y :: ys => do
    if (← cmp x.s y.s) == .gt then return y :: (← insert x ys)
    else return x :: y :: ys

/-- `rates` are LP columns for `scalePower a i` (not its log). We'll

* compare consecutive columns in increasing order (equality or a large
  ratio, unless the exponent gap turns out to be very small or a separation
  expression is too large);
* lower bound the first high column (exponent bigger than `dust p`) and
  upper bound the last low column (nonpositive exponent).
-/
def stretch (e : Env) (funding? : Option (Array Expr)) (rates : Array Rate) : Aug Unit := do
  if rates.isEmpty then return
  let some factor ← (Scalar.asNat (mkConst ``margin)).run
    | throwError "internal error in bank: margin"
  let small ← bridge e ``dust
  let big ← bridge e ``ceiling
  let zero := Scalar.zero
  let sorted ← rates.foldlM (fun xs x => insert x xs) []
  let mut prev? := none
  let mut highAdded := false
  let mut lastLow? := none
  for y in sorted do
    fact .zero .lt (.atom y.col) (app ``scalePower_pos #[e.scale, y.expr, e.i])
    if let some x := prev? then
      if (← cmp x.s y.s) == .eq then
        fact (.atom x.col) .eq (.atom y.col)
          (app ``same #[e.scale, e.i, x.expr, y.expr, cert e false x.s y.s])
      else if let some gap := small.s.add x.s then
        if let some args := funding? then
          if (← cmp gap y.s) == .lt then
            fact ((Form.atom x.col).scale factor) .lt (.atom y.col)
              (app ``spaced (args ++ #[x.expr, y.expr, cert e true gap y.s]))
    prev? := some y
    let some args := funding? | continue
    if !highAdded then
      if (← cmp small.s y.s) == .lt then
        fact (.atom big.col) .lt (.atom y.col)
          (app ``high (args ++ #[y.expr, cert e true small.s y.s]))
        highAdded := true
      else
        let o ← cmp y.s zero
        if o != .gt then lastLow? := some (y, o == .lt)
  let some args := funding? | return
  if let some (y, lt) := lastLow? then
    fact (.atom y.col) .le (.atom small.col)
      (app (if lt then ``low else ``low') (args ++ #[y.expr, cert e lt y.s zero]))

def augment (e : Env) (funding? : Option (Array Expr))
    (p : Problem) : MetaM Problem := do
  let mut cols := #[]
  let mut rates := #[]
  for c in p.cols do
    let mut scalar? := none
    if c.val.isAppOfArity ``Real.log 1 then
      if let some r ← rate? e cols.size c.val.appArg! then
        scalar? := some r.s
    else if let some r ← rate? e cols.size c.val then
      rates := rates.push r
    cols := cols.push ⟨c.val, scalar?⟩
  return (← (stretch e funding? rates).run { p with cols, certifier := certifier e }).2

/-- Without a funding hypothesis, the logarithmic balance identities,
positivity, and comparisons of equal exponents still apply. The scale
index can be read from any one of the scale-power columns. -/
def augmentWithoutFunding (parser : Scalar.Parser) (scale p sep : Expr)
    (problem : Problem) : MetaM Problem := do
  for c in problem.cols do
    let x := if c.val.isAppOfArity ``Real.log 1 then c.val.appArg! else c.val
    let_expr scalePower s _ i := ← head x | continue
    if ← isDefEq s scale then
      return ← augment ⟨parser, scale, p, sep, i⟩ none problem
  return problem

public def prove (goal : Expr) (facts : Array Expr) : MetaM Expr :=
  Compile.solve goal fun parser => do
    let basic := { mode := `pay, facts, extra : Compile.Setup }
    let some (p, sep) := parser.point? | return basic
    let some scale ← (try some <$> synthInstance (mkConst ``Scale) catch _ => pure none)
      | return basic
    if let some (e, args) ← localFunding? parser scale p sep then
      return { basic with
        facts := facts.push (app ``Funded.bits args)
        augment := augment e (some args) }
    return { basic with augment := augmentWithoutFunding parser scale p sep }

public section
open Elab Tactic

elab &"bank" args:(tropArgs)? : tactic =>
  closeMainGoalUsing `bank fun goal _ => do
    prove goal (← elabFacts args)

end
end
end BankTac
end Tropical

/-! ## Examples -/

open AsymptoticField

variable [p : Params] [sep : Separated p] [Scale] {i : ℕ} [hf : Tropical.Funded i]
include sep hf

example :
    scalePower (p.B 1 + 3) i / scalePower (p.B 1) i = scalePower 3 i := by
  bank []

example (x y : ℝ)
    (hx : ‖x‖ ≤ scalePower (p.B 1) i)
    (hy : ‖y‖ ≤ scalePower (p.B 1) i) :
    ‖x + y‖ ≤ scalePower (p.B 1 + p.S 96 ^ 2) i := by
  bank

example :
    5 * Real.exp (-scalePower (p.S 3) i) / scalePower (-p.B 4) i <
      Real.exp (-scalePower (p.S 4) i) := by
  bank []

example :
    Real.exp (scalePower (-1) i) < scalePower (p.S 3) i := by
  bank []

example :
    Real.exp (scalePower 0 i) < scalePower (p.S 3) i := by
  bank []

end OAI.Analysis.AsymptoticField
