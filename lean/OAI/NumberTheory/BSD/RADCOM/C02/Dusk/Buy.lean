
module
public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Purse

/-!
`buy`: affordable sum bookkeeping in a Purse, with designated reusable tokens.
Proof-producing tactic.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Buy

public section
variable {A : Type*} [AddCommMonoid A] [PartialOrder A]
  [o : IsOrderedAddMonoid A] [p : Purse A]

-- To keep explicit tactic lemma applications small and uniform in their
-- instance arguments we pass all four instances. Prefix arguments below
-- are always A add order ordered purse.
include o p
set_option linter.unusedSectionVars false

lemma dup (x : A) (h : Token x) : x + x ≤ x := h.idem.le
lemma useUp (x : A) : x + 0 ≤ x := (add_zero _).le
lemma getZero (x : A) : 0 + x ≤ x := (zero_add _).le

lemma getCash (x : A) (c : ℝ) : cash c + (x + cash (-c)) ≤ x := by
  rw [add_left_comm, ← map_add, add_neg_cancel, map_zero, add_zero]

lemma left (x y z r : A) (h : z + r ≤ x) : z + (r + y) ≤ x + y := by
  rw [← add_assoc]; exact add_le_add_left h _

lemma right (x y z r : A) (h : z + r ≤ y) : z + (x + r) ≤ x + y := by
  rw [add_left_comm]; exact add_le_add_right h _

lemma spend (x a b r s : A) (h : a + r ≤ x) (g : b + s ≤ r) :
    a + b + s ≤ x := by
  rw [add_assoc]
  exact (add_le_add_right g a).trans h

lemma step (z x a b r : A) (h : a ≤ b) (g : b + r ≤ x) (k : z ≤ r + a) : z ≤ x :=
  (k.trans (add_comm r a).le).trans ((add_le_add_left h r).trans g)

-- Consume leftovers; tabulate credits and debits on a pair of registers.
def Total (x : A) (l r l' r' : ℝ) :=
  cash (r' - l') ≤ x + cash (r - l)

lemma posCredit (l r a : ℝ) : Total (cash a : A) l r l (r+a) := by
  unfold Total
  rw [add_comm r a, add_sub_assoc, map_add]

lemma posFirst (l a : ℝ) : Total (cash a : A) l 0 l a := by
  simpa only [zero_add] using posCredit (A:=A) l 0 a

lemma negCredit (l r a : ℝ) : Total (cash (-a) : A) l r (l+a) r := by
  unfold Total
  rw [← sub_sub, sub_eq_add_neg (r-l), add_comm (r-l), map_add]

lemma negFirst (r a : ℝ) : Total (cash (-a) : A) 0 r a r := by
  simpa only [zero_add] using negCredit (A:=A) 0 r a

lemma discard (x : A) (l r : ℝ) (h : Token x) : Total x l r l r :=
  le_add_of_nonneg_left h.nonneg

lemma clear (l r : ℝ) : Total (0 : A) l r l r :=
  le_add_of_nonneg_left le_rfl

lemma both (x y : A) (l r m n a b : ℝ) (h : Total x l r m n)
    (g : Total y m n a b) : Total (x+y) l r a b := by
  unfold Total
  rw [add_comm x, add_assoc]
  exact le_trans g (add_le_add_right h y)

lemma finish (z x s : A) (l r : ℝ)
    (h : z + s ≤ x) (g : Total s 0 0 l r) (hcost : l ≤ r) : z ≤ x := by
  rw [Total, sub_self, map_zero, add_zero] at g
  exact (le_add_of_nonneg_right
    ((cash_nonneg (sub_nonneg.mpr hcost)).trans g)).trans h

end

open Lean Meta Elab Tactic


meta section

structure Ctx where
  u : Level
  (A addComm partialOrder : Expr)
  args : Array Expr
  (add zero rzero : Expr)

def setup (A : Expr) : MetaM Ctx := do
  let some u := (← getLevel A).dec | throwError "expected type"
  let synth (n : Name) (args : Array Expr) :=
    synthInstance (mkAppN (mkConst n [u]) (#[A] ++ args))
  let addComm ← synth ``AddCommMonoid #[]
  let partialOrder ← synth ``PartialOrder #[]
  -- IsOrderedAddMonoid may use LE etc smaller structures; infer via theorem telescope
  let args := #[A, addComm, partialOrder]
  let ty ← inferType (mkAppN (mkConst ``finish [u]) args)
  let o ← synthInstance ty.bindingDomain!
  let p ← synthInstance (ty.bindingBody!.instantiate1 o).bindingDomain!
  let zero ← mkNumeral A 0
  return {
    A, u, addComm, partialOrder
    args := args ++ #[o,p]
    zero
    add := (← mkAdd zero zero).appFn!.appFn!
    rzero := ← mkNumeral (mkConst ``Real) 0
  }

def Ctx.app (c : Ctx) (n : Name) (args : Array Expr) : Expr :=
  mkAppN (mkConst n [c.u]) (c.args ++ args)

def Ctx.token? (c : Ctx) (x : Expr) : MetaM (LOption Expr) :=
  trySynthInstance (mkAppN (mkConst ``Token [c.u]) #[c.A,c.addComm,c.partialOrder,x])

inductive Bag where
  | both (e : Expr) (x y : Bag)
  | unit (e : Expr)
  | atom (e : Expr)
  /-- Cash app (c), amount tracked by unsigned expression and sign. Debit
  entries arise only via withdrawals. -/
  | coin (e c : Expr) (debit : Bool)
deriving Inhabited

def Bag.e : Bag → Expr
 | .both e .. | .unit e | .atom e | .coin e .. => e

def Ctx.pair (c : Ctx) (x y : Bag) : Bag :=
  .both (mkApp2 c.add x.e y.e) x y

partial def parse (z : Expr) : MetaM Bag := do
  let e := z.consumeMData.headBeta.consumeMData
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Add.add 4 then
    return .both e (← parse e.appFn!.appArg!) (← parse e.appArg!)
  if e.isAppOfArity ``Zero.zero 2 ||
      (e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.rawNatLit? == some 0) then
    return .unit e
  if e.isAppOfArity ``DFunLike.coe 6 then
    let fn := e.appFn!.appArg!.consumeMData
    if fn.isAppOf ``Purse.cash || fn.isAppOf `OAI.NumberTheory.RankCircuits.Aero.coin then
      return .coin e e.appArg! false
  return .atom e

/-- Withdraw atom z from x. Returns remainder r and proof z+r ≤ x. -/
def takeAtom? (c : Ctx) (eq : Expr → Expr → MetaM Bool) (z : Expr) :
    (x : Bag) → MetaM (Option (Bag × Expr))
  | .both _ x y => do
    if let some (r,pf) ← takeAtom? c eq z x then
      return some (c.pair r y, c.app ``left #[x.e,y.e,z,r.e,pf])
    if let some (r,pf) ← takeAtom? c eq z y then
      return some (c.pair x r, c.app ``right #[x.e,y.e,z,r.e,pf])
    return none
  | .atom x => do
    unless ← eq z x do return none
    if let .some h ← c.token? x then
      return some (.atom x, c.app ``dup #[x,h])
    return some (.unit c.zero, c.app ``useUp #[x])
  | _ => pure none


def withdraw (c : Ctx) (z x : Bag) : MetaM (Bag × Expr) := do
  match z with
  | .both _ a b =>
    let (r,h) ← withdraw c a x
    let (s,g) ← withdraw c b r
    return (s, c.app ``spend #[x.e,a.e,b.e,r.e,s.e,h,g])
  | .unit _ => return (x, c.app ``getZero #[x.e])
  | .coin e a _ =>
    let debit := Bag.coin (mkApp e.appFn! (← mkAppM ``Neg.neg #[a])) a true
    return (c.pair x debit, c.app ``getCash #[x.e,a])
  | .atom e =>
    if let some r ← takeAtom? c (fun x y => pure (x == y)) e x then return r
    if let some r ← takeAtom? c (fun x y => withReducibleAndInstances (isDefEq x y)) e x then
      return r
    throwError "Can't withdraw {e}. Available resources:{indentExpr x.e}"

def total (c : Ctx) (x : Bag) (l r : Expr) : MetaM (Expr × Expr × Expr) := do
  match x with
  | .unit _ => return (l,r,c.app ``clear #[l,r])
  | .atom e =>
    let .some h ← c.token? e | throwError "Can't discard non-token {e}"
    return (l,r,c.app ``discard #[e,l,r,h])
  | .both _ x y =>
    -- Process older pools? withdrawal appends debits; processes RHS facts
    -- in order (then goal LHS). Add new credits at right.
    let (m,n,h) ← total c x l r
    let (a,b,g) ← total c y m n
    return (a,b,c.app ``both #[x.e,y.e,l,r,m,n,a,b,h,g])
  | .coin _ a false =>
    if r == c.rzero then return (l,a,c.app ``posFirst #[l,a])
    return (l,← mkAdd r a,c.app ``posCredit #[l,r,a])
  | .coin _ a true =>
    if l == c.rzero then return (a,r,c.app ``negFirst #[r,a])
    return (← mkAdd l a,r,c.app ``negCredit #[l,r,a])

def solve (c : Ctx) (z x : Bag) : List Syntax → TacticM (Expr × List MVarId)
  | [] => do
    let (s,h) ← withdraw c z x
    let (l,r,g) ← total c s c.rzero c.rzero
    let (hcost,goals) ←
      if ← withReducibleAndInstances (isDefEq l r) then
        pure (← mkAppM ``le_refl #[l], [])
      else do
        let p ← mkFreshExprSyntheticOpaqueMVar (← mkLe l r)
        pure (p,[p.mvarId!])
    return (c.app ``finish #[z.e,x.e,s.e,l,r,h,g,hcost], goals)
  | t :: ts => do
    let (a,b,h) ← withRef t do
      let a ← mkFreshExprMVar c.A
      let b ← mkFreshExprMVar c.A
      let h ← instantiateMVars (← elabTermEnsuringType t (← mkLe a b))
      let a ← instantiateMVars a
      let b ← instantiateMVars b
      if a.hasMVar || b.hasMVar || h.hasMVar then
        throwError "Unsolved metavars in buy hint"
      pure (← parse a, ← parse b, h)
    let (r,g) ← withRef t <| withdraw c b x
    let (k,goals) ← solve c z (c.pair r a) ts
    return (c.app ``step #[z.e,x.e,a.e,b.e,r.e,h,g,k], goals)

partial def goalSides (t : Expr) : MetaM (Expr × Expr × Expr) := do
  let t := t.consumeMData.headBeta.consumeMData
  if t.isAppOfArity ``LE.le 4 then
    return (t.getAppArgs[0]!, t.appFn!.appArg!, t.appArg!)
  if let some t' ← unfoldDefinition? t then return ← goalSides t'
  throwError "buy: expected inequality"

def run (goal : MVarId) (ts : List Syntax) : TacticM Unit := do
  let ty ← instantiateMVars (← goal.getType)
  if ty.hasMVar then throwError "buy: metavars in goal type"
  let (A,z,x) ← goalSides ty
  let c ← setup A
  let (pf,goals) ← solve c (← parse z) (← parse x) ts
  Meta.check pf
  unless ← isDefEq (← inferType pf) ty do
    throwError "buy: type mismatch"
  unless ← goal.checkedAssign pf do
    throwError "buy: failed to assign goal"
  replaceMainGoal goals

end

end OAI.NumberTheory.BSD.RADCOM.Dusk.Buy

namespace OAI.NumberTheory.BSD.RADCOM.Dusk
open Lean Elab Tactic

public meta section

/-- `buy [h₁, ...]` on affordability goal L ≤ R (incl `Free x y`,
i.e. y+x ≤ y).

* Start owning R.
* Apply transactions h₁,... in order. Each given term elaborated with
  expected type ?l ≤ ?r. Must be fully elaborated. Withdraw all summands
  of r from current holdings, then receive l.
* Finally withdraw L from resulting holdings.
* Summands treated as individual resources, except those recognized as
  reusable/discardable by `Token` instance synthesis.
* Cash summands unrestricted throughout; at end must prove cash spent
  ≤ cash received (goal left unless reflexive).

Supports syntactic + and 0, cash written as `cash _` (or, also recognized:
`OAI.NumberTheory.RankCircuits.Aero.coin _` with appropriate Purse instance). Other summands
treated atomically, compared by syntax then reducible/instances defeq.
Avoid goals containing metavar; may need `change`. Binder annotations
do *not* ensure metavariables solved until Lean unifies with the expected
inequality; `buy [h]` often elaborates despite `h` containing e.g. implicit
place arguments.
-/
scoped syntax (name := buyTac) &"buy" (" [" term,* "]")? : tactic

@[tactic buyTac] def elabBuy : Tactic
  | `(tactic| buy $[[$hs,*]]?) => withMainContext do
    Buy.run (← getMainGoal) ((hs.map fun a => a.getElems.toList.map (·.raw)).getD [])
  | _ => throwUnsupportedSyntax

end

example {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A] [Purse A]
    {x y z t : A} [Token t]
    (h : Free t x)
    (g : y + cash 1 ≤ x + t)
    (k : z ≤ y + t + cash 1) :
    t + z ≤ x := by
  buy [h, g, k]
