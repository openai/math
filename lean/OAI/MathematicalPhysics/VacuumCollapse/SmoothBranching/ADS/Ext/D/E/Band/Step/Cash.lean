module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnText

/-!
# Accounting for the choke steps

`step_cash b [...]` helps with (real) price comparisons,
in the presence of the varying step price. Like
`stamp_price`, in one menu. The list can include simple inequalities
(non-strict): it will try to subtract off positive multiples of
them, in order.

Intended use:

* `b` is the book. Uses positivity of its year scale, and
  unfolds the interaction order to four times slot 14.
* Goal/datum syntax as in `stamp_price`. Extra constraints
  typically lower or upper bounds on `Rung.fee`. At most
  a handful — this is **not** a linear programming solver.
* `step_cash b [h, ...]`. To eliminate an unknown term
  using `h`, its coefficient in h must be a single
  monomial, and its would-be multiplier (a Laurent
  polynomial) provably positive by the stamp criterion.
* Hints should be triangular (one new term per hint
  when considered **right-to-left**). May skip hints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Cash

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Place Stamp

public section
noncomputable section
variable [Request] [Design] [Forecast] [ZoomCalc.Zoom]

abbrev gauge (b : Book) := 4 * b.page.v 14

theorem order_eq (b : Book) (x : ℝ) (h : N (gauge b) x) : N Rung.order x := by
  have : gauge b = Rung.order := by
    unfold gauge
    rw [b.page.agree (by decide +kernel)]
  exact this ▸ h

theorem weight (b : Book) : 0 < b.yr.x := b.yr.pos

end

theorem premise (x y : ℝ) (h : x ≤ y) : 0 ≤ y - x := sub_nonneg.mpr h

theorem useLE (x y c z : ℝ)
    (hz : 0 ≤ z) (hc : 0 < c) (h : c*z ≤ y-x) : x ≤ y :=
  sub_nonneg.mp ((mul_nonneg hc.le hz).trans h)

theorem useLT (x y c z : ℝ)
    (hz : 0 ≤ z) (hc : 0 < c) (h : c*z < y-x) : x < y :=
  sub_pos.mp ((mul_nonneg hc.le hz).trans_lt h)

end

public meta section

open Lean Meta
open Ultra.Grow (call)

structure Premise where
  form : Stamp.Normal
  nonnegative : Expr

def keys : Stamp.Form → List Rat
  | .nil => []
  | .cons _ m t .. => (m.filterMap fun f => if f.pos.isNone then some f.k else none) ++ keys t

def pull (k : Rat) : Stamp.Form → Stamp.Form
  | .nil => .nil
  | .cons a m t .. =>
    if m.any (·.k == k)
    then .put a (m.eraseP (·.k == k)) (pull k t)
    else pull k t

def fraction (q : Rat) : MetaM Stamp.Normal := do
  let n := Stamp.Normal.literal q.num.natAbs
  let n ← if q.den == 1 then pure n else n.div (.literal q.den)
  return if q < 0 then n.neg else n

def monomial : Stamp.Mono → MetaM Stamp.Normal
  | [] => return .literal 1
  | [f] => return .atom f
  | f::fs => do Stamp.Normal.mul (.atom f) (← monomial fs)

def term (a : Rat) (m : Stamp.Mono) : MetaM Stamp.Normal := do
  if m.isEmpty then return ← fraction a
  let x ← monomial m
  if a == 1 then return x
  x.mul (← fraction a)

def spell : Stamp.Form → MetaM Stamp.Normal
  | .nil => return .literal 0
  | .cons a m .nil .. => term a m
  | .cons a m t .. => do return (← term a m).add (← spell t)

def factor (h : Premise) (r : Stamp.Form) : MetaM (Option (Stamp.Normal × Expr)) := do
  let some k := (keys h.form.f).max? | return none
  let b := pull k r
  if let .nil := b then return none
  observing? (build (pull k h.form.f) b)
where
  build a b := do
    let (q,_) ← Stamp.Form.multiply b (← Stamp.Form.inverse a).1
    let n ← spell q
    return (n, ← Stamp.proveLT (.literal 0) n)

/-- Eliminate an opaque factor per premise. The coefficient guess
needn't be right for soundness; we verify the remainder anyway. -/
def compare (strict : Bool) (x y : Stamp.Normal) : List Premise → MetaM Expr
  | [] => if strict then Stamp.proveLT x y else Stamp.proveLE x y
  | h :: hs => do
    let d := y.sub x
    if let some (c,hc) ← factor h d.f then
      d.checkSize
      let rem ← compare strict (← c.mul h.form) d hs
      return call (if strict then ``useLT else ``useLE)
        #[x.e,y.e,c.e,h.form.e,h.nonnegative,hc,rem]
    compare strict x y hs

def setup (book : Expr) : Stamp.Parse Unit := do
  let g ← mkAppM ``gauge #[book]
  let args := g.getAppArgs
  let o := call ``Rung.order (args.extract 0 2)
  let k ← Stamp.head o
  let n := (← Stamp.parseNat g).n
  let h := call ``order_eq (args ++ #[n.f.e, n.h])
  modify fun s => {s with nat := s.nat.insert k ⟨o, call ``natR #[o], n.f, h⟩}

def read (h : Expr) : Stamp.Parse Premise := do
  let t ← inferType h >>= instantiateMVars
  if h.hasMVar || t.hasMVar || !t.isAppOfArity ``LE.le 4 then
    throwError "expected non-strict inequality"
  let a := t.getArg! 2
  let b := t.getArg! 3
  -- Check that the hint uses the standard relation.
  let kh ← mkAppM ``premise #[a,b,h]
  return ⟨(← Stamp.parse b).sub (← Stamp.parse a), kh⟩

def proof (book : Expr) (hints : Array Expr) (t : Expr) : Stamp.Parse Expr := do
  setup book
  let hs ← (·.reverse) <$> hints.toList.reverse.mapM read
  match_expr (meta := false) t with
  | LT.lt _ _ x y => compare true (← Stamp.parse x) (← Stamp.parse y) hs
  | LE.le _ _ x y => compare false (← Stamp.parse x) (← Stamp.parse y) hs
  | _ => throwError "expected inequality goal"

open Elab Tactic

scoped elab &"step_cash " b:term:max " [" hs:term,* "]" : tactic =>
  closeMainGoalUsing `step_cash fun goal _ => do
    let b ← elabTerm b none >>= instantiateMVars
    let hs ← hs.getElems.mapM fun h => elabTerm h none >>= instantiateMVars
    let t ← instantiateMVars goal
    if b.hasMVar || t.hasMVar then throwError "metavariables in goal or book"
    let w ← mkAppM ``weight #[b]
    let p ← (proof b hs t).run' (← Stamp.start w)
    let ok ← withTransparency .all <| isDefEq (← inferType p) t
    if !ok then throwError "expected real inequalities in the book's menu"
    return p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Step.Cash
