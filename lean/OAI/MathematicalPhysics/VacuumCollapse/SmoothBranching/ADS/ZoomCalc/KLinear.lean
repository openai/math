module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear

/-!
# Piecewise linear arithmetic on K

Transfer a piecewise linear arithmetic goal on K to a real one, using
`KGrow` rules and then the fast prover of `rlinear`. The transfer uses
a field section (`reprK`), so no need to budget for open/closed sides
of inequalities.

Tactic docstring and example at the end of the file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KLinear

set_option autoImplicit false

open Ultra

public section

variable (p q : Prop) (a b : [UIdx] → Prop)

theorem atom : p ↔ Ev p := ev_const.symm

theorem not (h : p ↔ Ev a) : (¬p) ↔ Ev (¬a) := by rw [h,ev_not]

theorem and (h : p ↔ Ev a) (i : q ↔ Ev b) : p ∧ q ↔ Ev (a ∧ b) := by rw [h,i,ev_and]

theorem or (h : p ↔ Ev a) (i : q ↔ Ev b) : p ∨ q ↔ Ev (a ∨ b) := by rw [h,i,ev_or]

theorem imp (h : p ↔ Ev a) (i : q ↔ Ev b) : (p → q) ↔ Ev (a → b) := by rw [h,i,ev_imp]

theorem iff (h : p ↔ Ev a) (i : q ↔ Ev b) : (p ↔ q) ↔ Ev (a ↔ b) := by rw [h,i,ev_iff]

theorem numeral [Zoom] (m : ℕ) [m.AtLeastTwo] :
    KGrow.View (OfNat.ofNat m) (OfNat.ofNat m) := KGrow.nat _

theorem close (h : p ↔ Ev a) (e : ∀ [UIdx], a) : p := h.mpr (.of_forall e)

end

meta section

open Lean Meta

structure State where
  -- Unified cache: scalar K expression or proposition to proof
  cache : Std.HashMap Expr Expr := ∅
  expand : Array Name

abbrev M := StateRefT State MetaM

-- A little expansion at the head, including intervals.

def reduce? (e : Expr) : M (Option Expr) := do
  let f := e.getAppFn
  match f with
  | .lam .. => if e.isApp then return some e.headBeta
  | .mdata _ g => return some (mkAppN g e.getAppArgs)
  | .letE _ _ v b _ => return some (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .const n _ =>
    let setMem := e.isAppOfArity ``Membership.mem 5 && (e.getArg! 2).isAppOf ``Set.instMembership
    if setMem || (← get).expand.contains n ||
      #[``Ne, ``Set.Mem, ``Set.ofPred, ``Set.Ioo, ``Set.Icc, ``Set.Ioc, ``Set.Ico, ``Set.Ici, ``Set.Ioi,
        ``Set.Iic, ``Set.Iio].contains n then
      return ← withTransparency .default (unfoldDefinition? e)
  | .proj .. =>
    if let some g ← reduceProj? f then return some (mkAppN g e.getAppArgs)
  | _ => pure ()
  return none

-- Translation target is a real expression at each index. Extract from
-- View proof type, respectively from Iff.

def val (r : Expr) : M Expr := return (← inferType r).appArg!
def cond (r : Expr) : M Expr := return (← val r).appArg!

def cached (e : Expr) (x : Unit → M Expr) : M Expr := withIncRecDepth do
  checkSystem "klinear"
  if let some v := (← get).cache[e]? then return v
  let v ← x ()
  modify fun s => {s with cache := s.cache.insert e v}
  return v

def kb (n : Name) (z x y u v : Expr) : M Expr :=
  return mkAppN (mkConst n) #[z,x,y,← val u,← val v,u,v]

def zoom? (α : Expr) : M (Option Expr) := do
  let α ← if α.isAppOfArity ``K 1 then pure α else whnf α
  return if α.isAppOfArity ``K 1 then some α.appArg! else none

partial def scalar (z e : Expr) : M Expr := cached e fun _ => do
  if let some t ← reduce? e then return ← scalar z t
  let u (n : Name) (x : Expr) : M Expr := do
    let r ← scalar z x
    return mkApp4 (mkConst n) z x (← val r) r
  let b (n : Name) (x y : Expr) : M Expr := do
    kb n z x y (← scalar z x) (← scalar z y)
  let h (n : Name) (α β x y : Expr) : M Expr := do
    unless (← zoom? α).isSome && (← zoom? β).isSome do throwError "expected K operands"
    b n x y
  match_expr (meta := false) e with
  | Neg.neg _ _ x => return ← u ``KGrow.neg x
  | Inv.inv _ _ x => return ← u ``KGrow.inv x
  | abs _ _ _ x => return ← u ``KGrow.mag x
  | HAdd.hAdd α β _ _ x y => return ← h ``KGrow.add α β x y
  | HSub.hSub α β _ _ x y => return ← h ``KGrow.sub α β x y
  | HMul.hMul α β _ _ x y => return ← h ``KGrow.mul α β x y
  | HDiv.hDiv α β _ _ x y => return ← h ``KGrow.div α β x y
  | HPow.hPow α β _ _ x y =>
    if β.isConstOf ``Nat && (← zoom? α).isSome then
      let r ← scalar z x
      return mkApp5 (mkConst ``KGrow.pow) z x (← val r) y r
  | OfNat.ofNat _ m _ =>
    if let some n := m.rawNatLit? then
      if n == 0 then return mkApp (mkConst ``KGrow.zero) z
      if n == 1 then return mkApp (mkConst ``KGrow.one) z
      return mkApp3 (mkConst ``numeral) z m
        (← synthInstance (mkApp (mkConst ``Nat.AtLeastTwo) m))
  | OfScientific.ofScientific _ _ m s n =>
    return mkApp4 (mkConst ``KGrow.scientific) z m s n
  | DFunLike.coe _ _ _ _ f x =>
    if f.isAppOf ``K.real then return mkApp2 (mkConst ``KGrow.real) z x
  | Min.min _ _ x y => return ← b ``KGrow.minV x y
  | Max.max _ _ x y => return ← b ``KGrow.maxV x y
  | _ => pure ()
  return mkApp2 (mkConst ``KGrow.leaf) z e

partial def prop (p : Expr) : M Expr := cached p fun _ => do
  if let some t ← reduce? p then return ← prop t
  let con (n : Name) (x y : Expr) : M Expr := do
    let r ← prop x
    let s ← prop y
    return mkApp6 (mkConst n) x y (← cond r) (← cond s) r s
  let a := mkApp (mkConst ``atom) p
  let cmp (n : Name) (α x y : Expr) : M Expr := do
    if let some z ← zoom? α then
      kb n z x y (← scalar z x) (← scalar z y)
    else return a
  match_expr (meta := false) p with
  | Not x =>
    let r ← prop x
    return mkApp3 (mkConst ``not) x (← cond r) r
  | And x y => con ``and x y
  | Or x y => con ``or x y
  | Iff x y => con ``iff x y
  | LE.le α _ x y => cmp ``KGrow.le α x y
  | GE.ge α _ x y => cmp ``KGrow.le α y x
  | LT.lt α _ x y => cmp ``KGrow.lt α x y
  | GT.gt α _ x y => cmp ``KGrow.lt α y x
  | Eq α x y => cmp ``KGrow.eq α x y
  | _ =>
    if let some (x,y) := p.arrow? then
      if ← isProp x then return ← con ``imp x y
    return a

def solve (goal : Expr) (hs : Array Expr) (report : Bool) : M Expr := do
  unless ← isProp goal do throwError "expected propositional goal"
  let tys ← hs.mapM fun h => do
    let ty ← instantiateMVars (← inferType h)
    unless ← isProp ty do throwError "expected propositional hint"
    return ty
  let P ← mkArrowN tys goal
  let g ← prop goal
  let mut h := g
  for i in [:tys.size] do
    let x := tys[tys.size-1-i]!
    let y := (← inferType h).appFn!.appArg!
    let r ← prop x
    h := mkApp6 (mkConst ``imp) x y (← cond r) (← cond h) r h
  let t ← cond h
  let k ← withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
    forallBoundedTelescope (mkApp t i) (some hs.size) fun hints q => do
      let p ← RealLinear.prove q hints #[] report
      mkLambdaFVars (#[i] ++ hints) p
  return mkAppN (mkApp4 (mkConst ``close) P t h k) hs

/-- As `RealLinear.prove`, also supporting K via the field section. Use
well-typed, metavariable-free input with standard syntax and instances. -/
public def prove (goal : Expr) (hs : Array Expr) (expand : Array Name := #[])
    (report : Bool := false) : MetaM Expr :=
  withNewMCtxDepth <| withImplicit do
    let p ← instantiateMVars goal
    let hs ← hs.mapM instantiateMVars
    let e ← (solve p hs report).run' { expand }
    unless (← getPostponed).isEmpty do throwError "unsolved universe constraint"
    instantiateMVars e

end

public meta section

open Lean Elab Tactic

/-- `rlinear` plus K scalar comparisons, arithmetic, min/max/abs,
real inclusion `K.real`. Syntax as `rlinear`; `expand` optional head
expansion during transfer. Use standard syntax (literal notation
for arithmetic, regular instances, no metavariables). Some expansion
for interval membership, projections, lets and beta reduction.

Like `rlinear`, for small or moderate piecewise linear problems. -/
scoped syntax &"klinear" (colGt &" report")?
  (colGt " (" &"expand" " := " "[" ident,* "]" ")")? (colGt " [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| klinear $[report%$r]? $[(expand := [$ns,*])]? $[[$hs,*]]?) => do
  let expand ← (ns.map (·.getElems) |>.getD #[]).mapM fun n =>
    realizeGlobalConstNoOverloadWithInfo n
  closeMainGoalUsing `klinear fun goal _ => do
    let hs ← (hs.map (·.getElems) |>.getD #[]).mapM fun h => elabTerm h none
    prove goal hs expand r.isSome

end

example [Zoom] (x y : K) (d : ℝ) (h : |x - K.real d| ≤ 1) (hd : 2.5 < d) :
    min x 3 > 1.5 ∧ (x ≤ y → y⁻¹ = 1/y) := by
  klinear report [h,hd]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KLinear
