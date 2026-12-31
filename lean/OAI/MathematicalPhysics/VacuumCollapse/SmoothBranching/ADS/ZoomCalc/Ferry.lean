module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Taking arithmetic goals to the reals

Small tactic used in transferring numerical estimates for the bridge.
On a K-valued goal with a few variables, `ferry [x,y,...]` turns it into
a real goal by reading representatives of those variables. This works
for continuous operations and closed conclusions (open hypotheses). The
rule list is oriented specifically towards scalar real goals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Ferry

set_option autoImplicit false

public section

open Ultra

def Good (s : Bool) (p : Prop) (q : [UIdx] → Prop) : Prop :=
  if s then Ev q → p else p → Ev q

variable {p p' : Prop} {q q' : [UIdx] → Prop}

theorem and (s : Bool) (h : Good s p q) (k : Good s p' q') :
    Good s (p ∧ p') (q ∧ q') := by
  cases s
  · exact fun x => ev_and.mpr ⟨h x.1, k x.2⟩
  · exact fun x => ⟨h (ev_and.mp x).1, k (ev_and.mp x).2⟩

theorem or (s : Bool) (h : Good s p q) (k : Good s p' q') :
    Good s (p ∨ p') (q ∨ q') := by
  cases s
  · exact fun x => ev_or.mpr (Or.imp h k x)
  · exact fun x => Or.imp h k (ev_or.mp x)

theorem imp (s : Bool) (h : Good (!s) p q) (k : Good s p' q') :
    Good s (p → p') (q → q') := by
  cases s
  · exact fun x => ev_imp.mpr fun y => k (x (h y))
  · exact fun x y => k (ev_imp.mp x (h y))

variable [Zoom] {a b : K} {x y : Hy ℝ}

theorem le (h : Reads a x) (k : Reads b y) : Good true (a ≤ b) (x ≤ y) := h.le k

theorem lt (h : Reads a x) (k : Reads b y) : Good false (a < b) (x < y) := h.ev_lt k

theorem eq (h : Reads a x) (k : Reads b y) : Good true (a = b) (x = y) := h.eq k

theorem sci (m : ℕ) (s : Bool) (e : ℕ) :
    Reads (OfScientific.ofScientific m s e : K) (OfScientific.ofScientific m s e) := by
  have : K.real (OfScientific.ofScientific m s e) = OfScientific.ofScientific m s e := by
    simp only [NNRatCast.ofScientific_eq_ite]
    split <;> simp [map_ofNat]
  rw [← this]
  exact .real _

theorem r_add (h : Reads a x) (k : Reads b y) :
    Reads (a + b) (x + y) := h.add k

theorem r_sub (h : Reads a x) (k : Reads b y) :
    Reads (a - b) (x - y) := h.sub k

theorem r_mul (h : Reads a x) (k : Reads b y) :
    Reads (a * b) (x * y) := h.mul k

theorem r_div (h : Reads a x) (k : Reads b y) (ne : b ≠ 0) :
    Reads (a / b) (x / y) := h.div k ne

theorem r_pow (h : Reads a x) (n : ℕ) : Reads (a ^ n) (x ^ n) := h.pow n

theorem r_neg (h : Reads a x) : Reads (-a) (-x) := h.neg

theorem r_zero : Reads (0 : K) 0 := Reads.zero
theorem r_one : Reads (1 : K) 1 := Reads.one

theorem r_ofNat (n : ℕ) [n.AtLeastTwo] :
    Reads (OfNat.ofNat n : K) (OfNat.ofNat n) := Reads.ofNat n

omit [Zoom] in
theorem land (h : Good true p q) (k : ∀ [UIdx], q) : p :=
  h (.of_forall k)

meta section
open Lean Meta Elab Tactic

structure Ctx where
  vars : Array Expr
  rules : NameMap Name

structure State where
  cache : Std.HashMap Expr Expr := {}
  goals : Array MVarId := #[]

abbrev M := StateT State MetaM

def unpack (t : Expr) : MetaM Expr := do
  let t ← instantiateMVars t
  match_expr t with
  | Reads _ _ _ a _ => return a
  | _ => throwError "expected Reads rule, got {t}"

def head (e : Expr) := e.getAppFn.constName?.getD .anonymous

def defaults : NameMap Name := [
    (``HAdd.hAdd, ``r_add), (``HSub.hSub, ``r_sub), (``HMul.hMul, ``r_mul),
    (``HPow.hPow, ``r_pow), (``HDiv.hDiv, ``r_div), (``Neg.neg, ``r_neg),
    (``OfNat.ofNat, ``r_ofNat), (``OfScientific.ofScientific, ``sci),
    (``abs, ``Reads.abs), (``Min.min, ``Reads.min), (``Max.max, ``Reads.max),
    (``K.sin, ``Reads.sin), (``K.cos, ``Reads.cos), (``K.sqrt, ``Reads.sqrt),
    (``K.pi, ``Reads.pi_const),
    (``DFunLike.coe, ``Reads.real)].foldl (fun m p => m.insert p.1 p.2) {}

def deeper {α} (m : M α) : M α := fun s => withIncRecDepth (m s)

partial def read (c : Ctx) (e : Expr) : M Expr := deeper do
  let e := e.consumeMData.headBeta
  if let some h := (← get).cache[e]? then return h
  if let some v ← c.vars.findM? (fun v =>
      if v.getAppFn == e.getAppFn then isDefEq v e else pure false) then
    return ← mkAppM ``Reads.rep #[v]
  let some n := c.rules.find? (head e) | throwError "no ferry rule for {e}"
  let n := if n != ``r_ofNat then n else
    if e.nat? == some 0 then ``r_zero
    else if e.nat? == some 1 then ``r_one else n
  let h := mkConst n
  let (xs,info,t) ← forallMetaTelescope (← inferType h)
  unless ← isDefEq (← unpack t) e do
    throwError "failed to match {n} on {e}"
  for x in xs, bi in info do
    unless ← x.mvarId!.isAssigned do
      if bi.isInstImplicit then
        unless ← isDefEq x (← synthInstance (← instantiateMVars (← inferType x))) do
          throwError "failed to synthesize"
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let t ← instantiateMVars (← inferType x)
      if t.isAppOf ``Reads then
        let y ← unpack t
        if y.hasMVar then throwError "undetermined K argument"
        let u ← read c y
        unless ← isDefEq x u do
          throwError "failed to read {y}"
  for x in xs do
    unless ← x.mvarId!.isAssigned do
      let t ← instantiateMVars (← inferType x)
      unless !t.hasMVar && (← isProp t) do
        throwError "undetermined rule input: {t}"
      let p ← mkFreshExprSyntheticOpaqueMVar t
      x.mvarId!.assign p
      modify fun s => {s with goals := s.goals.push p.mvarId!}
  let h ← instantiateMVars (mkAppN h xs)
  modify fun s => {s with cache := s.cache.insert e h}
  return h

partial def prop (c : Ctx) (s : Bool) (t : Expr) : M Expr := deeper do
  let t := t.consumeMData.headBeta
  let cmp (n : Name) (sign : Bool) (x y : Expr) : M Expr := do
    unless sign == s do throwError "wrong polarity: {t}"
    mkAppM n #[← read c x, ← read c y]
  let con (n : Name) (x y : Expr) : M Expr := do
    mkAppM n #[toExpr s, ← prop c s x, ← prop c s y]
  match_expr t with
  | LE.le _ _ x y => cmp ``le true x y
  | GE.ge _ _ x y => cmp ``le true y x
  | LT.lt _ _ x y => cmp ``lt false x y
  | GT.gt _ _ x y => cmp ``lt false y x
  | Eq _ x y => cmp ``eq true x y
  | And x y => con ``and x y
  | Or x y => con ``or x y
  | Membership.mem _ _ _ _ _ =>
    -- intervals
    let u ← withTransparency .all (whnf t)
    match_expr u with
    | And x y => con ``and x y
    | _ => throwError "unsupported membership: {t}"
  | _ =>
    if let some (x,y) := t.arrow? then
      mkAppM ``imp #[toExpr s, ← prop c (!s) x, ← prop c s y]
    else throwError "unsupported: {t}"

def conclude (c : Ctx) (p h : Expr) : MetaM (Expr × MVarId) := do
  let q := (← instantiateMVars (← inferType h)).appArg!
  let (goal,args) ← withLocalDeclD `i (mkConst ``UIdx) fun i => do
    let t ← Core.betaReduce (mkApp q i)
    let args ← c.vars.mapM fun x => return mkApp (← mkAppM ``rep #[x]) i
    let xs ← args.mapM fun _ => return mkFVar (← mkFreshFVarId)
    let mut goal := (t.replace fun a => args.idxOf? a |>.map (xs[·]!)).abstract xs
    if goal.containsFVar i.fvarId! || goal.hasMVar then
      throwError "nonstandard argument in ferry: {t}"
    for _ in args do
      goal := .forallE `x (mkConst ``Real) goal .default
    return (goal, args.map fun x => x.appFn!)
  check goal
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let k := Expr.lam `i (mkConst ``UIdx)
    (mkAppN g (args.map fun x => mkApp x (.bvar 0))) .instImplicit
  return (mkApp4 (mkConst ``land) p q h k, g.mvarId!)

/-- `ferry [x,y,...]` generalizes the listed K scalars to reals in the goal.
Supports scalar closed conclusions (≤, =), open hypotheses (<), logical
combinations and intervals. For division and other conditionally continuous
operations there may be side goals (after the main goal).
`ferry [x,y] via [rule,...]` adds scalar reading rules: one per head symbol,
`Reads` conclusion for K with independent scalar logic and pointwise real operation.
Use with plain scalar operations and concrete goals. -/
scoped syntax "ferry" " [" term,* "]" (colGt " via " "[" ident,* "]")? : tactic

elab_rules : tactic
| `(tactic| ferry [$xs,*] $[via [$ns,*]]?) => withMainContext do
  let ty := mkApp (mkConst ``K) (← synthInstance (mkConst ``Zoom))
  let vars ← xs.getElems.mapM fun t => do
    let v ← instantiateMVars (← elabTerm t none)
    unless ← isDefEq (← inferType v) ty do throwError "expected K variable"
    if v.hasMVar then throwError "metavariable in variable"
    return v
  let mut rules := defaults
  if let some ns := ns then
    for id in ns.getElems do
      let n ← realizeGlobalConstNoOverloadWithInfo id
      let k ← forallTelescope (← inferType (mkConst n)) (fun _ t => head <$> unpack t)
      rules := rules.insert k n
  let c : Ctx := {vars,rules}
  let g ← getMainGoal
  let p ← instantiateMVars (← g.getType)
  if p.hasMVar then throwError "metavariable in goal"
  let (h,s) ← withImplicit ((prop c true p).run {})
  let (e,r) ← conclude c p h
  unless ← g.checkedAssign e do throwError "ferry: internal mismatch"
  replaceMainGoal (r :: s.goals.toList)
end

example (x y : K) (c : ℝ) :
    x ∈ Set.Ioo 0 0.4 → y < 1 →
      0 ≤ x^2 ∧ |y.sin + K.real c| ≤ 1 + |K.real c| := by
  ferry [x,y]
  intro x y _ _
  exact ⟨sq_nonneg _, (abs_add_le ..).trans
    (add_le_add (Real.abs_sin_le_one _) le_rfl)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Ferry
