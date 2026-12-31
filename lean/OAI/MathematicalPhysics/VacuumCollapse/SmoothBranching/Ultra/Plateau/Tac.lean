module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Plateau

/-!
# Automation for plateau proofs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Tac

set_option autoImplicit false

public section
universe u v

variable {A : Type u} {B : Type v} {P Q : Hy A → Prop}

lemma nn (h : Plateau P) : Plateau fun x : Hy A => ¬ ¬ P @x := by
  simpa

lemma nand (h : Plateau (fun x : Hy A => ¬ P @x)) (g : Plateau (fun x : Hy A => ¬ Q @x)) :
    Plateau (fun x : Hy A => ¬ (P @x ∧ Q @x)) :=
  (h.or g).congr fun _ => not_and_or.symm

lemma nor (h : Plateau (fun x : Hy A => ¬ P @x)) (g : Plateau (fun x : Hy A => ¬ Q @x)) :
    Plateau (fun x : Hy A => ¬ (P @x ∨ Q @x)) :=
  (h.and g).congr fun _ => not_or.symm

lemma nimp (h : Plateau P) (g : Plateau (fun x : Hy A => ¬ Q @x)) :
    Plateau (fun x : Hy A => ¬ (P @x → Q @x)) :=
  (h.and g).congr fun _ => Classical.not_imp.symm

lemma nall {p : Hy A → Hy B → Prop}
    (h : Plateau fun z : Hy (A × B) => ¬ p z.1 z.2) :
    Plateau (fun x : Hy A => ¬ ∀ y : Hy B, p @x @y) := by
  simpa only [not_forall] using (ex (p:=fun x y => ¬ p @x @y) h)

lemma nex {p : Hy A → Hy B → Prop}
    (h : Plateau fun z : Hy (A × B) => ¬ p z.1 z.2) :
    Plateau (fun x : Hy A => ¬ ∃ y : Hy B, p @x @y) := by
  simpa only [not_exists] using (all (p:=fun x y => ¬ p @x @y) h)

lemma nex_countable {ι : Sort v} [Countable ι] {p : Hy A → ι → Prop}
    (h : ∀ i, Plateau (fun x : Hy A => ¬ p @x i)) :
    Plateau (fun x : Hy A => ¬ ∃ i, p @x i) := by
  simp only [not_exists]
  apply countable
  exact h

lemma nev (f : Hy (A → Prop)) : Plateau (fun x : Hy A => ¬ Ev (f x)) :=
  (ev (fun x : A => ¬ f x)).congr fun _ => ev_not

lemma ncongr (h : Plateau (fun x : Hy A => ¬ P @x)) (e : ∀ x : Hy A, P @x ↔ Q @x) :
    Plateau (fun x : Hy A => ¬ Q @x) :=
  h.congr fun x => not_congr (e @x)

lemma exProp (h : Plateau P) (g : Plateau Q) :
    Plateau (fun x : Hy A => ∃ _ : P @x, Q @x) := by
  simpa using h.and g

lemma nexProp (h : Plateau (fun x : Hy A => ¬ P @x)) (g : Plateau (fun x : Hy A => ¬ Q @x)) :
    Plateau (fun x : Hy A => ¬ ∃ _ : P @x, Q @x) := by
  simpa using nand h g

end

meta section
open Lean Meta

-- A plateau argument type.

structure Param where
  ty : Expr
  u : Level

def Param.hy (a : Param) := mkApp (mkConst ``Hy [a.u.succ]) a.ty

def lam := mkLambda `x .default
def idx := mkLambda `i .instImplicit (mkConst ``UIdx)

-- The bodies below have one loose bvar x : Hy a.

def Param.pred (a : Param) := lam a.hy

def Param.arg (a : Param) (c : Name) (vs : List Level := []) :=
  mkApp (mkConst c (a.u :: vs)) a.ty

def polar (neg : Bool) (p : Expr) := if neg then mkNot p else p

-- Hints. The intended rule form is polymorphic in pullbacks:
--   ... ∀ {α : Type} (f : Hy (α → β)) ..., Plateau fun x => P (f x) ...
-- We match this against the target predicate at a *constant* x : α.
-- (Then ?f is applied to distinct variables.) Confirm defeq afterwards.

structure Hint where
  lemmaFn : Expr
  key : Expr
  neg : Bool

def mkHint (fn : Expr) : MetaM Hint :=
  inferType fn >>= fun type => forallTelescope type fun _ concl => do
    unless concl.isAppOfArity ``Plateau 2 do throwError "not a Plateau lemma: {fn}"
    let p := (mkApp concl.appArg! (.bvar 0)).headBeta.consumeMData
    let neg := p.isAppOf ``Not
    let pos := if neg then p.appArg!.headBeta.consumeMData else p
    return ⟨fn, pos.getAppFn, neg⟩

def Hint.hits (h : Hint) (neg : Bool) (p : Expr) : Bool :=
  neg == h.neg && (match h.key with
    | .const n _ => p.isAppOf n
    | _ => h.key == p.getAppFn)

def Hint.close (h : Hint) (a : Param) (p : Expr) : MetaM Expr := do
  let pf ← match h.lemmaFn with
    | .const n _ => mkConstWithFreshMVarLevels n
    | e => pure e
  let (xs,bis,concl) ← forallMetaTelescope (← inferType pf)
  unless ← withImplicit <| isDefEq concl.appFn!.appArg! a.ty do
    throwError "domain mismatch"
  let pred := a.pred p
  withLocalDeclD `x a.ty fun x => do
    let probe (q) := Core.betaReduce (mkApp q (idx x))
    let lhs ← probe concl.appArg!
    let rhs ← probe pred
    unless ← withImplicit <| isDefEq lhs rhs do
      throwError "failed matching{indentExpr lhs}\nagainst constant probe{indentExpr rhs}"
  for (x,bi) in xs.zip bis do
    if bi.isInstImplicit && (← instantiateMVars x).hasExprMVar then
      unless ← isDefEq x (← synthInstance (← instantiateMVars (← inferType x))) do
        throwError "instance mismatch"
  unless ← isDefEq concl.appArg! pred do
    throwError "matched probe, but not actual predicate{indentExpr pred}"
  let result ← instantiateMVars (mkAppN pf xs)
  if result.hasExprMVar then
    throwError "unsolved metavariables in{indentExpr result}"
  return result

-- Prop structures with independent fields. Build the equivalence to
-- a balanced And-tree.

partial def fields (name : Name) (ts : Array Expr) (i j : Nat) (treeProof : Expr) :
    Expr × Expr × Array Expr :=
  if i ≥ j then (mkConst ``True, mkConst ``True.intro, #[])
  else if i+1 == j then (ts[i]!, mkProj name i (.bvar 0), #[treeProof])
  else
    let k := (i+j) / 2
    let (p, hp, xs) := fields name ts i k (mkProj ``And 0 treeProof)
    let (q, hq, ys) := fields name ts k j (mkProj ``And 1 treeProof)
    (mkAnd p q, mkApp4 (mkConst ``And.intro) p q hp hq, xs ++ ys)

def asFields (a : Param) (s : Expr) (name : Name) : MetaM (Expr × Expr) :=
  withLocalDeclD `x a.hy fun x => do
    let s := s.instantiate1 x
    let info ← getConstInfoInduct name
    let mk := mkAppN (mkConst info.ctors.head! s.getAppFn.constLevels!) s.getAppArgs
    let mut type ← inferType mk
    let mut ts := #[]
    while type.isForall do
      if type.bindingDomain!.hasLooseBVars then
        throwError "plateau: unsupported dependent field of {name}"
      unless ← isProp type.bindingDomain! do throwError "plateau: not all fields proofs in {name}"
      ts := ts.push type.bindingDomain!
      type := type.bindingBody!
    let (t, pack, xs) := fields name ts 0 ts.size (.bvar 0)
    let iffPf := mkApp4 (mkConst ``Iff.intro) t s (lam t (mkAppN mk xs)) (lam s pack)
    return (t.abstract #[x], a.pred (iffPf.abstract #[x]))

abbrev Prove := Param → Bool → Expr → MetaM Expr

def binary (recFn : Prove) (a : Param) (neg : Bool) (p q : Expr) (yes no : Name)
    (flip := false) : MetaM Expr := do
  let hp ← recFn a (neg != flip) p
  let hq ← recFn a neg q
  return mkApp4 (a.arg (if neg then no else yes)) (a.pred p) (a.pred q) hp hq

def asHyper? (ty : Expr) : MetaM (Option Param) := withReducible do
  let .forallE _ d b _ ← whnf ty | return none
  if b.hasLooseBVars then return none
  unless (← whnf d).isConstOf ``UIdx do return none
  return (← getLevel b).dec.map (⟨b, ·⟩)

def quant (recFn : Prove) (a : Param) (neg univ : Bool) (y : Name) (ty body : Expr) :
    MetaM Expr := do
  -- proposition domain?
  if !body.hasLooseBVar 0 then
    if ← withLocalDeclD `x a.hy fun x => isProp (ty.instantiate1 x) then
      let q := body.lowerLooseBVars 1 1
      if univ then return ← binary recFn a neg ty q ``imp ``nimp true
      else return ← binary recFn a neg ty q ``exProp ``nexProp
  if ty.hasLooseBVars then throwError "plateau: unsupported dependent quantifier"
  let pred := a.pred (mkLambda y .default ty body)
  if let some b ← asHyper? ty then
    let rule := if univ then (if neg then ``nall else ``all) else (if neg then ``nex else ``ex)
    let pair : Param := ⟨mkApp (a.arg ``Prod [b.u]) b.ty, .max a.u b.u⟩
    let proj (n : Name) :=
      idx (mkApp2 (a.arg n [b.u]) b.ty (mkApp (.bvar 1) (.bvar 0)))
    let pf ← recFn pair neg (body.instantiateRev #[proj ``Prod.fst, proj ``Prod.snd])
    return mkApp3 (a.arg rule [b.u]) b.ty pred pf
  if univ == neg then throwError "plateau: expected Hy binder, got {ty}"
  let v ← getLevel ty
  let rule := if univ then ``countable else ``nex_countable
  let small ← synthInstance (mkApp (mkConst ``Countable [v]) ty)
  withLocalDeclD y ty fun i => do
    let pf ← recFn a neg (body.instantiate1 i)
    return mkApp4 (a.arg rule [v]) ty small pred (← mkLambdaFVars #[i] pf)

partial def prove (hints : Array Hint) (a : Param) (neg : Bool) (body : Expr) :
    MetaM Expr := withIncRecDepth do
  let p := body.headBeta.consumeMData
  unless p.hasLooseBVars do return mkApp (a.arg ``const) (polar neg p)
  let hits := hints.filter (·.hits neg p)
  if let some first := hits[0]? then
    if hits.size > 1 then
      for h in hits do
        if let some pf ← observing? (h.close a (polar neg p)) then return pf
    return ← first.close a (polar neg p)
  let recFn := prove hints
  if p.isAppOfArity ``Not 1 then
    let pf ← recFn a (!neg) p.appArg!
    return if !neg then pf else mkApp2 (a.arg ``nn) (a.pred p.appArg!) pf
  if p.isAppOfArity ``And 2 then
    return ← binary recFn a neg p.appFn!.appArg! p.appArg! ``and ``nand
  if p.isAppOfArity ``Or 2 then
    return ← binary recFn a neg p.appFn!.appArg! p.appArg! ``or ``nor
  if p.isForall then
    return ← quant recFn a neg true p.bindingName! p.bindingDomain! p.bindingBody!
  if p.isAppOfArity ``Exists 2 then
    let q := p.appArg!.liftLooseBVars 0 1
    return ← quant recFn a neg false `y p.appFn!.appArg! (mkApp q (.bvar 0)).headBeta
  if let .const n _ := p.getAppFn then
    if isStructure (← getEnv) n then
      let (q, iffPf) ← asFields a p n
      let pf ← recFn a neg q
      let lemmaName := if neg then ``ncongr else ``congr
      return mkApp4 (a.arg lemmaName) (a.pred q) (a.pred p) pf iffPf
  -- one-step head reduction
  let q ← withLocalDeclD `x a.hy fun x => do
    let e := p.instantiate1 x
    let mut q ← whnfCore e
    if q == e then q := (← unfoldDefinition? e).getD e
    if q == e then throwError "plateau: no rule for{indentExpr (a.pred (polar neg p))}"
    return q.abstract #[x]
  recFn a neg q

open Lean.Elab Tactic

/-- Prove that a predicate is a plateau (`Ultra.Plateau`).

Supports:
* logical connectives ∧, ∨, →, ¬
* quantification over `Hy T`, nondependent
* ∀ over countable types (positive), ∃ (negative)
* structure predicates with independent fields (like ∧)
* constants and `Ev` (internal dependence on the hyper-variable)

Unfolds as needed. `plateau [lemma₁, ...]` also accepts rules (by identifier).
If a subgoal predicate P has a head constant matching that of a rule (and same polarity),
one such rule *must* succeed. Ideal form (also negative, add `¬` before P):

```
lemma my_rule {A : Type*} (f : Hy (A → X)) (g : Hy (A → Y)) :
    Plateau (fun x : Hy A => P (f x) (g x))
```

Other inferable parameters and instance arguments allowed.

Limitations: goal should be determined (no metavariables). Intended for
straightforward structure/core formulas; not complete. E.g. constant bodies
not syntactically constant may fail; arguments should visibly be pointwise
internal. Use lemmas to break up large goals; unfolds if it can't find a rule.
-/
scoped syntax &"plateau" (" [" ident,* "]")? : tactic

elab_rules : tactic
 | `(tactic| plateau $[[$ids,*]]?) => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  unless type.isAppOfArity ``Plateau 2 do throwError "expected a Plateau goal"
  if type.hasExprMVar then throwError "plateau: goal contains metavariables"
  let mut hints := #[]
  for id in (ids.map (·.getElems)).getD #[] do
    let some e ← Term.resolveId? id (withInfo := true) | throwErrorAt id "unknown lemma"
    hints := hints.push (← mkHint e)
  for lemmaName in [``ev, ``nev] do
    hints := hints.push (← mkHint (← mkConstWithFreshMVarLevels lemmaName))
  let a : Param := ⟨type.appFn!.appArg!, type.getAppFn.constLevels!.head!⟩
  let pf ← prove hints a false (mkApp type.appArg! (.bvar 0))
  let pf ← instantiateMVars pf
  if pf.hasExprMVar then throwError "plateau: proof contains metavariables"
  goal.assign pf
  replaceMainGoal []

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Plateau.Tac
