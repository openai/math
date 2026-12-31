module

public import OAI.Geometry.Langlands.EF.FS.FastSum
public import OAI.Geometry.Langlands.EF.FubiniDefs
public import Mathlib.Basic.Finite.Sigma

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF

universe u v
variable {A : Type u} {B : Type v} {R : Type*} [CommSemiring R]

/-- Sum over terms satisfying a predicate. Output form of `fubini_iv`. -/
def wsum (p : A → Prop) (f : A → R) := ∑ᶠ a, ivR (p a) * f a

namespace Fubini

structure IsSum (x : R) (A : Type*) (f : A → R) : Prop where
  fin : Finite A
  eqn : x = ∑ᶠ a, f a

section
variable {x y : R} {f : A → R} {g : B → R}

theorem atom (x : R) : IsSum x Unit (fun _ => x) :=
  ⟨inferInstance, by rw [finsum_unique]⟩

theorem leaf [Finite A] (f : A → R) : IsSum (∑ᶠ a, f a) A f :=
  ⟨inferInstance, rfl⟩

theorem left (h : IsSum x A f) (y : R) :
    IsSum (x * y) A (fun a => f a * y) := by
  have := h.fin
  exact ⟨this, by rw [h.eqn, FS.sum_mul]⟩

theorem right (x : R) (k : IsSum y B g) :
    IsSum (x * y) B (fun b => x * g b) := by
  have := k.fin
  exact ⟨this, by rw [k.eqn, FS.mul_sum]⟩

theorem both (h : IsSum x A f) (k : IsSum y B g) :
    IsSum (x * y) (A × B) (fun i => f i.1 * g i.2) := by
  have := h.fin; have := k.fin
  refine ⟨inferInstance, ?_⟩
  rw [h.eqn, k.eqn, FS.sum_mul, FS.sum_prod_type]
  simp only [FS.mul_sum]

end

section
variable [Finite A] {b : A → Type v} {x : A → R} {f : ∀ a, b a → R}

theorem sumDep (h : ∀ a, IsSum (x a) (b a) (f a)) :
    IsSum (∑ᶠ a, x a) (Sigma b) (fun i => f i.1 i.2) := by
  have : ∀ a, Finite (b a) := fun a => (h a).fin
  refine ⟨inferInstance, ?_⟩
  rw [FS.sum_sigma]
  exact finsum_congr fun a => (h a).eqn

theorem prod (h : ∀ a, IsSum (x a) (b a) (f a)) :
    IsSum (∏ᶠ a, x a) (∀ a, b a) (fun i => ∏ᶠ a, f a (i a)) := by
  have : ∀ a, Finite (b a) := fun a => (h a).fin
  refine ⟨inferInstance, ?_⟩
  exact (finprod_congr fun a => (h a).eqn).trans (FS.prod_sum f)

/- Need `Finite B` independent of inhabitation of `A`?
No; product empty when A empty. -/
theorem sumPlain (B : Type v) {f : A → B → R} (h : ∀ a, IsSum (x a) B (f a)) :
    IsSum (∑ᶠ a, x a) (A × B) (fun i => f i.1 i.2) := by
  have : Finite (A × B) := by
    cases isEmpty_or_nonempty A with
    | inl _ => infer_instance
    | inr ha => have := (h ha.some).fin; infer_instance
  refine ⟨this, ?_⟩
  exact (finsum_congr fun a => (h a).eqn).trans
    (finsum_curry (fun i : A × B => f i.1 i.2) (Set.toFinite _)).symm

end

/-- Predicate factors only. -/
def Pure (x : R) (p : Prop) : Prop := x = ivR p

/-- Predicate and ordinary factors. -/
def Mixed (x : R) (p : Prop) (x' : R) : Prop := x = ivR p * x'

section
variable {x y x' y' : R} {p q : Prop}

theorem iv (R : Type*) [CommSemiring R] (p : Prop) : Pure (ivR p : R) p := rfl

theorem pe (h : Pure x p) (y : R) : Mixed (x * y) p y :=
  congrArg (· * y) h
theorem ep (x : R) (k : Pure y q) : Mixed (x * y) q x := by
  rw [mul_comm]; exact pe k _

theorem me (h : Mixed x p x') (y : R) : Mixed (x * y) p (x' * y) := by
  unfold Mixed at *
  rw [h, mul_assoc]
theorem em (x : R) (k : Mixed y q y') : Mixed (x * y) q (x * y') := by
  rw [mul_comm, mul_comm x y']; exact me k _

theorem pp (h : Pure x p) (k : Pure y q) : Pure (x * y) (p ∧ q) := by
  unfold Pure at *
  rw [h, k, ivR_and]
theorem pm (h : Pure x p) (k : Mixed y q y') : Mixed (x * y) (p ∧ q) y' := by
  unfold Pure Mixed at *
  rw [h, k, ivR_and, mul_assoc]
theorem mp (h : Mixed x p x') (k : Pure y q) : Mixed (x * y) (p ∧ q) x' := by
  rw [mul_comm, and_comm]; exact pm k h
theorem mm (h : Mixed x p x') (k : Mixed y q y') : Mixed (x * y) (p ∧ q) (x' * y') := by
  unfold Mixed at *
  rw [h, k, ivR_and, mul_mul_mul_comm]

end

section
variable {x x' : A → R} {p : A → Prop}

theorem prodP [Finite A] (h : ∀ a, Pure (x a) (p a)) :
    Pure (∏ᶠ a, x a) (∀ a, p a) := by
  unfold Pure
  rw [ivR_forall]
  exact finprod_congr h

theorem prodM [Finite A] (h : ∀ a, Mixed (x a) (p a) (x' a)) :
    Mixed (∏ᶠ a, x a) (∀ a, p a) (∏ᶠ a, x' a) := by
  unfold Mixed
  rw [ivR_forall, ← FS.prod_mul]
  exact finprod_congr h

theorem finishE (x : A → R) : (∑ᶠ a, x a) = wsum (fun _ => True) x := by
  simp [wsum]

theorem finishP (h : ∀ a, Pure (x a) (p a)) :
    (∑ᶠ a, x a) = wsum p (fun _ => 1) :=
  finsum_congr fun a => by rw [mul_one]; exact h a

theorem finishM (h : ∀ a, Mixed (x a) (p a) (x' a)) :
    (∑ᶠ a, x a) = wsum p x' :=
  finsum_congr h

end

end Fubini

theorem wsum_subtype (p : A → Prop) (f : A → R) :
    wsum p f = ∑ᶠ a : Subtype p, f a := by
  rw [finsum_subtype_eq_finsum_cond]
  refine finsum_congr fun a => ?_
  by_cases h : p a <;> simp [h]

variable {p p' : A → Prop} {q : B → Prop} {f f' : A → R} {g : B → R}

theorem wsum_congr (h : ∀ a, p a ↔ p' a) (k : ∀ a, p a → f a = f' a) :
    wsum p f = wsum p' f' := by
  refine finsum_congr fun a => ?_
  rw [← propext (h a)]
  exact ivR_mul_eq _ _ (k a)

theorem wsum_equiv (e : Subtype p ≃ Subtype q) (k : ∀ a : Subtype p, f a = g (e a)) :
    wsum p f = wsum q g := by
  rw [wsum_subtype, wsum_subtype, ← finsum_comp_equiv e]
  exact finsum_congr k

theorem wsum_inv (i : ∀ a, p a → B) (j : ∀ b, q b → A)
    (hi : ∀ a ha, q (i a ha)) (hj : ∀ b hb, p (j b hb))
    (hji : ∀ a ha hb, j (i a ha) hb = a) (hij : ∀ b hb ha, i (j b hb) ha = b)
    (k : ∀ a ha, f a = g (i a ha)) :
    wsum p f = wsum q g :=
  wsum_equiv
    ⟨fun a => ⟨_, hi a a.2⟩, fun b => ⟨_, hj b b.2⟩,
     fun _ => Subtype.ext (hji ..), fun _ => Subtype.ext (hij ..)⟩ (fun _ => k _ _)

theorem wsum_rel (r : A → B → Prop)
    (left : ∀ a, p a → ∃ b, q b ∧ r a b)
    (right : ∀ b, q b → ∃ a, p a ∧ r a b)
    (uniqueLeft : ∀ a a' b, p a → p a' → q b → r a b → r a' b → a = a')
    (uniqueRight : ∀ a b b', p a → q b → q b' → r a b → r a b' → b = b')
    (k : ∀ a b, p a → q b → r a b → f a = g b) :
    wsum p f = wsum q g := by
  choose i hi li using left
  choose j hj lj using right
  exact wsum_inv i j hi hj
    (fun a ha hb => uniqueLeft _ a _ (hj _ hb) ha hb (lj _ hb) (li _ ha))
    (fun b hb ha => uniqueRight _ _ b ha (hi _ ha) hb (li _ ha) (lj _ hb))
    (fun _ ha => k _ _ ha (hi _ ha) (li _ ha))

theorem wsum_zero (k : ∀ a, p a → f a = 0) : wsum p f = 0 := by
  rw [wsum_subtype, finsum_congr (show ∀ a : Subtype p, f a = 0 from fun a => k a a.2)]
  simp

theorem wsum_single (a : A) (ha : p a) (k : ∀ b, p b → b ≠ a → f b = 0) :
    wsum p f = f a := by
  rw [wsum_subtype]
  exact finsum_eq_single _ (⟨a, ha⟩ : Subtype p) (fun b h => k b b.2 (h <| Subtype.ext ·))

@[simp] theorem wsum_unit (p : Unit → Prop) (f : Unit → R) :
    wsum p f = ivR (p ()) * f () := by
  simp [wsum, finsum_unique]

/-- For pulling apart nonzero assumptions (e.g. in `FS.sum_inv_pair`). -/
theorem fubini_nonzero_prod [Nontrivial R] [NoZeroDivisors R] [Finite A] (f : A → R) :
    (∏ᶠ a, f a) ≠ 0 ↔ ∀ a, f a ≠ 0 :=
  ⟨fun h a ha => h (finprod_eq_zero f a ha (Set.toFinite _)), finprod_ne_zero⟩

theorem fubini_nonzero_iv [Nontrivial R] (p : Prop) : (ivR p : R) ≠ 0 ↔ p := by
  by_cases h : p <;> simp [h]

end OAI.Geometry.Langlands.EF

end
end

public meta section
namespace OAI.Geometry.Langlands.EF.Fubini

open Lean Meta Elab Tactic

private def isMul (e : Expr) : Bool :=
  e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Mul.mul 4

private def binderName (f : Expr) : Name := if f.isLambda then f.bindingName! else `a

private def head (e : Expr) : MetaM Expr :=
  withConfig (fun cfg => { cfg with zetaDelta := false }) (whnfCore e)

/-- Build an `IsSum` proof; none if no sums. -/
private partial def normalize? (e : Expr) : MetaM (Option Expr) := do
  let e ← head e
  if isMul e then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    match ← normalize? x, ← normalize? y with
    | none, none => return none
    | some h, none => return some (← mkAppM ``left #[h, y])
    | none, some k => return some (← mkAppM ``right #[x, k])
    | some h, some k => return some (← mkAppM ``both #[h, k])
  let sum := e.isAppOfArity ``finsum 4
  unless sum || e.isAppOfArity ``finprod 4 do return none
  let A := e.getArg! 1
  let f := e.appArg!
  let pair? ← withLocalDeclD (binderName f) A fun a => do
    let some h ← normalize? (mkApp f a) | return none
    let st ← inferType h
    let B ← Core.betaReduce st.appFn!.appArg!
    let plain? := if B.containsFVar a.fvarId! then none else some B
    return some (← mkLambdaFVars #[a] h, plain?)
  let some (h, plain?) := pair?
    | if sum then return some (← mkAppM ``leaf #[f]) else return none
  unless sum do return some (← mkAppM ``prod #[h])
  match plain? with
  | some B => return some (← mkAppM ``sumPlain #[B, h])
  | none => return some (← mkAppM ``sumDep #[h])

private inductive Split
| empty
| pred (h : Expr)
| mixed (h : Expr)
deriving Inhabited

private def Split.mapM (f : Expr → MetaM Expr) : Split → MetaM Split
  | .empty => return .empty
  | .pred h => return .pred (← f h)
  | .mixed h => return .mixed (← f h)

/-- Separate predicates from an expression using multiplication/products. -/
private partial def separate (R e : Expr) : MetaM Split := do
  let e ← head e
  if isMul e then
    let x := e.appFn!.appArg!
    let y := e.appArg!
    match ← separate R x, ← separate R y with
    | .empty, .empty => return .empty
    | .pred h, .empty => return .mixed (← mkAppM ``pe #[h, y])
    | .mixed h, .empty => return .mixed (← mkAppM ``me #[h, y])
    | .empty, .pred k => return .mixed (← mkAppM ``ep #[x, k])
    | .empty, .mixed k => return .mixed (← mkAppM ``em #[x, k])
    | .pred h, .pred k => return .pred (← mkAppM ``pp #[h, k])
    | .pred h, .mixed k => return .mixed (← mkAppM ``pm #[h, k])
    | .mixed h, .pred k => return .mixed (← mkAppM ``mp #[h, k])
    | .mixed h, .mixed k => return .mixed (← mkAppM ``mm #[h, k])
  if e.isAppOfArity ``finprod 4 then
    let f := e.appArg!
    let s ← withLocalDeclD (binderName f) (e.getArg! 1) fun a => do
      (← separate R (mkApp f a)).mapM (mkLambdaFVars #[a])
    match s with
    | .empty => return .empty
    | .pred h => return .pred (← mkAppM ``prodP #[h])
    | .mixed h => return .mixed (← mkAppM ``prodM #[h])
  if e.isAppOfArity ``ivR 4 || e.isAppOfArity `OAI.Geometry.Langlands.EF.iv 1 then
    return .pred (← mkAppM ``iv #[R, e.appArg!])
  return .empty

private def checkedEqn (e h : Expr) : MetaM (Expr × Expr) := do
  let some (_, l, r) := (← inferType h).eq? | throwError "expected equation"
  unless ← isDefEq e l do throwError "unexpected lhs:{indentExpr l}"
  let r ← Core.betaReduce r
  let eq ← mkEq e r
  let pr := mkApp2 (.const ``id [Level.zero]) eq h
  return (r, pr)

private def separateAll (e : Expr) : MetaM (Expr × Expr) := do
  let e' ← head e
  unless e'.isAppOfArity ``finsum 4 do throwError "expected finsum"
  let R := e'.getArg! 0
  let f := e'.appArg!
  let s ← withLocalDeclD (binderName f) (e'.getArg! 1) fun a => do
    (← separate R (mkApp f a)).mapM (mkLambdaFVars #[a])
  let h ← match s with
  | .empty => mkAppM ``finishE #[f]
  | .pred h => mkAppM ``finishP #[h]
  | .mixed h => mkAppM ``finishM #[h]
  checkedEqn e h

private def normalize (sep : Bool) (e : Expr) : MetaM (Expr × Expr) := do
  let h ← match ← normalize? e with
  | none => mkAppM ``atom #[e]
  | some h => pure h
  let (r, p) ← checkedEqn e (← mkAppM ``IsSum.eqn #[h])
  if sep then
    let (t, q) ← separateAll r
    return (t, ← mkEqTrans p q)
  else return (r, p)

private def runEq (f : Expr → MetaM (Expr × Expr)) : TacticM Unit :=
  liftMetaTactic fun g => g.withContext do
    let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | throwError "expected equality"
    let (l', p) ← f l
    let (r', q) ← f r
    let k ← mkFreshExprSyntheticOpaqueMVar (← mkEq l' r')
    g.assign (← mkEqTrans p (← mkEqTrans k (← mkEqSymm q)))
    return [k.mvarId!]

private def runConv (f : Expr → MetaM (Expr × Expr)) : TacticM Unit :=
  withMainContext do
    let (e, p) ← f (← instantiateMVars (← Conv.getLhs))
    Conv.updateLhs e p

/-- Normalize both sides to a single outer sum over a finite type.
-/
elab &"fubini" : tactic => runEq (normalize false)

/-- `fubini`, then separate predicate indicators, outputting `wsum` on both sides. -/
elab &"fubini_iv" : tactic => runEq (normalize true)

/-- Separate predicates in the body of a sum on both sides (without `fubini`). -/
elab &"sep_iv" : tactic => runEq separateAll

elab &"fubini" : conv => runConv (normalize false)
elab &"fubini_iv" : conv => runConv (normalize true)
elab &"sep_iv" : conv => runConv separateAll

end OAI.Geometry.Langlands.EF.Fubini
