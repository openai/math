module

public import OAI.MathematicalPhysics.NewtonianGravity.UltraBasic
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Routines for citing Łoś's theorem

In a context with a single ambient instance `[World]`, `transfer` turns
a goal `p` about ultrapowers into the corresponding standard
(pointwise) statement. Example:

```
set_option backward.isDefEq.respectTransparency false

open OAI.MathematicalPhysics.NewtonianGravity OAI.MathematicalPhysics.NewtonianGravity.Ul
variable [World]

example : ∀ x : Ul ℝ, 0 ≤ x ^ 2 := by
  transfer
  exact sq_nonneg

example (x : Ul ℝ) (h : 0 ≤ x) : ∃ y, y ^ 2 = x := by
  transfer [h]
  intro hx
  exact ⟨_, Real.sq_sqrt hx⟩
```

More precisely:

* Ideally, each free `x : Ul α` becomes `x.rep i`, each quantifier over
  `Ul α` becomes one over `α`, and each `std f` becomes `f`, with `i`
  a new variable introduced by the tactic. `transfer` does *not* touch
  hypotheses.
* `transfer [h1, h2, ...]` applies `transfer` on `p1 → p2 → ... → p`,
  with `p1`, `p2`, ... proved by the listed terms.
* `transfer_eventually` only asks to prove the standard statement
  *eventually* (along `World.filt`). This is an equivalence:
  `transfer_iff% p` gives a proof term for
  `p ↔ ∀ᶠ i in World.filt, ...`.

The tactic is intended for internal first-order statements involving
operations on `Ul α`. Use simple types. The following is supported:

* Logical operators, `∀` and `∃` over ultratypes or finite standard types.
* Arithmetic (+, -, *, /, min/max, abs, LE/LT etc.; casts on
  ultratypes from ℕ/ℤ/ℚ; powers to ultra-exponents and some standard
  exponents; `un` norm and hyperreal exp/log/sqrt). Scalar action of
  ultra-scalars (and nsmul/zsmul).
* Crucially: `Ul.app` (internal-function application), `std` (thus
  `std f x y ...`), `Ul.seq`, `Ul.holds` (treat ultrapower propositions
  `p : Ul Prop` as ordinary propositions), `Ul.pair`/`fst`/`snd`,
  and membership in ultransformed sets.
* `ite` of ultratype values, finite sums over standard finsets, and
  interval membership `x ∈ Set.Icc a b` etc. at ultratypes.
* If a term starts with a definition tagged `@[ultra]`, the tactic
  unfolds it. This is for nonrecursive definitions built from supported
  operations. This can include tagging a projection: the tactic reduces
  such a projection if its argument reduces to a constructor.
* `Ul.pack` (`Ul.pred`, `Ul.set` too) and `Internal`, applied to
  **transferable** lambdas (or functions which are transferable when
  viewed as lambdas): `pack` transfers to a lambda, `Internal` to `True`.
  The fallback value in `pack` is irrelevant here. Example:

  ```
  example : ∀ x : Ul ℝ, pack (fun y => x + y) 0 = x := by
    transfer
    exact fun x => add_zero x
  ```

  Given an external function with a hypothesis like `hf : Internal f`,
  usually `obtain ⟨f, rfl⟩ := hf` before transferring.

Things to know:

* Syntactic. Unrecognized propositions become atomic. Unrecognized
  terms `x` of ultratype are treated as free, yielding `x.rep i`. In
  particular the tactic doesn't expand local definitions. Such atoms
  depending on bound ultra variables block transfer.
* `transfer` tries to completely eliminate `Ul` and simplify the goal
  to a standard one, but there's no hard guarantee of how much will
  transfer. Any resulting goal suffices to prove the original statement.
* No metavariables or dependent types in the statement to transfer.
  Standard data like parameters to `std` and index sets for sums should
  *not* involve the variables being bound over ultratypes. Exception:
  `std p` at `Prop` attempts to recursively transfer `p`. In `ite` the
  Decidable instance needn't be standard (only the branches and condition
  need transfer).
* Assumes canonical instances. In particular don't shadow the World
  instance. And e.g. `+` on ultratypes is assumed to be the Lift of the
  corresponding standard `+` (not e.g. a heterogeneous instance).
  Otherwise the tactic might produce proof terms that don't typecheck.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Ul.Transfer

open Filter

/-!
## Łoś rules

For terms we give a representing sequence `T x X`. For propositions a
witness `F p P` of equivalence with an eventual proposition.
-/

@[expose] public section

universe u v

variable [World] {α : Type u} {β : Type v}

def T (x : Ul α) (X : World.ι → α) : Prop := x = seq X

def F (p : Prop) (P : World.ι → Prop) : Prop :=
  p ↔ ∀ᶠ i in World.filt, P i

/-! ### Binders -/

theorem forallRule (p : Ul α → Prop) (P : World.ι → α → Prop)
    (h : ∀ X, F (p (seq X)) (fun i => P i (X i))) :
    F (∀ x, p x) (fun i => ∀ x, P i x) :=
  seq_surjective.forall.trans ((forall_congr' h).trans (eventually_all_iff P).symm)

theorem finiteForallRule [Finite α] (p : α → Prop) (P : World.ι → α → Prop)
    (h : ∀ x, F (p x) (fun i => P i x)) :
    F (∀ x, p x) (fun i => ∀ x, P i x) :=
  (forall_congr' h).trans eventually_all.symm

theorem notRule {p P} (h : F p P) : F (¬p) (fun i => ¬P i) :=
  (not_congr h).trans Ultrafilter.eventually_not.symm

private theorem existsOfForall {p : α → Prop} {P : World.ι → β → Prop}
    (h : F (∀ x, ¬p x) (fun i => ∀ x, ¬P i x)) :
    F (∃ x, p x) (fun i => ∃ x, P i x) := by
  simpa only [not_forall, not_not] using notRule h

theorem existsRule (p : Ul α → Prop) (P : World.ι → α → Prop)
    (h : ∀ X, F (p (seq X)) (fun i => P i (X i))) :
    F (∃ x, p x) (fun i => ∃ x, P i x) :=
  existsOfForall (forallRule _ _ fun X => notRule (h X))

theorem finiteExistsRule [Finite α] (p : α → Prop) (P : World.ι → α → Prop)
    (h : ∀ x, F (p x) (fun i => P i x)) :
    F (∃ x, p x) (fun i => ∃ x, P i x) :=
  existsOfForall (finiteForallRule _ _ fun x => notRule (h x))

private theorem appSeqEq {f : Ul α → Ul β} {Y : World.ι → α → β}
    (h : ∀ X, T (f (seq X)) (fun i => Y i (X i))) :
    app (seq Y) = f := by
  funext x
  obtain ⟨X, rfl⟩ := seq_surjective x
  exact Eq.symm (h X)

theorem packRule (f : Ul α → Ul β) (Y : World.ι → α → β)
    (h : ∀ X, T (f (seq X)) (fun i => Y i (X i))) :
    T (pack f) Y := by
  rw [← appSeqEq h]
  exact pack_app _

theorem internalRule (f : Ul α → Ul β) (Y : World.ι → α → β)
    (h : ∀ X, T (f (seq X)) (fun i => Y i (X i))) :
    F (Internal f) (fun _ => True) :=
  iff_of_true ⟨_, appSeqEq h⟩ (eventually_true _)

theorem sumRule [AddCommMonoid β] (s : Finset α)
    (f : α → Ul β) (Y : World.ι → α → β)
    (h : ∀ x, T (f x) (fun i => Y i x)) :
    T (∑ x ∈ s, f x) (fun i => ∑ x ∈ s, Y i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rfl
  | @insert a s has ih =>
    unfold T at *
    simp only [Finset.sum_insert has, h a, ih]
    rfl

/-! ### Logical and atomic rules -/

theorem atomRule (x : Ul α) : T x (fun i => x.rep i) := x.seq_rep.symm

theorem propRule (p : Prop) : F p (fun _ => p) := eventually_const.symm

theorem seqRule (X : World.ι → α) : T (seq X) X := rfl

theorem stdRule (x : α) : T (std x) (fun _ => x) := rfl

theorem stdPropRule {p P} (h : F p P) : T (std p) P := by
  have : p = holds (seq P) := propext (Iff.trans h (holds_seq P).symm)
  rw [this]
  exact std_holds _

theorem holdsRule {p P} (h : T p P) : F (holds p) P := by
  rw [show p = seq P from h]; exact holds_seq P

section
variable {p q : Prop} {P Q : World.ι → Prop}

theorem andRule (h : F p P) (k : F q Q) :
    F (p ∧ q) (fun i => P i ∧ Q i) :=
  (and_congr h k).trans eventually_and.symm

theorem orRule (h : F p P) (k : F q Q) :
    F (p ∨ q) (fun i => P i ∨ Q i) :=
  (or_congr h k).trans Ultrafilter.eventually_or.symm

theorem impRule (h : F p P) (k : F q Q) :
    F (p → q) (fun i => P i → Q i) := by
  simpa only [imp_iff_not_or] using orRule (notRule h) k

theorem iffRule (h : F p P) (k : F q Q) :
    F (p ↔ q) (fun i => P i ↔ Q i) := by
  simpa only [iff_iff_implies_and_implies] using andRule (impRule h k) (impRule k h)

theorem eqPropRule (h : F p P) (k : F q Q) :
    F (p = q) (fun i => P i = Q i) := by
  simpa only [eq_iff_iff] using iffRule h k
end

theorem appRule {f : Ul (α → β)} {Y x X} (hf : T f Y) (hx : T x X) :
    T (f x) (fun i => Y i (X i)) := by
  unfold T at *
  subst f x
  rfl

/-! ### Rules for operations -/

section
variable {x y : Ul α} {X Y : World.ι → α} (hx : T x X) (hy : T y Y)
include hx hy

theorem eqRule :
    F (x = y) (fun i => X i = Y i) := by
  unfold T at hx hy; subst x y; exact seq_eq_seq

theorem leRule [LE α] :
    F (x ≤ y) (fun i => X i ≤ Y i) := by
  unfold T at hx hy; subst x y; exact Germ.coe_le

theorem geRule [LE α] :
    F (x ≥ y) (fun i => X i ≥ Y i) := by
  unfold T at hx hy; subst x y; exact Germ.coe_le

theorem ltRule [Preorder α] :
    F (x < y) (fun i => X i < Y i) := by
  unfold T at hx hy; subst x y; exact Germ.coe_lt

theorem gtRule [Preorder α] :
    F (x > y) (fun i => X i > Y i) := by
  unfold T at hx hy; subst x y; exact Germ.coe_lt

theorem addRule [Add α] :
    T (x + y) (fun i => X i + Y i) := by
  unfold T at hx hy; subst x y; rfl

theorem subRule [Sub α] :
    T (x - y) (fun i => X i - Y i) := by
  unfold T at hx hy; subst x y; rfl

theorem mulRule [Mul α] :
    T (x * y) (fun i => X i * Y i) := by
  unfold T at hx hy; subst x y; rfl

theorem divRule [Div α] :
    T (x / y) (fun i => X i / Y i) := by
  unfold T at hx hy; subst x y; rfl

theorem maxRule [Max α] :
    T (max x y) (fun i => max (X i) (Y i)) := by
  unfold T at hx hy; subst x y; rfl

theorem minRule [Min α] :
    T (min x y) (fun i => min (X i) (Y i)) := by
  unfold T at hx hy; subst x y; rfl

theorem neRule : F (x ≠ y) (fun i => X i ≠ Y i) := notRule (eqRule hx hy)

end

section
variable {x : Ul α} {y : Ul β} {X : World.ι → α} {Y : World.ι → β}
  (hx : T x X) (hy : T y Y)
include hx hy

theorem memRule [Membership α β] : F (x ∈ y) (fun i => X i ∈ Y i) := by
  unfold T at hx hy; subst x y
  exact holds_seq (fun i => X i ∈ Y i)

theorem smulRule [SMul α β] : T (x • y) (fun i => X i • Y i) := by
  unfold T at hx hy; subst x y; rfl

theorem powRule [Pow α β] : T (x ^ y) (fun i => X i ^ Y i) := by
  unfold T at hx hy; subst x y; rfl

end

section
variable {x : Ul α} {X : World.ι → α} (hx : T x X)
include hx

theorem negRule [Neg α] : T (-x) (fun i => -X i) := by
  unfold T at hx; subst x; rfl

theorem invRule [Inv α] : T x⁻¹ (fun i => (X i)⁻¹) := by
  unfold T at hx; subst x; rfl

theorem absRule [Lattice α] [AddGroup α] : T |x| (fun i => |X i|) := by
  unfold T at hx; subst x; rfl

theorem nsmulRule [AddMonoid α] (n : ℕ) : T (n • x) (fun i => n • X i) := by
  unfold T at hx; subst x; rfl

theorem zsmulRule [AddGroup α] (n : ℤ) : T (n • x) (fun i => n • X i) := by
  unfold T at hx; subst x; rfl

theorem npowRule [Monoid α] (n : ℕ) : T (x ^ n) (fun i => X i ^ n) := by
  unfold T at hx; subst x; rfl

-- Ul α has no DivInvMonoid generally yet, use Field
theorem zpowRule [Field α] (n : ℤ) : T (x ^ n) (fun i => X i ^ n) := by
  unfold T at hx; subst x; rfl

end

theorem rpowRule {x : Ul ℝ} {X} (hx : T x X) (r : ℝ) :
    T (x ^ r) (fun i => X i ^ r) := by unfold T at hx; subst x; rfl

theorem zeroRule [Zero α] : T (0 : Ul α) (fun _ => 0) := rfl

theorem oneRule [One α] : T (1 : Ul α) (fun _ => 1) := rfl

theorem natCastRule [NatCast α] (n : ℕ) : T (n : Ul α) (fun _ => n) := rfl

theorem intCastRule [IntCast α] (n : ℤ) : T (n : Ul α) (fun _ => n) := rfl

theorem ofNatRule [NatCast α] (n : ℕ) [n.AtLeastTwo] :
    T (OfNat.ofNat n : Ul α) (fun _ => OfNat.ofNat n) := rfl

theorem ratCastRule [Field α] (n : ℚ) : T (n : Ul α) (fun _ => n) := by
  rw [Rat.cast_def, Rat.cast_def]
  rfl

theorem ofScientificRule [Field α] (m : ℕ) (b : Bool) (n : ℕ) :
    T (OfScientific.ofScientific m b n : Ul α)
      (fun _ => OfScientific.ofScientific m b n) := by
  have cast (q : ℚ≥0) : T (q : Ul α) (fun _ => q) := by
    rw [NNRat.cast_def, NNRat.cast_def]
    rfl
  simpa only [NNRat.cast_ofScientific] using cast (OfScientific.ofScientific m b n)

open Classical in
theorem iteRule {p P} {x y : Ul α} {X Y} {inst : Decidable p}
    (h : F p P) (hx : T x X) (hy : T y Y) :
    T (if p then x else y) (fun i => if P i then X i else Y i) := by
  unfold T at *
  by_cases hp : p
  · rw [ite_eq_left hp, hx]
    exact seq_eq_seq.mpr ((h.mp hp).mono fun _ hi => (ite_eq_left hi).symm)
  · rw [ite_eq_right hp, hy]
    exact seq_eq_seq.mpr (((notRule h).mp hp).mono fun _ hi => (ite_eq_right hi).symm)

/-! ### Final packaging -/

theorem toIff {p P} (h : F p P) : p ↔ ∀ᶠ i in World.filt, P i := h

theorem ofEventually {p P} (h : F p P) (h' : ∀ᶠ i in World.filt, P i) : p :=
  h.mpr h'

theorem ofForall {p P} (h : F p P) (h' : ∀ i, P i) : p :=
  ofEventually h (Eventually.of_forall h')

end

/-!
## Implementation

A recursive traversal builds a proof from the rules above, keeping
computational and proof overhead small.
-/

open Lean Meta

public meta initialize unfoldAttr : TagAttribute ←
  registerTagAttribute `ultra "unfold this definition in the transfer tactic"

public meta section

private structure Result where
  /-- The representing sequence. -/
  seq : Expr
  /-- Proof of T or F. -/
  proof : Expr
deriving Inhabited

private structure Ctx where
  world : Expr
  index : Expr

private abbrev M := ReaderT Ctx (StateRefT (Std.HashMap Expr Result) MetaM)

private def run {α : Type} (x : M α) : MetaM α := do
  let world ← synthInstance (mkConst ``World)
  (x { world, index := mkApp (mkConst ``World.ι) world }).run' {}

/-- Apply a transfer rule. For efficiency builds raw applications,
like many Lean tactics. Assumes standard instances (esp. single `World`). -/
private def rule (nm : Name) (tys params : Array Expr) : M Result := do
  let mut args := #[(← read).world] ++ tys
  let f := mkConst nm (← tys.toList.mapM fun x => getDecLevel x)
  let mut type := (← inferType f)
  for _ in args do type := type.bindingBody!
  let mut k := 0
  repeat
    let .forallE _ d b bi := type | break
    if bi.isInstImplicit then
      args := args.push (← synthInstance (d.instantiateRev args))
    else
      args := args.push params[k]!
      k := k + 1
    type := b
  let seq := type.appArg!.instantiateBetaRevRange 0 args.size args
  return { seq, proof := mkAppN f args }

/--
Under an Ul binder: replace `x` with `seq X`, transfer recursively, then
abstract over `X i` in the resulting formula to obtain an internal family.
Standard binders (finite types, sums) are simpler.
-/
private def under (visit : Expr → M Result) (ul : Bool) (α f : Expr) :
    M (Expr × Expr) := do
  let { world, index } ← read
  let name := if f.isLambda then f.bindingName! else `x
  let type ← if ul then mkArrow index α else pure α
  let cache ← get
  let res ← withLocalDeclD name type fun X => do
    let x ← if ul then
        pure <| mkApp3 (mkConst ``seq [← getDecLevel α]) world α X
      else pure X
    let r ← visit (mkApp f x)
    let proof ← mkLambdaFVars #[X] r.proof
    let Y ← withLocalDeclD `i index fun i => do
      let body := r.seq.beta #[i]
      let lam ← if !ul then mkLambdaFVars #[X] body
        else withLocalDeclD name α fun y => do
          let Xi := mkApp X i
          let body := body.replace fun e => if e == Xi then some y else none
          mkLambdaFVars #[y] body
      mkLambdaFVars #[i] lam
    if Y.containsFVar X.fvarId! then
      throwError "transfer: opaque atom still depends on binder {X} in{indentExpr Y}"
    return (Y, proof)
  modify fun _ => cache
  return res

private def ul? (e : Expr) : M (Option Expr) := do
  if e.isAppOfArity ``Ul 2 then return some e.appArg!
  return (← whnfUntil e ``Ul).map (·.appArg!)

/-- Unfold tagged definitions and built-in lifted operations. -/
private def step? (e : Expr) : M (Option Expr) := do
  match e.getAppFn with
  | .const n _ =>
    if [``pred, ``set, ``pair, ``fst, ``snd, ``un, ``sqrt, ``log, ``exp,
        ``Set.ofPred, ``Set.Icc, ``Set.Ico, ``Set.Ioc, ``Set.Ioo,
        ``Set.Iic, ``Set.Iio, ``Set.Ici, ``Set.Ioi].contains n ||
        unfoldAttr.hasTag (← getEnv) n then
      let some e' ← unfoldDefinition? e | throwError "transfer: cannot unfold {e}"
      if let .proj .. := e'.getAppFn then
        return (← reduceProj? e'.getAppFn).map fun f => mkAppN f e'.getAppArgs
      return some e'
    else return none
  | .lam .. =>
    if e.isApp then return some e.headBeta else return none
  | .letE _ _ v b _ => return some <| mkAppN (b.instantiate1 v) e.getAppArgs
  | .mdata _ f => return some <| mkAppN f e.getAppArgs
  | _ => return none

private def atom (e : Expr) : M Result := do
  if let some α ← ul? (← inferType e) then
    rule ``atomRule #[α] #[e]
  else
    rule ``propRule #[] #[e]

private abbrev Visit := Expr → M Result

private def bin (visit : Visit) (nm : Name) (x y : Expr) (types : Array Expr := #[]) :
    M Result := do
  let X ← visit x
  let Y ← visit y
  rule nm types #[x, y, X.seq, Y.seq, X.proof, Y.proof]

private def unary (visit : Visit) (nm : Name) (x : Expr) (types more : Array Expr := #[]) :
    M Result := do
  let X ← visit x
  rule nm types (#[x, X.seq, X.proof] ++ more)

/-- Homogeneous binary relation or operation. -/
private def hom (visit : Visit) (e : Expr) (nm : Name) (type x y : Expr) :
    M Result := do
  let some α ← ul? type | atom e
  bin visit nm x y #[α]

/-- Binder rule. `f` last argument in the input expression (binder body). -/
private def binder (visit : Visit) (nm : Name) (ul : Bool) (α f : Expr)
    (types params : Array Expr := #[]) : M Result := do
  let (Y, pf) ← under visit ul α f
  rule nm (#[α] ++ types) (params ++ #[f, Y, pf])

private def quant (visit : Visit) (e : Expr) (ex : Bool) (domain p : Expr) :
    M Result := do
  if let some α ← ul? domain then
    binder visit (if ex then ``existsRule else ``forallRule) true α p
  else
    -- Binder over finite standard type
    let u ← getLevel domain
    if let some _ := u.dec then
      let finite := mkApp (mkConst ``Finite [u]) domain
      if (← synthInstance? finite).isSome then
        return ← binder visit (if ex then ``finiteExistsRule else ``finiteForallRule)
          false domain p
    atom e

private def arithmetic (visit : Visit) (e : Expr) : M Result := do
  let some α ← ul? (← inferType e) | rule ``propRule #[] #[e]
  match_expr e with
  | Neg.neg _ _ x => unary visit ``negRule x #[α]
  | Inv.inv _ _ x => unary visit ``invRule x #[α]
  | abs _ _ _ x => unary visit ``absRule x #[α]
  | HAdd.hAdd _ _ _ _ x y => bin visit ``addRule x y #[α]
  | HSub.hSub _ _ _ _ x y => bin visit ``subRule x y #[α]
  | HMul.hMul _ _ _ _ x y => bin visit ``mulRule x y #[α]
  | HDiv.hDiv _ _ _ _ x y => bin visit ``divRule x y #[α]
  | Add.add _ _ x y => bin visit ``addRule x y #[α]
  | Sub.sub _ _ x y => bin visit ``subRule x y #[α]
  | Mul.mul _ _ x y => bin visit ``mulRule x y #[α]
  | Div.div _ _ x y => bin visit ``divRule x y #[α]
  | Max.max _ _ x y => bin visit ``maxRule x y #[α]
  | Min.min _ _ x y => bin visit ``minRule x y #[α]
  | Nat.cast _ _ n => rule ``natCastRule #[α] #[n]
  | Int.cast _ _ n => rule ``intCastRule #[α] #[n]
  | Rat.cast _ _ n => rule ``ratCastRule #[α] #[n]
  | OfScientific.ofScientific _ _ m b n => rule ``ofScientificRule #[α] #[m, b, n]
  | OfNat.ofNat _ n _ =>
    match n.rawNatLit? with
    | some 0 => rule ``zeroRule #[α] #[]
    | some 1 => rule ``oneRule #[α] #[]
    | _ => rule ``ofNatRule #[α] #[n]
  | HSMul.hSMul t _ _ _ x y =>
    if let some β ← ul? t then bin visit ``smulRule x y #[β, α]
    else if t.isConstOf ``Nat then unary visit ``nsmulRule y #[α] #[x]
    else if t.isConstOf ``Int then unary visit ``zsmulRule y #[α] #[x]
    else atom e
  | HPow.hPow _ t _ _ x y =>
    if let some β ← ul? t then bin visit ``powRule x y #[α, β]
    else if t.isConstOf ``Nat then unary visit ``npowRule x #[α] #[y]
    else if t.isConstOf ``Int then unary visit ``zpowRule x #[α] #[y]
    else if t.isConstOf ``Real then unary visit ``rpowRule x #[] #[y]
    else atom e
  | Finset.sum t _ _ s f =>
    binder visit ``sumRule false t f #[α] #[s]
  | ite _ p d x y =>
    let P ← visit p
    let X ← visit x
    let Y ← visit y
    rule ``iteRule #[α] #[p, P.seq, x, y, X.seq, Y.seq, d, P.proof, X.proof, Y.proof]
  | _ => rule ``atomRule #[α] #[e]

private def translateStep (visit : Visit) (e : Expr) : M Result := do
  if let some e' ← step? e then return ← visit e'
  if let .forallE n p q bi := e then
    if !q.hasLooseBVars && (← isProp p) then
      return ← bin visit ``impRule p q
    return ← quant visit e false p (.lam n p q bi)
  match_expr e with
  | Not p => unary visit ``notRule p
  | And p q => bin visit ``andRule p q
  | Or p q => bin visit ``orRule p q
  | Iff p q => bin visit ``iffRule p q
  | Exists t p => quant visit e true t p
  | pack _ α β f => binder visit ``packRule true α f #[β]
  | Internal _ α β f => binder visit ``internalRule true α f #[β]
  | app _ α β f x =>
    let Y ← visit f
    let X ← visit x
    rule ``appRule #[α, β] #[f, Y.seq, x, X.seq, Y.proof, X.proof]
  | holds _ p => unary visit ``holdsRule p
  | std _ α x =>
    if α.isProp then unary visit ``stdPropRule x else rule ``stdRule #[α] #[x]
  | seq _ α X => rule ``seqRule #[α] #[X]
  | Eq t x y =>
    if t.isProp then bin visit ``eqPropRule x y else hom visit e ``eqRule t x y
  | Ne t x y => hom visit e ``neRule t x y
  | LE.le t _ x y => hom visit e ``leRule t x y
  | GE.ge t _ x y => hom visit e ``geRule t x y
  | LT.lt t _ x y => hom visit e ``ltRule t x y
  | GT.gt t _ x y => hom visit e ``gtRule t x y
  | Membership.mem t s _ y x =>
    let some α ← ul? t | atom e
    if s.isAppOfArity ``Set 1 then return ← visit (mkApp y x)
    let some β ← ul? s | atom e
    bin visit ``memRule x y #[α, β]
  | _ => arithmetic visit e

private partial def translate (e : Expr) : M Result := do
  if let some r := (← get)[e]? then return r
  let r ← withIncRecDepth <| translateStep translate e
  modify (·.insert e r)
  return r

private def translateProp (p : Expr) : MetaM Result := do
  unless ← isProp p do throwError "transfer: proposition expected"
  if p.hasMVar then throwError "transfer: unexpected metavariables"
  let r ← run (translate p)
  return { r with seq := ← Core.betaReduce r.seq }

open Lean.Elab Tactic

private def runTactic (ev : Bool) (hs : Array (TSyntax `term)) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let args ← hs.mapM fun h => elabTerm h none
  let goal ← args.foldrM (init := ← g.getType) fun h q => do
    let p ← inferType h
    unless ← isProp p do throwError "transfer: proof expected, not {h}"
    mkArrow p q
  let p ← instantiateMVars goal
  let w ← synthInstance (mkConst ``World)
  let r ← translateProp p
  let base := mkApp4 (mkConst (if ev then ``ofEventually else ``ofForall))
    w p r.seq r.proof
  let d := (← inferType base).bindingDomain!
  let sub ← mkFreshExprSyntheticOpaqueMVar d
  unless ← g.checkedAssign (mkAppN (mkApp base sub) args) do
    throwError "transfer: failed to assign goal"
  if ev then replaceMainGoal [sub.mvarId!]
  else
    let (_, subgoal) ← sub.mvarId!.intro1
    replaceMainGoal [subgoal]

syntax &"transfer" (" [" term,* "]")? : tactic
syntax &"transfer_eventually" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| transfer $[[$hs,*]]?) => runTactic false (hs.map (·.getElems) |>.getD #[])
  | `(tactic| transfer_eventually $[[$hs,*]]?) =>
    runTactic true (hs.map (·.getElems) |>.getD #[])

elab "transfer_iff% " p:term : term => do
  let e ← Term.elabTermAndSynthesize p (some (mkSort 0))
  let e ← instantiateMVars e
  let r ← translateProp e
  return mkApp4 (mkConst ``toIff) (← synthInstance (mkConst ``World)) e r.seq r.proof

end
end OAI.MathematicalPhysics.NewtonianGravity.Ul.Transfer
