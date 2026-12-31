module

public import OAI.Analysis.AsymptoticField.Sequence
public import OAI.Analysis.AsymptoticField.Point
public import Mathlib.Order.Filter.FilterProduct


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite

open Filter

/-- The ultrapower. -/
abbrev Hyper (α : Type) := Germ (ultra : Filter ℕ) α

variable {α β : Type}

/-- Class of a sequence in the ultrapower. -/
def Hyper.mk (x : RepresentativeSequence α) : Hyper α := Germ.ofFun x

/-- Constant class. -/
def Hyper.std (x : α) : Hyper α := Germ.const x

/-- Arbitrary representative. Prefer to manipulate `x` itself (e.g. with `transfer`),
as `seq` does not preserve operations. -/
def Hyper.seq (x : Hyper α) : RepresentativeSequence α := Quotient.out x

theorem Hyper.mk_seq (x : Hyper α) : Hyper.mk x.seq = x := Quotient.out_eq _

theorem Hyper.mk_eq {x y : RepresentativeSequence α} :
    Hyper.mk x = Hyper.mk y ↔ (Ev i, x i = y i) := Germ.coe_eq

/-- Truth in the ultrapower, i.e. on a set in the ultrafilter. -/
def Hyper.truth (p : Hyper Prop) : Prop := Germ.LiftPred (fun x => x) p

/-- Apply an internal function. We coerce internal function objects to functions. -/
def Hyper.app (f : Hyper (α → β)) (x : Hyper α) : Hyper β :=
  Germ.map₂ (fun f x => f x) f x

instance : CoeFun (Hyper (α → β)) (fun _ => Hyper α → Hyper β) := ⟨Hyper.app⟩

/-- Used by the `⌜...⌝` notation below. -/
def Hyper.splice (x : Hyper α) (f : Hyper (α → β)) : Hyper β := f x

instance : Model (Hyper α) (fun _ => α) where
  rel x z := Hyper.mk x = z
  sound' h k := h.symm.trans k
  exists' x := ⟨_, x.mk_seq⟩

namespace Hyper.Transfer

/-!
## Transfer

A small proof system to represent internal expressions by corresponding
sequences of standard expressions. We recognize terms by unfolding to
`Germ.map`, `Germ.map₂`, etc.; see `lowerTerm`. Formulas allow
connectives and quantifiers; `lower` handles these in the usual way.

* `Term x r`: the sequence `r` represents `x`.
* `Form p P`: proposition `p` is equivalent to its representative
  `P` being eventually true (along our ultrafilter).

The tactic is deliberately simple; e.g., it does not attempt to control
size blow-up if a definition unfolds to exponentially many repeated
subexpressions.
-/

def Term (x : Hyper α) (r : RepresentativeSequence α) : Prop := mk r = x

theorem term (x : Hyper α) : Term x x.seq := mk_seq x

theorem term_mk (r : RepresentativeSequence α) : Term (mk r) r := rfl

theorem term_map (f : α → β) (x : Hyper α) (r) (hx : Term x r) :
    Term (Germ.map f x) (fun i => f (r i)) := by cases hx; rfl

theorem term_map₂ {γ : Type} (f : α → β → γ) (x : Hyper α) (y : Hyper β) (r s)
    (hx : Term x r) (hy : Term y s) :
    Term (Germ.map₂ f x y) (fun i => f (r i) (s i)) := by cases hx; cases hy; rfl

abbrev Form (p : Prop) (r : RepresentativeSequence Prop) : Prop := p ↔ Holds r

theorem form_const (p : Prop) : Form p (fun _ => p) := holds_const.symm

theorem form_holds (r) : Form (Holds r) r := Iff.rfl

theorem form_eq (x y : Hyper α) (r s) (hx : Term x r) (hy : Term y s) :
    Form (x = y) (fun i => r i = s i) := by cases hx; cases hy; exact mk_eq

theorem form_lt [Preorder α] (x y : Hyper α) (r s) (hx : Term x r) (hy : Term y s) :
    Form (x < y) (fun i => r i < s i) := by cases hx; cases hy; exact Germ.coe_lt

theorem form_pred (P : α → Prop) (x : Hyper α) (r) (hx : Term x r) :
    Form (Germ.LiftPred P x) (fun i => P (r i)) := by cases hx; exact Iff.rfl

theorem form_rel (P : α → β → Prop) (x : Hyper α) (y : Hyper β) (r s)
    (hx : Term x r) (hy : Term y s) :
    Form (Germ.LiftRel P x y) (fun i => P (r i) (s i)) := by cases hx; cases hy; exact Iff.rfl

theorem form_not (p r) (hp : Form p r) : Form (¬p) (fun i => ¬r i) :=
  (not_congr hp).trans holds_not.symm

theorem form_and (p q r s) (hp : Form p r) (hq : Form q s) :
    Form (p ∧ q) (fun i => r i ∧ s i) :=
  (and_congr hp hq).trans holds_and.symm

theorem form_or (p q r s) (hp : Form p r) (hq : Form q s) :
    Form (p ∨ q) (fun i => r i ∨ s i) :=
  (or_congr hp hq).trans holds_or.symm

theorem form_imp (p q r s) (hp : Form p r) (hq : Form q s) :
    Form (p → q) (fun i => r i → s i) :=
  (imp_congr hp hq).trans holds_imp.symm

theorem form_iff (p q r s) (hp : Form p r) (hq : Form q s) :
    Form (p ↔ q) (fun i => r i ↔ s i) :=
  (iff_congr hp hq).trans holds_iff.symm

theorem form_all (P : Hyper α → Prop) (r : ℕ → α → Prop)
    (h : ∀ x, Form (P (mk x)) (fun i => r i (x i))) :
    Form (∀ x, P x) (fun i => ∀ x, r i x) :=
  ⟨fun hp => holds_all.mpr fun x => (h x).mp (hp _), fun hr x =>
    mk_seq x ▸ (h _).mpr (holds_all.mp hr x.seq)⟩

theorem form_exists (P : Hyper α → Prop) (r : ℕ → α → Prop)
    (h : ∀ x, Form (P (mk x)) (fun i => r i (x i))) :
    Form (∃ x, P x) (fun i => ∃ x, r i x) := by
  constructor
  · rintro ⟨x, hx⟩
    exact holds_exists.mpr ⟨x.seq, (h _).mp (by rwa [mk_seq])⟩
  · intro he
    obtain ⟨x, hx⟩ := holds_exists.mp he
    exact ⟨_, (h x).mpr hx⟩

end Hyper.Transfer
end Hyperfinite

end

public meta section

/- Transfer tactic proves internal expressions via term/form representability. -/

namespace Hyperfinite.Hyper.Transfer

open Lean Meta Elab Tactic Filter

/-- Build a `Term` or `Form` witness; the last argument of its type gives the sequence. -/
structure Witness where
  seq : Expr
  pf : Expr

def build (name : Name) (args : Array Expr) : MetaM Witness := do
  let pf := mkAppN (mkConst name) args
  let type ← inferType pf
  unless type.isAppOf ``Term || type.isAppOf ``Form do
    throwError "transfer: expected `Term` or `Form`, got{indentExpr type}"
  let seq ← Core.betaReduce type.appArg!
  return ⟨seq, pf⟩

partial def lowerTerm (type e : Expr) : MetaM Witness := do
  checkSystem "transfer"
  let term ← whnfHeadPred e fun t =>
    return !(t.isAppOf ``OfNat.ofNat ||
      t.isAppOf ``Germ.ofFun || t.isAppOf ``Germ.map || t.isAppOf ``Germ.map₂)
  match_expr term with
  | OfNat.ofNat _ n _ =>
    let inst ← synthInstance (mkApp2 (mkConst ``OfNat [.zero]) type n)
    let num := mkApp3 (mkConst ``OfNat.ofNat [.zero]) type n inst
    build ``term_mk #[type, mkLambda `i .default (mkConst ``Nat) num]
  | Germ.ofFun _ _ _ r => build ``term_mk #[type, r]
  | Germ.map _ α _ _ f x =>
    let u ← lowerTerm α x
    build ``term_map #[α, type, f, x, u.seq, u.pf]
  | Germ.map₂ _ α β _ _ f x y =>
    let u ← lowerTerm α x
    let v ← lowerTerm β y
    build ``term_map₂ #[α, β, type, f, x, y, u.seq, v.seq, u.pf, v.pf]
  | _ => build ``term #[type, e]

def hyperType (e : Expr) : MetaM Expr := do
  let some type ← whnfUntil e ``Germ | throwError "transfer: expected Hyper at{indentExpr e}"
  return type.appArg!

/-- Turn `Q xs` (a family of predicates, depending on the sequence xs locally)
into `R` with `Q xs i = R i (xs i)`. -/
def localize (type xs Q : Expr) : MetaM Expr :=
  withLocalDeclD `i (mkConst ``Nat) fun i =>
    withLocalDeclD `x type fun x => do
      let t ← Core.betaReduce (mkApp Q i)
      let t := t.replace fun e => if e == mkApp xs i then some x else none
      if t.containsFVar xs.fvarId! then
        throwError "transfer: non-internal atom under quantifier:{indentExpr t}"
      mkLambdaFVars #[i, x] t

partial def lower (p : Expr) : MetaM Witness := do
  checkSystem "transfer"
  let binary (name : Name) (lhs rhs : Expr) : MetaM Witness := do
    let l ← lower lhs
    let r ← lower rhs
    build name #[lhs, rhs, l.seq, r.seq, l.pf, r.pf]
  let quantifier (name : Name) (type pred : Expr) : MetaM Witness := do
    let α ← hyperType type
    withLocalDeclD `xs (← mkArrow (mkConst ``Nat) α) fun xs => do
      let x := mkApp2 (mkConst ``Hyper.mk) α xs
      let w ← lower (mkApp pred x)
      build name #[α, pred, ← localize α xs w.seq, ← mkLambdaFVars #[xs] w.pf]
  let prop ← whnfHeadPred p fun t =>
    return !([``Holds, ``Not, ``LT.lt, ``Germ.LiftPred, ``Germ.LiftRel].any t.isAppOf)

  match_expr prop with
  | Holds q => build ``form_holds #[q]
  | Eq type x y =>
    let α ← hyperType type
    let u ← lowerTerm α x
    let v ← lowerTerm α y
    build ``form_eq #[α, x, y, u.seq, v.seq, u.pf, v.pf]
  | LT.lt type _ x y =>
    let α ← hyperType type
    let u ← lowerTerm α x
    let v ← lowerTerm α y
    let pre ← synthInstance (mkApp (mkConst ``Preorder [.zero]) α)
    build ``form_lt #[α, pre, x, y, u.seq, v.seq, u.pf, v.pf]
  | Germ.LiftPred _ α _ f x =>
    let u ← lowerTerm α x
    build ``form_pred #[α, f, x, u.seq, u.pf]
  | Germ.LiftRel _ α β _ f x y =>
    let u ← lowerTerm α x
    let v ← lowerTerm β y
    build ``form_rel #[α, β, f, x, y, u.seq, v.seq, u.pf, v.pf]
  | Not q =>
    let w ← lower q
    build ``form_not #[q, w.seq, w.pf]
  | And l r => binary ``form_and l r
  | Or l r => binary ``form_or l r
  | Iff l r => binary ``form_iff l r
  | Exists type pred => quantifier ``form_exists type pred
  | _ =>
    if prop.isForall then
      if prop.isArrow && (← isProp prop.bindingDomain!) then
        binary ``form_imp prop.bindingDomain! prop.bindingBody!
      else
        let type := prop.bindingDomain!
        quantifier ``form_all type (mkLambda prop.bindingName! .default type prop.bindingBody!)
    else
      build ``form_const #[p]

/-- Prove a proposition by proving its transfer at each index. -/
def run (idx : Name) (hyps : Array FVarId) (g : MVarId) : MetaM MVarId := g.withContext do
  let mut prop ← g.getType
  for h in hyps.reverse do
    prop ← mkArrow (← h.getType) prop
  prop ← instantiateMVars prop
  let w ← lower prop
  -- Check once; also gives a graceful error on unexpected instances etc.
  check w.pf
  unless ← isDefEq (← inferType w.pf) (mkApp2 (mkConst ``Form) prop w.seq) do
    throwError "transfer type mismatch at{indentExpr prop}"
  let t ← Core.betaReduce <|
    mkForall idx .default (mkConst ``Nat) (mkApp w.seq (.bvar 0))
  let m ← mkFreshExprSyntheticOpaqueMVar t
  let falls := mkApp2 (mkConst ``holds_of_all) w.seq m
  let iff := mkApp4 (mkConst ``Iff.mpr) prop (mkApp (mkConst ``Holds) w.seq) w.pf falls
  g.assign (mkAppN iff (hyps.map mkFVar))
  return (← m.mvarId!.introN (hyps.size + 1)
    (idx :: (← hyps.toList.mapM (·.getUserName)))).2

/-- `transfer i [h₁,...]`: prove an internal proposition on `Hyper` by proving
it at a sequence index `i`, transferring also selected hypotheses (explicit list). -/
syntax &"transfer " ident (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| transfer $idx $[[$hs,*]]?) => do
    let hyps ← withMainContext <| ((hs.map (·.getElems)).getD #[]).mapM getFVarId
    liftMetaTactic1 fun g => some <$> run idx.getId hyps g

end Hyperfinite.Hyper.Transfer

end

/-! ## Notation for building internal expressions -/

public meta section

namespace Hyperfinite

open Lean

/-- Inside `⌜...⌝`, splice in a hyper-object. -/
scoped syntax:max "↧" term:max : term

/-- Lift a standard expression with hyper-objects spliced in, e.g.
`⌜(↧l).map (fun x => x + ↧a)⌝`. -/
scoped syntax (name := hyperQuote) "⌜" term "⌝" : term

def Hyper.expandQuote (t : Term) : MacroM Term := do
  let f : Syntax → StateT (Array (Ident × Term)) MacroM (Option Syntax) := fun s => do
    if s.isOfKind ``hyperQuote then return some s
    if let `(↧$x) := s then
      let i ← withFreshMacroScope `(ident| h)
      modify (·.push (i, x))
      return some i.raw
    return none
  let (body, args) ← t.raw.replaceM f |>.run #[]
  let mut r : Term := ⟨body⟩
  for (i, _) in args.reverse do
    r ← `(fun $i:ident => $r)
  r ← `(Hyper.std $r)
  for (_, x) in args do
    r ← `(Hyper.splice $x $r)
  return r

macro_rules
  | `(⌜$t⌝) => Hyper.expandQuote t

end Hyperfinite

end

@[expose] public noncomputable section

namespace Hyperfinite

variable {α β : Type}

/-! ## Operations -/

namespace Hyper

theorem mk_lt_iff [Preorder α] {x : RepresentativeSequence α} {y : Hyper α} :
    mk x < y ↔ (Ev i, x i < y.seq i) :=
  Transfer.form_lt _ _ _ _ rfl y.mk_seq

instance : OrderedSub (Hyper ℕ) where
  tsub_le_iff_right a b c := by transfer i; exact tsub_le_iff_right

theorem zero_le_nat (i : Hyper ℕ) : 0 ≤ i := zero_le
theorem lt_hsucc_iff {i j : Hyper ℕ} : i < j + 1 ↔ i ≤ j := by transfer n; exact Nat.lt_succ_iff
theorem lt_hsucc (i : Hyper ℕ) : i < i + 1 := lt_hsucc_iff.mpr le_rfl
theorem le_hsucc (i : Hyper ℕ) : i ≤ i + 1 := (lt_hsucc i).le
theorem hsucc_pos (i : Hyper ℕ) : 0 < i + 1 := lt_hsucc_iff.mpr zero_le
theorem hsucc_le_iff {i j : Hyper ℕ} : i + 1 ≤ j ↔ i < j := by transfer n; exact Iff.rfl
theorem hsucc_le {i j : Hyper ℕ} (h : i < j) : i + 1 ≤ j := hsucc_le_iff.mpr h
theorem pos_one_le {n : Hyper ℕ} (h : 0 < n) : 1 ≤ n := by transfer j [h]; exact h
theorem hpred_lt {i : Hyper ℕ} (h : 0 < i) : i - 1 < i := tsub_lt_self h one_pos
theorem hsucc_hpred {i : Hyper ℕ} (h : 0 < i) : i - 1 + 1 = i := tsub_add_cancel_of_le (pos_one_le h)

theorem std_succ_nat (i : ℕ) : std (i + 1) = std i + 1 := rfl

theorem std_nat_strictMono : StrictMono (std : ℕ → Hyper ℕ) :=
  fun _ _ h => by transfer i; exact h

/-- List `0` through `n-1`, internally. -/
def irange (n : Hyper ℕ) : Hyper (List ℕ) := ⌜List.range ↧n⌝

def up (n : Hyper ℕ) : Hyper ℝ := ⌜(↧n : ℝ)⌝

/-- Lifted power (to avoid overloading `^`). -/
def ipow [Pow α β] (x : Hyper α) (n : Hyper β) : Hyper α := ⌜↧x ^ ↧n⌝

theorem ipow_std [Pow α β] (x : Hyper α) (n : β) :
    x.ipow (std n) = x ^ n := by
  rw [← x.mk_seq]
  rfl

def pair (a : Hyper α) (b : Hyper β) : Hyper (α × β) := ⌜(↧a, ↧b)⌝

def fst (x : Hyper (α × β)) : Hyper α := ⌜(↧x).1⌝

def snd (x : Hyper (α × β)) : Hyper β := ⌜(↧x).2⌝

def nil : Hyper (List α) := ⌜[]⌝

def cons (a : Hyper α) (L : Hyper (List α)) : Hyper (List α) := ⌜↧a :: ↧L⌝

def pureList (a : Hyper α) : Hyper (List α) := cons a nil

def length (L : Hyper (List α)) : Hyper ℕ := ⌜(↧L).length⌝

def take (L : Hyper (List α)) (n : Hyper ℕ) : Hyper (List α) := ⌜(↧L).take ↧n⌝

def drop (L : Hyper (List α)) (n : Hyper ℕ) : Hyper (List α) := ⌜(↧L).drop ↧n⌝

def getD (L : Hyper (List α)) (i : Hyper ℕ) (d : Hyper α) : Hyper α := ⌜(↧L).getD ↧i ↧d⌝

def get [Inhabited α] (L : Hyper (List α)) (i : Hyper ℕ) : Hyper α := L.getD i ⌜default⌝

def rev (L : Hyper (List α)) : Hyper (List α) := ⌜(↧L).reverse⌝

def imap (L : Hyper (List α)) (f : Hyper (α → β)) : Hyper (List β) := ⌜(↧L).map ↧f⌝

def flatten (L : Hyper (List (List α))) : Hyper (List α) := ⌜(↧L).flatten⌝

def bind (L : Hyper (List α)) (f : Hyper (α → List β)) : Hyper (List β) := ⌜(↧L).flatMap ↧f⌝

/-- Infinite, i.e. bigger than all standard naturals. -/
def Big (n : Hyper ℕ) : Prop := ∀ k : ℕ, std k ≤ n

/-- Slow growth relative to the scale: norm subpolynomial. -/
def Slow {E : Type} [Scale] [SeminormedAddCommGroup E] (x : Hyper E) : Prop :=
  x.seq ≼ 1

/-- A slowly growing integer, possibly infinite. -/
def Small [Scale] (n : Hyper ℕ) : Prop := n.up.Slow

/-! ## Projection to Col -/

variable {E : Type} [SeminormedAddCommGroup E] [Scale]

/-- Polynomial growth in the scale; this is the domain of the projection
to `Col` (equivalently, existence of `a` with `x.Represents a`). -/
def Moderate (x : Hyper E) : Prop := PolyGrowth x.seq

/-- `x.Represents a` iff any representative sequence of `x` represents
`a` in `Col`. -/
def ProjectsTo (x : Hyper E) (a : Col E) : Prop := Represents x.seq a

/-- Projection to Col on the moderate domain (zero off it). -/
def col (x : Hyper E) : Col E := DCol.lift x.seq

theorem col_eq_zero {x : Hyper E} (h : ¬x.Moderate) : x.col = 0 :=
  dite_eq_right h

/-- Polynomial growth, for hypernaturals. -/
def Poly (n : Hyper ℕ) : Prop := n.up.Moderate

def colNat (n : Hyper ℕ) : 𝓡 := n.up.col

end Hyper

scoped instance [Append α] : Append (Hyper α) := ⟨fun x y => ⌜↧x ++ ↧y⌝⟩

scoped instance [Membership α β] : Membership (Hyper α) (Hyper β) :=
  ⟨fun s x => ⌜↧x ∈ ↧s⌝.truth⟩

end Hyperfinite

end

end OAI.Analysis.AsymptoticField
