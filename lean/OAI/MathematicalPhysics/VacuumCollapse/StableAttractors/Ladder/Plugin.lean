module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochLex
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochLex
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Ladder plugin for price

Lexicographic comparisons of monomials of epoch parameters.

Given a batch of monomials over real atoms from the price solver:
* Try to prove each atom has a `Tag` (approximation by an explicit monomial
  in the stage variables). See `classify`.
* Propagate up the monomial, computing normalized Word and coefficients,
  together with the proof.
* Sort lexicographically, generate comparison cuts.

Direct proof generation. As with price itself, assumes canonical
operations/instances and modest-sized polynomial problems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin

set_option autoImplicit false

-- cache notation for building expressions

@[expose] public noncomputable def prod (k : ℕ) (x y : ℝ) : ℝ := x ^ k * y
@[expose] public noncomputable def unit : ℝ := 1

meta section

open Lean Meta Price

-- sparse words (canonical format: sorted decreasing in stage; p ≠ n; p or n zero)

private abbrev lit := mkRawNatLit

private def quoteW : Word → Expr
  | .nil => mkConst ``Word.nil
  | .cons i p n w => mkApp4 (mkConst ``Word.cons) (lit i) (lit p) (lit n) (quoteW w)

-- order by first difference

private def lex : Word → Word → Ordering
  | .nil, .nil => .eq
  | .nil, .cons _ q m _ => compare m q
  | .cons _ p n _, .nil => compare p n
  | .cons i p n x, .cons j q m y =>
    match compare i j with
    | .lt => compare m q
    | .gt => compare p n
    | .eq => (compare (p+m) (q+n)).then (lex x y)

private def valid : Word → Option Nat → Bool
  | .nil, _ => true
  | .cons i p n w, lim =>
    lim.all (i < ·) && p != n && (p == 0 || n == 0) && valid w (some i)

private def nr (n : Nat) :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (lit n)

private def tru :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

-- r ≠ s. Merge, returning word and proof.
-- Recursion consumes at least one letter per step.

private partial def mix (e : Expr) (r s : Nat) (x y : Word) : Word × Expr := Id.run do
  let h (name : Name) := mkApp3 (mkConst name) e (lit r) (lit s)
  let .cons i p n u := x | return (y, mkApp (h ``Mix.nil) (quoteW y))
  if let .cons j q m v := y then
    match compare i j with
    | .lt =>
      let (w, g) := mix e r s x v
      return (.cons j q m w, mkApp7 (h ``Mix.right) (lit j) (lit q) (lit m)
        (quoteW x) (quoteW v) (quoteW w) g)
    | .eq =>
      let (w, g) := mix e r s u v
      let f (name : Name) := mkApp5 (h name) (lit i) (lit p) (lit n) (lit q) (lit m)
      let l := p*r + n*s + q
      let t := n*r + p*s + m
      let a := l-t
      let b := t-l
      let finish (fn : Expr) :=
        mkApp5 fn (quoteW u) (quoteW v) (quoteW w) (nr (l+b)) g
      if l == t then return (w, finish (f ``Mix.cancel))
      else return (.cons i a b w, finish (mkApp2 (f ``Mix.cons) (lit a) (lit b)))
    | .gt => pure ()
  else if r == 1 && s == 0 then
    return (x, mkApp2 (mkConst ``Mix.one) e (quoteW x))
  let (w, g) := mix e r s u y
  let l := p*r + n*s
  let t := n*r + p*s
  let a := l-t
  let b := t-l
  return (.cons i a b w, mkAppN (h ``Mix.left) #[lit i, lit p, lit n, lit a, lit b,
    quoteW u, quoteW y, quoteW w, nr (l+b), g])

private def tail (k : Nat) : Word → Nat × Expr
  | .nil => (0, mkApp (mkConst ``Tail.nil) (lit k))
  | .cons i p n w =>
    let (d, h) := tail k w
    (n+d, mkApp8 (mkConst ``Tail.cons) (lit k) (lit i) (lit p) (lit n) (lit d)
      (quoteW w) tru h)

private def head : Word → Option Expr
  | .cons i (p+1) 0 w =>
    let (d, h) := tail i w
    if d ≤ limit then
      some <| mkApp6 (mkConst ``Head.good) (lit i) (lit p) (lit d) (quoteW w) tru h
    else none
  | _ => none

-- Tag metadata and proof for atom or monomial (val).

private structure Box where
  w : Word
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  val : Expr
  proof : Expr
  deriving Inhabited

private def Box.close (x : Box) (f : Expr) :=
  mkApp6 f (lit x.a) (lit x.b) (lit x.c) (lit x.d) x.val x.proof

private def Box.app (x : Box) (f : Expr) := x.close (mkApp f (quoteW x.w))

private def Box.inv (e : Expr) (x : Box) (val : Expr) : Box :=
  let (w, h) := mix e 0 1 x.w .nil
  ⟨w, x.d, x.c, x.b, x.a, val,
    mkApp2 (x.app (mkApp (mkConst ``Tag.inv) e)) (quoteW w) h⟩

private def Box.one (e : Expr) : Box :=
  ⟨.nil, 1, 1, 1, 1, mkConst ``unit, mkApp (mkConst ``Tag.one) e⟩

private def Box.width (x : Box) := max (max x.a x.b) (max x.c x.d)

private def Box.mul (e : Expr) (k : Nat) (x y : Box) : Option Box := do
  -- Avoid huge coefficients.
  if k == 0 || k > 256 || x.width.log2 * k + y.width.log2 > 1280 then none
  else
    let (w, h) := mix e k 0 x.w y.w
    return ⟨w, x.a ^ k * y.a, x.b ^ k * y.b, x.c ^ k * y.c, x.d ^ k * y.d,
      mkApp3 (mkConst ``prod) (lit k) x.val y.val,
      mkApp2 (y.app (x.app (mkApp2 (mkConst ``Tag.powMul) e (lit k)))) (quoteW w) h⟩

/-! ### Atom classification -/

private def natCast? (x : Expr) : Option Expr := do
  guard (x.isAppOfArity ``Nat.cast 3 || x.isAppOfArity ``NatCast.natCast 3)
  return x.appArg!

-- keys for atoms eligible for tags (head symbol, disregarding an outer nat cast)

private def key (x : Expr) : Name :=
  ((natCast? x).getD x).getAppFn.constName?.getD .anonymous

-- Attribute on lemma of type ∀ [Epoch] [Ladder], Tag w a b c d x.

initialize tags : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (k, v) => m.insert k (v :: (m.find? k).getD [])
  }

scoped syntax (name := ladder_tag) &"ladder_tag" (ppSpace (prio <|> ident))? : attr
attribute [macro ladder_tag] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``ladder_tag
  descr := "approximate order of an atom for Ladder plugin"
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    let info ← getConstInfo decl
    let err := "expected ∀ [Epoch] [Ladder], Tag ... (no universes)"
    let .forallE _ e (.forallE _ l body _) _ := info.type | throwError err
    unless info.levelParams.isEmpty && e.isConstOf ``Epoch &&
        l == mkApp (mkConst ``Ladder) (.bvar 0) && body.isAppOfArity ``Tag 7 &&
        body.getAppArgs[0]! == .bvar 1 do throwError err
    tags.add (key body.appArg!, decl) kind
}

private structure Ctx where
  env : Environment
  lctx : LocalContext
  e : Expr
  h : Expr
  localTags : NameMap (List (Expr × Expr)) := {}

private def delta? (ctx : Ctx) (x : Expr) : Option Expr :=
  let h := x.getAppFn
  if let .const n levels := h then do
    let .defnInfo i ← ctx.env.find? n | none
    guard (i.safety == .safe)
    let v := i.value.instantiateLevelParams i.levelParams levels
    return (mkAppN v x.getAppArgs).headBeta
  else if let .fvar f := h then do
    let v ← (← ctx.lctx.find? f).value?
    return (mkAppN v x.getAppArgs).headBeta
  else none

-- Restricted stage grammar so as not to attempt arbitrary evaluation.

private def nat? (ctx : Ctx) : Nat → Expr → Option Nat
  | 0, _ => none
  | d+1, x =>
    let x := x.consumeMData
    if let some n := x.rawNatLit? then some n
    else if x.isAppOfArity ``OfNat.ofNat 3 then x.getAppArgs[1]!.rawNatLit?
    else if x.isConstOf ``Nat.zero then some 0
    else if x.isAppOfArity ``Nat.succ 1 then (nat? ctx d x.appArg!).map Nat.succ
    else if x.isAppOfArity ``Nat.add 2 || x.isAppOfArity ``HAdd.hAdd 6 then do
      let i ← nat? ctx d x.appFn!.appArg!
      return i + (← nat? ctx d x.appArg!)
    else if x.isApp then none
    else delta? ctx x >>= nat? ctx d

private def word? (ctx : Ctx) : Nat → Expr → Option Word
  | 0, _ => none
  | d+1, x =>
    let x := x.consumeMData
    if x.isConstOf ``Word.nil then some .nil
    else if x.isAppOfArity ``Word.cons 4 then do
      let #[i, p, n, w] := x.getAppArgs | none
      return .cons (← nat? ctx 7 i) (← nat? ctx 7 p) (← nat? ctx 7 n) (← word? ctx d w)
    else if x.isAppOfArity ``up 1 then (nat? ctx 7 x.appArg!).map up
    else if x.isAppOfArity ``down 1 then (nat? ctx 7 x.appArg!).map down
    else none

private def tag? (ctx : Ctx) (x type proof : Expr) : Option Box := do
  guard (type.isAppOfArity ``Tag 7)
  let #[e, w, a, b, c, d, v] := type.getAppArgs | none
  guard (e == ctx.e)
  if x != v then
    let some y := natCast? x | none
    guard (natCast? v == some y)
  let w ← word? ctx 32 w
  guard (valid w none)
  let t : Box := ⟨w, ← nat? ctx 7 a, ← nat? ctx 7 b, ← nat? ctx 7 c, ← nat? ctx 7 d, x, proof⟩
  guard (t.a != 0 && t.b != 0 && t.c != 0 && t.d != 0)
  return t

private def registered? (ctx : Ctx) (x : Expr) : Option Box := do
  let k := key x
  if let some locals := ctx.localTags.find? k then
    if let some t := locals.findSome? fun (type, pr) => tag? ctx x type pr then return t
  let names ← (tags.getState ctx.env).find? k
  names.findSome? fun n => do
    let info ← ctx.env.find? n
    let .forallE _ _ (.forallE _ _ body _) _ := info.type | none
    tag? ctx x (body.instantiate #[ctx.h, ctx.e]) (mkApp2 (mkConst n) ctx.e ctx.h)

private def classify (ctx : Ctx) : Nat → Expr → Option Box
  | 0, _ => none
  | d+1, x => do
    let x := x.consumeMData
    let cast? := natCast? x
    let a := (cast?.getD x).consumeMData
    let tiny := cast?.isNone && a.isAppOfArity ``Epoch.tiny 2
    if tiny || a.isAppOfArity (if cast?.isSome then ``Epoch.num else ``Epoch.big) 2 then
      guard (a.appFn!.appArg! == ctx.e)
      let i ← nat? ctx 7 a.appArg!
      let proof := mkApp2 (mkConst (if tiny then ``Tag.tiny else ``Tag.big)) ctx.e (lit i)
      return ⟨(if tiny then down else up) i, 1, 1, 1, 1, x, proof⟩
    if let some t := registered? ctx x then return t
    if x.isAppOfArity ``Inv.inv 3 then
      return Box.inv ctx.e (← classify ctx d x.appArg!) x
    -- alias (common for parameters defined by a single epoch function)
    guard (!a.isApp || (a.appFn!.isConst && a.appArg! == ctx.e))
    let v ← delta? ctx a
    let t ← classify ctx d (if cast?.isSome then mkApp x.appFn! v else v)
    return { t with val := x }

private abbrev Cache := Std.HashMap Expr (Option Box)

private def memo (ctx : Ctx) (x : Expr) : OptionT (StateM Cache) Box := fun c =>
  match c[x]? with
  | some t => (t, c)
  | none =>
    let t := classify ctx 4 x
    (t, c.insert x t)

private def mono (ctx : Ctx) :
    List (Expr × Nat) → OptionT (StateM Cache) Box
  | [] => return Box.one ctx.e
  | (x, k) :: tail => do
    let t ← memo ctx x
    let u ← mono ctx tail
    let some v := Box.mul ctx.e k t u | failure
    return v

/-! ### Construct cuts -/

private def inexact (x : Box) : Nat := if x.a * x.d == x.b * x.c then 0 else 1

-- Keep exact terms together, to get exact comparisons even if only
-- adjacent cuts. Put inexact first on ties.

private def before (x y : Box) : Bool :=
  ((lex x.w y.w).then (compare (inexact x) (inexact y))) != .lt

private abbrev Entry := Nat × Box

private def leCut (ctx : Ctx) (a b : Entry) : LexCut :=
  let x := a.2
  let y := b.2
  .le a.1 b.1 (y.c*x.b) (x.a*y.d)
    (y.close (x.app (mkApp (mkConst ``Tag.compare) ctx.e)))

private def pair (ctx : Ctx) (f : Nat) (a b : Entry) (cuts : Array LexCut) : Array LexCut :=
  let x := a.2
  let y := b.2
  if lex x.w y.w == .eq then
    (cuts.push (leCut ctx a b)).push (leCut ctx b a)
  else if x.b * f * y.c ≤ margin then
    let (w, h) := mix ctx.e 0 1 y.w x.w
    match head w with
    | none => cuts
    | some g =>
      let p := y.app (x.app (mkApp3 (mkConst ``Tag.beats) ctx.e ctx.h (lit f)))
      cuts.push (.beats a.1 b.1 (mkApp4 p (quoteW w) h g tru))
  else cuts

private def cuts (ctx : Ctx) (f : Nat) (xs : Array Entry) : Array LexCut := Id.run do
  let mut cs := #[]
  for (i, t) in xs do
    cs := cs.push (.pos i (t.app (mkApp (mkConst ``Tag.pos) ctx.e)))
  let ys := xs.mergeSort (fun a b => before a.2 b.2)
  -- all pairs for small lists, adjacent otherwise
  for j in [1:ys.size] do
    let start := if ys.size ≤ 8 then 0 else j-1
    for i in [start:j] do
      cs := pair ctx f ys[i]! ys[j]! cs
  return cs

-- Look for a Ladder hypothesis/instance. A "have" can have a type
-- consisting of an assigned metavariable and/or beta redex.

private def shape (ty : Expr) : MetaM Expr := do
  if ty.getAppFn.isConst then return ty
  else return (← instantiateMVars ty).headBeta.consumeMData

private def context? : MetaM (Option Ctx) := do
  let lctx ← getLCtx
  let some (d, e) ← lctx.findDeclRevM? (fun d => do
      if d.isImplementationDetail then return none
      let ty ← shape d.type
      return if ty.isAppOfArity ``Ladder 1 then some (d, ty.appArg!) else none)
    | return none
  let mut tags : NameMap (List (Expr × Expr)) := {}
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← shape d.type
    if ty.isAppOfArity ``Tag 7 then
      let ty ← instantiateMVars ty
      let k := key ty.appArg!
      tags := tags.insert k ((ty, d.toExpr) :: (tags.find? k).getD [])
  return some ⟨← getEnv, lctx, ← instantiateMVars e, d.toExpr, tags⟩

@[price_lex] public def plugin : LexPlugin where
  derive ms f := do
    let some ctx ← context? | return #[]
    let mut xs := #[]
    let mut c := {}
    for i in [:ms.size] do
      let (t, c') := mono ctx ms[i]! c
      c := c'
      if let some t := t then
        xs := xs.push (i, t)
    return cuts ctx f xs

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.Plugin
