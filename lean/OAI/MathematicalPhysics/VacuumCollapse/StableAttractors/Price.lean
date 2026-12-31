module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Parser
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Solver

/-!
# Price: arithmetic automation

Parser, solver, proof primitives
are in `.Parser`, `.Solver`, `.Basis`. This file adds coordination with the
plugins from `.Lex` (for generating cuts such as “monomial `m` dominates
`n` by a big constant”), and the tactic frontend.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

set_option autoImplicit false

/-!
## Price lexicographic cuts

Collect monomials from input polynomials and request comparisons in bulk.
-/

public section

namespace K

theorem lexPos (x : ℝ) (h : 0 < x) : Pos true (term ⟨1, 0, 0⟩ x 0) := by
  simpa [Pos, term] using h

theorem lexBeats (c : ℕ) (x y p : ℝ)
    (e : Adds (term ⟨c, 0, 0⟩ y 0) p (term ⟨1, 0, 0⟩ x 0))
    (h : c * y < x) : Pos true p := by
  refine pos_of_lt_add_right (lt_of_lt_of_eq ?_ (Eq.symm e))
  simpa [term, Co.val] using h

theorem lexLe (a b : ℕ) (x y p : ℝ)
    (e : Adds (term ⟨b, 0, 0⟩ y 0) p (term ⟨a, 0, 0⟩ x 0))
    (h : b * y ≤ a * x) : Pos false p := by
  refine nonneg_of_le_add_right (le_of_le_of_eq ?_ (Eq.symm e))
  simpa [term, Co.val] using h

end K

meta section
namespace Lex
open Lean Meta

private def pos (x : Mon) (h : Expr) : Fact :=
  ⟨⟨x.poly, true⟩, Thunk.mk fun _ => mkApp2 (mkConst ``K.lexPos) x.expr h⟩

private def beats (c : Nat) (x y : Mon) (h : Expr) : Fact :=
  let q := ([(y, c)] : Poly)
  let p := x.poly.add (Poly.neg q)
  ⟨⟨p, true⟩, Thunk.mk fun _ =>
    mkApp6 (mkConst ``K.lexBeats) (nE c) x.expr y.expr p.expr (addsCert q p).proof h⟩

private def le (a b : Nat) (x y : Mon) (h : Expr) : Fact :=
  let q := ([(y, b)] : Poly)
  let p := Poly.add [(x, a)] (Poly.neg q)
  ⟨⟨p, false⟩, Thunk.mk fun _ =>
    mkApp7 (mkConst ``K.lexLe) (nE a) (nE b) x.expr y.expr p.expr (addsCert q p).proof h⟩

private def toFact (ms : Array Mon) (c : Nat) : LexCut → Fact
  | .pos i h => pos ms[i]! h
  | .beats i j h => beats c ms[i]! ms[j]! h
  | .le i j a b h => le a b ms[i]! ms[j]! h

private def collect (polys : Array Poly) : Array Mon × Nat := Id.run do
  let mut ms := #[([] : Mon)]
  let mut seen : Std.HashSet Mon := (∅ : Std.HashSet Mon).insert []
  let mut bits := 0
  for p in polys do
    for (m, c) in p do
      bits := max bits (max c.num.natAbs.log2 c.den.log2)
      if !seen.contains m then
        seen := seen.insert m
        ms := ms.push m
  -- Merely a heuristic for a useful multiplier; no completeness guarantee.
  return (ms, Nat.pow 2 (min 4096 (bits * 2 + 16)))

private def extras (polys : Array Poly) : MetaM (Array Fact) := do
  let ext := lexAttr.getValues (← getEnv) .anonymous
  if ext.isEmpty then return #[]
  let (ms, c) := collect polys
  let raw := ms.map fun m => m.map fun (a, n) => (a.e, n)
  let mut out := #[]
  for plugin in ext do
    for cut in ← plugin.derive raw c do
      out := out.push (toFact ms c cut)
  return out

end Lex

/-!
## Tactic
-/

open Lean Meta Elab Tactic

structure Config extends ParseConfig where
  fuel : Nat := 512
  maxPairs : Nat := 512
  extraDegree : Nat := 1
  only : Bool := false
  lex : Bool := true
  nonlinear : Bool := true
  ideal : Bool := false
  model : Bool := false
  check : Bool := false
  deriving Inhabited

private def collect : Form → Array Poly → Array Poly
  | .skip _, ps => ps
  | .leaf _ l _, ps => ps.push l.p
  | .step _ f _, ps => collect f ps
  | .both _ f g, ps | .either _ f g, ps => collect g (collect f ps)

private def monName : Mon → String
  | [] => "1"
  | m => String.intercalate "*" (m.map fun (a, i) =>
    if i == 1 then s!"x{a.id}" else s!"x{a.id}^{i}")

private def diagnostics (s : ParseState) (n : Search.Node) : MessageData := Id.run do
  let mut msg := m!"\nAtoms:"
  for a in s.atoms do
    msg := msg ++ m!"\n x{a.id}: {a.e}"
  msg := msg ++ m!"\nNonzero monomials in relaxation (not necessarily a consistent model):"
  let scale := Simplex.value n.table []
  for (m, _) in n.table.ids do
    let v := Simplex.value n.table m
    if v != 0 then
      msg := msg ++ m!"\n {monName m}: {toString (v / scale)}"
  return msg

-- Escalate from linear, through signs of raw products, to product cuts.
-- We may solve quite early in this sequence.

private def solve (cfg : Config) (xs : Array Assertion) (s : ParseState) : MetaM Expr := do
  let n := Search.root xs
  if let .conflict r := Search.run (← mkFreshId) Search.linear n () cfg.fuel then return r
  let inputs := xs.foldl (fun ps a => collect a.form ps) #[]
  let polys := inputs ++ s.terms
  let extra ← if cfg.lex then Lex.extras (polys ++ s.rules.map (·.conclusion.p)) else pure #[]
  let n := {n with facts := n.facts ++ extra}
  if !extra.isEmpty then
    if let .conflict r := Search.run (← mkFreshId) Search.linear n () cfg.fuel then return r
  unless cfg.nonlinear do throwError "price linear search failed"
  let polys := polys ++ extra.map (·.p)
  let pfx ← mkFreshId
  let run (limit : Nat) :=
    let pool := Nonlinear.start polys s.rules s.links s.products cfg.extraDegree limit
    if cfg.ideal then
      Search.run pfx (Ideal.plugin Nonlinear.plugin) n (Ideal.start inputs, pool) cfg.fuel
    else Search.run pfx Nonlinear.plugin n pool cfg.fuel
  if cfg.maxPairs != 0 then
    if let .conflict r := run 0 then return r
  match run cfg.maxPairs with
  | .conflict r => return r
  | .limit => throwError "price: step limit reached"
  | .stuck n =>
    if cfg.model then throwError "price failed.{diagnostics s n}"
    throwError "price failed"

private def proveRaw (target : Expr) (extra : Array Expr) (cfg : Config) : MetaM Expr := do
  let target ← instantiateMVars target
  unless ← isProp target do throwError "price expects a proposition"
  let nt := mkApp (mkConst ``Not) target
  -- Placeholder for the outer proof by contradiction. As elsewhere (log guards,
  -- case splits), use a fresh fvar to substitute for or abstract
  -- later; don't elaborate expressions containing these placeholders.
  let v := mkFVar ⟨← mkFreshId⟩
  let mut pairs := #[(nt, v)]
  for e in extra do
    let e ← instantiateMVars e
    pairs := pairs.push (← instantiateMVars (← inferType e), e)
  unless cfg.only do
    let mut args := #[]
    for d in (← getLCtx) do
      unless d.isImplementationDetail do
        args := args.push (← instantiateMVars d.type, d.toExpr)
    pairs := pairs ++ args.reverse
  let (xs, s) ← (parseAll pairs).run {cfg := cfg.toParseConfig}
  let r ← solve cfg xs s
  return mkApp2 (mkConst ``K.contra) target (mkLambda `h .default nt (r.abstract #[v]))

/-- Try to prove a proposition by price, from the context and extra proof terms.
Assumes canonical operations and instances (see tactic docs);
relies on eventual kernel checking of the result. -/
def prove (target : Expr) (extra : Array Expr := #[]) (cfg : Config := {}) : MetaM Expr := do
  let proof := ShareCommon.shareCommon (← proveRaw target extra cfg)
  if cfg.check then check proof
  return proof

declare_config_elab elabConfig Config

syntax priceTk := (&"price" <|> &"price!")

/-- Arithmetic and inequalities over ℝ, ℕ, ℤ (canonical operations and instances).
Use `price [moreFacts]` or `price only [facts]`. For multiplicative problems
(including exp, real powers) try `price +logs`; for rational identities try `price +ideal`.
`price!` enables reducible-and-instances atom matching and unfolds local lets.

Assumes canonical operations/instances throughout when building the proof term.
-/
scoped syntax priceTk optConfig (ppSpace &"only")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| $tk:priceTk $cfg:optConfig $[only%$o]? $[[$hs,*]]?) => withMainContext do
    let g ← getMainGoal
    let mut c ← elabConfig cfg
    if tk matches `(priceTk| price!) then c := {c with defeq := true, zeta := true}
    if o.isSome then c := {c with only := true}
    let mut ex := #[]
    if let some arr := hs then
      for h in arr.getElems do
        ex := ex.push (← elabTerm h none)
    g.checkNotAssigned `price
    if (← getMainGoal) != g then throwError "price: main goal changed"
    let proof ← prove (← g.getType) ex c
    g.checkNotAssigned `price
    if proof.hasExprMVar then
      unless ← g.checkedAssign proof do throwError "price: assignment failed"
    else g.assign proof
    replaceMainGoal []

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
