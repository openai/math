module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
public import Mathlib.Basic.Complex.Basic

/-! # Coordinate ring tactic with complex components -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR

set_option autoImplicit false

@[expose] public section

/-- Inject into an equalities shape handled by `vring`. -/
structure Injection (A : Type) where
  B : Type
  fn : A → B
  inj : ∀ x y, fn x = fn y → x = y

theorem forward (A : Type) (f : Injection A) (x y : A) (h : x = y) : f.fn x = f.fn y :=
  congrArg _ h

def real : Injection ℝ := ⟨ℝ, id, fun _ _ => id⟩
def complex : Injection ℂ := ⟨ℝ × ℝ, fun z => (z.re, z.im), fun _ _ h =>
  Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
def prod (A B) (f : Injection A) (g : Injection B) : Injection (A × B) :=
  ⟨_, fun p => (f.fn p.1, g.fn p.2), fun _ _ h =>
    Prod.ext (f.inj _ _ (congrArg Prod.fst h)) (g.inj _ _ (congrArg Prod.snd h))⟩
def pi (A B : Type) (g : Injection B) : Injection (A → B) :=
  ⟨A → g.B, fun p i => g.fn (p i), fun _ _ h =>
    funext fun i => g.inj _ _ (congrFun h i)⟩

end

open Lean Meta Elab Tactic
meta section
open scoped SmoothBranching.VRing

private def app (n : Name) (xs : Array Expr) : Expr := mkAppN (mkConst n) xs

private partial def encode (ty : Expr) : MetaM Expr := withIncRecDepth do
  unless (← getLevel ty).normalize == .one do throwError "expected Type"
  let t ← whnf ty
  match_expr t with
  | Prod a b => return app ``prod #[a, b, ← encode a, ← encode b]
  | _ =>
    if let .forallE _ a b _ := t then
      unless (← getLevel a).normalize == .one do throwError "expected Type domain"
      unless b.hasLooseBVars do return app ``pi #[a, b, ← encode b]
    if ← isDefEq t (mkConst ``Real) then return app ``real #[]
    if ← isDefEq t (mkConst ``Complex) then return app ``complex #[]
    throwError "expected a vector of real/complex components, not {ty}"

private def encodeHint (e : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType e)
  if let some (a, x, y) := (← whnf ty).eq? then
    return app ``forward #[a, ← encode a, x, y, e]
  return app ``Injection.fn #[ty, ← encode ty, e]

/--
Like `vring` / `vring_mod [hints]` but also allows complex components
(expands to real and imaginary parts, in that order).

For full unfolding of complex multiplication, add the import
`import all Mathlib.Data.Complex.Basic` in the proof file, to see
the implementation of `Complex.mulAux`. Use the tactic then only in
theorem proofs (including proof subterms automatically lifted to
auxiliary theorems), not exposed definitions or declaration types:
clients may not have enough unfolding to check such a definition
body or type.

For computation purposes the tactic essentially sees *through*
definitions; consider strategically marking parts irreducible.
Like `vring_mod`, it processes equalities sequentially, reducing modulo
previous ones, prioritizing leading terms with real-component atoms
encountered later. A hint can also be a term rather than an equation,
to help order atoms.
-/
scoped syntax "apring" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| apring $[[$hs,*]]?) => withMainContext do
    let es ← (hs.map (·.getElems) |>.getD #[]).mapM (elabTerm · none)
    let ty ← instantiateMVars (← getMainTarget)
    let some (a, x, y) := (← whnf ty).eq? | throwError "expected equality"
    let f ← withTransparency .default do encode a
    let hs' ← withTransparency .default do es.mapM fun e => do Term.exprToSyntax (← encodeHint e)
    let rhs := app ``Injection.inj #[a, f, x, y]
    replaceMainGoal (← (← getMainGoal).apply rhs)
    evalTactic (← `(tactic| vring_mod [$hs',*]))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
