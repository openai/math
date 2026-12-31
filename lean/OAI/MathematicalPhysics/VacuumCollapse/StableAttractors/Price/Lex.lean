module

public import Lean.KeyedDeclsAttribute
public import Lean.Meta.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Lexicographic plugins for the price tactic

Interface for proving batches of pairwise comparisons of monomials.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

set_option autoImplicit false

public section

open Lean Meta

/--
A proven comparison about entries of the input array of monomials, with scale factor `c : Nat`.
Monomials have type `List (Expr × Nat)`, denoting real expressions: empty product is `1`,
`(x, n) :: t` denotes `x ^ n * den(t)` (natural exponent).
-/
inductive LexCut where
  /-- `0 < den(m[i])` -/
  | pos (i : Nat) (proof : Expr)
  /-- `(c : ℝ) * den(m[j]) < den(m[i])` -/
  | beats (i j : Nat) (proof : Expr)
  /-- `(b : ℝ) * den(m[j]) ≤ (a : ℝ) * den(m[i])`, with a,b nonzero. -/
  | le (i j a b : Nat) (proof : Expr)

/--
Given an array of monomials and a (usually large) positive integer scale factor, return cuts
(on valid indices, obeying the `le` side condition) with canonical operations and instances.
Plugins run in the tactic context; they shouldn't solve metavariables or leave obligations.
Use `@[price_lex]` to register a plugin; it should return no cuts when not applicable.
-/
structure LexPlugin where
  derive : Array (List (Expr × Nat)) → Nat → MetaM (Array LexCut)

-- Standard Lean keyed declarations attribute (the unsafe primitive requires that
-- valueTypeName refers to the parameter type Lean-level declaration, here LexPlugin).

scoped syntax (name := price_lex) &"price_lex" (ppSpace (prio <|> ident))? : attr
attribute [macro price_lex] Attributes.qualified

initialize lexAttr : KeyedDeclsAttribute LexPlugin ←
  unsafe KeyedDeclsAttribute.init {
    name := ``price_lex
    descr := "lexicographic plugin for the price tactic"
    valueTypeName := ``LexPlugin
    evalKey := fun _ stx => do
      Attribute.Builtin.ensureNoArgs stx
      return .anonymous
  }

scoped syntax (name := price_unfold) &"price_unfold" (ppSpace (prio <|> ident))? : attr
attribute [macro price_unfold] Attributes.qualified

initialize unfoldAttr : TagAttribute ←
  registerTagAttribute ``price_unfold "Unfold (at head, during price preprocessing)"

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
