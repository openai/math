module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Rules for field calculations

Two attributes for the common parser of calculus and estimate expressions.

* `@[jet_rule]` lemma registers an operation. Supported lemma conclusions (plain
  syntactic heads, `F` the operation):
    * `Jet.Linear F` or `IsBoundedLinearMap ℝ F`
    * `Jet.Joint F` (binary operation linear on pairs)
    * `Jet.Bilinear F`
    * `IsLinearMap ℝ F` or `IsBilinearMap ℝ F`
      (will use finite dimensionality at call site)
    * `ContDiff ℝ ∞ F`
  Write `F` as a partially applied constant: operation slots must be the last
  arguments. Partial applications in expressions will be matched against `F`.
  Operation on real normed spaces in Type, usual instances. Use public lemmas.

* `@[jet_def]` definition may be delta unfolded to parse a calculation.
  This gives **one head symbol** for unfolding, don't hide under aliases etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] public section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev Linear (f : E → F) : Prop := IsBoundedLinearMap ℝ f
abbrev Joint (f : E → F → G) : Prop := Linear (Function.uncurry f)
abbrev Bilinear (f : E → F → G) : Prop :=
  IsBoundedBilinearMap ℝ (Function.uncurry f)

end

public meta section

namespace Parse

open Lean Meta

initialize unfoldExt : SimpleScopedEnvExtension Name NameSet ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s n => s.insert n
  }

scoped syntax (name := jet_def) &"jet_def" (ppSpace (prio <|> ident))? : attr
attribute [macro jet_def] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``jet_def
  descr := "unfold definition in a field calculation"
  add := fun decl _ kind => unfoldExt.add decl kind
}

inductive Kind
| linear
| joint
| bilinear
| smooth
| isLinear
| isBilinear
deriving BEq, Inhabited

def Kind.slots : Kind → Nat
  | .linear | .smooth | .isLinear => 1
  | .joint | .bilinear | .isBilinear => 2

structure Rule where
  lemmaName : Name
  kind : Kind
  nargs : Nat -- before operation slots
  deriving Inhabited

initialize ruleExt : SimpleScopedEnvExtension (Name × Rule) (NameMap (List Rule)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (n, r) => s.insert n (r :: s.getD n [])
  }

private def kind? (t : Expr) : Option Kind :=
  if t.isAppOf ``Linear || t.isAppOf ``IsBoundedLinearMap then some .linear
  else if t.isAppOf ``Joint then some .joint
  else if t.isAppOf ``Bilinear then some .bilinear
  else if t.isAppOf ``ContDiff then some .smooth
  else if t.isAppOf ``IsLinearMap then some .isLinear
  else if t.isAppOf ``IsBilinearMap then some .isBilinear
  else none

scoped syntax (name := jet_rule) &"jet_rule" (ppSpace (prio <|> ident))? : attr
attribute [macro jet_rule] Attributes.qualified

initialize registerBuiltinAttribute {
  name := ``jet_rule
  descr := "an operation for field calculations; see Jet.Rules"
  add := fun decl _ kind => do
    let mut t := (← getConstInfo decl).type
    while t.isForall do t := t.bindingBody!
    let some k := kind? t | throwError "unrecognized lemma for jet_rule"
    let .app _ f := t | throwError "missing final argument"
    let f := f.eta
    let .const n _ := f.getAppFn | throwError "operation should be a partially applied constant"
    ruleExt.add (n, ⟨decl, k, f.getAppNumArgs⟩) kind
}

end Parse
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet
