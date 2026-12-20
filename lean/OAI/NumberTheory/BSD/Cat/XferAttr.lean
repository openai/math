module
public meta import Lean.Meta.Basic

/-!
# The `xfer` lemma attribute

Database of rules indexed by conclusion head constant, and intended primarily
for goals

    Relation ... x y

to be solved by recursive application of the rules guided by the structure of
the **source** term `x` (always penultimate argument). Often `y` (target term)
is known; some applications may infer it. Transport data (e.g., functor on the
underlying categories) will be among the arguments represented by `...`.
Use a dedicated constant for Relation, so your rule doesn't interfere with
unrelated families of goals. A rule can be a Prop-valued theorem or data-valued
def, and optional priority works like instance priority. Use a syntactically
distinctive constant at the head of `x` in the rule conclusion (for families
of terms like `fun i => foo (a i) (b i)`, head means head inside the lambda).

See separate tactic file for details.
-/

public meta section

open Lean

syntax (name := xfer) &"xfer" (ppSpace prio)? : attr

namespace OAI.NumberTheory.BSD.Xfer

structure Rule where
  decl : Name
  prio : Nat
deriving Inhabited


abbrev Entries := NameMap (NameMap (List Rule))

initialize rules : SimpleScopedEnvExtension (Name × Name × Rule) Entries ←
  registerSimpleScopedEnvExtension {
    initial := ∅
    addEntry := fun db (rel,k,r) =>
      let row := db.getD rel ∅
      db.insert rel (row.insert k (r :: row.getD k []))
  }

/-- Simple key: head inside lambdas, without beta reduction.
Anonymous when no head constant. Also used on open expressions. -/
def sourceKey (e : Expr) : Name :=
  e.getLambdaBody.getAppFn.constName?.getD .anonymous

initialize registerBuiltinAttribute {
  name := `xfer
  descr := "register transport lemma"
  add := fun decl stx kind => do
    let prio ← getAttrParamOptPrio stx[1]
    let type := (← getConstInfo decl).type.getForallBody
    let .app (.app _ x) _ := type | throwError "Expected relation conclusion"
    let some rel := type.getAppFn.constName? | throwError "Expected relation head constant"
    rules.add (rel,sourceKey x,⟨decl,prio⟩) kind
}

end OAI.NumberTheory.BSD.Xfer
