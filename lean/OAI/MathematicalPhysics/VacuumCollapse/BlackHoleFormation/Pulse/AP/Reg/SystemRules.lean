module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg.SystemRegular

/-! # Deriving regularity rules from one smoothness theorem -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

open scoped ContDiff

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : E} {f : E → X} {g : X → Y}

@[elab_without_expected_type]
theorem diffPost (hf : DifferentiableAt ℝ f x) (hg : ContDiffAt ℝ 1 g (f x)) :
    DifferentiableAt ℝ (fun y => g (f y)) x := (hg.differentiableAt one_ne_zero).comp _ hf

@[elab_without_expected_type]
theorem cdPost {n : ℕ∞ω} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x)) :
    ContDiffAt ℝ n (fun y => g (f y)) x := hg.comp _ hf

end

meta section
open SmoothBranching
open Lean

syntax staticBinder := "(" ident " : " term ")"

/--
`ap_rules tag [A, B] (i : I) ... : op [if pred] where n z := proof`

Derive regularity rules for the curried operation `op` (which may refer to the
static parameters `i`, ...). Supply a proof that for every order `n` and
pair `z` the map `fun p => op p.1 p.2` is `ContDiffAt ℝ n` at `z`.
If a predicate is given, the proof may assume `pred z.1 z.2` (use `intro`
to introduce this hypothesis). The list of input types can have any
positive length (right-associated tuples).

Produces the tuple lemma as `tag_tuple`, and rules in namespaces
`ContDiffAt`, `TendsCAt`.
E.g. the `ContDiffAt` rule is applied as `ha.tag hb i ...` with
`ha : ContDiffAt ℝ n a x` and `hb : ContDiffAt ℝ n b x`; followed by
the predicate at the base values (at the limit values for `TendsCAt`),
if applicable. Registers the `ContDiffAt` rule for the tactic `ap_reg`.
For an additional `DifferentiableAt` lemma use `ap_rules with_diff ...`.

Use with normed real spaces, in a public section. Check inferred types/dependencies as
usual (particularly section variables selected indirectly) and avoid name
shadowing. For generic parameters one may try implicit section variables
(explicit section variables not supported). All static binders here are explicit parameters.
-/
scoped syntax "ap_rules " (&"with_diff ")? ident " [" term,+ "] " staticBinder* " : " term
  (" if " term)? " where " ident ident " := " term : command

macro_rules
| `(command| ap_rules $[with_diff%$d]? $tag [$ts,*] $bs:staticBinder* : $op
      $[if $pred]? where $n $z := $proof) => do
  let ts := ts.getElems
  let xs ← bs.mapM fun b => do
    let `(staticBinder| ($i:ident : $_)) := b | Macro.throwUnsupported
    pure i
  let bs ← bs.mapM fun b => do
    let `(staticBinder| ($i:ident : $t)) := b | Macro.throwUnsupported
    `(bracketedBinder| ($i:ident : $t))

  -- Fold right, starting at last element.
  let fold := fun (a : Array Term) (op : Term → Term → MacroM Term) => do
    let some last := a.back? | Macro.throwUnsupported
    a.pop.foldrM op last

  let tuple ← fold ts fun a b => `($a × $b)
  let projs := fun (p : Term) => do
    let mut acc := #[]
    let mut p := p
    for _ in [1:ts.size] do
      acc := acc.push (← `(($p).1))
      p ← `(($p).2)
    return acc.push p

  -- Prefix an optional condition.
  let conditional := fun (args : Array Term) (result : Term) => do
    if let some h := pred then `($h $args* → $result) else pure result

  let aux := mkIdentFrom tag (tag.getId.appendAfter "_tuple")
  let p ← `(p)
  let body ← `(ContDiffAt ℝ $n (fun p => $op $(← projs p)*) $z)
  let body ← conditional (← projs z) body
  let cmd ← `(theorem $aux ($n:ident : ℕ∞ω) ($z:ident : $tuple) $bs:bracketedBinder* :
    $body := $proof)

  -- Fresh binders for fixed/varying inputs, and premises, indexed by input slot.
  let fresh := fun (base : String) =>
    (Array.range ts.size).mapM fun i => do
      let nm ← MonadQuotation.addMacroScope (.str .anonymous (base ++ toString i))
      pure (mkIdent nm)
  let fs ← fresh "f"
  let gs ← fresh "g"
  let hs ← fresh "h"

  let wrap := fun (namespaceName : Name) (tends : Bool)
      (head prod post order : Term) => do
    let home := (if tends then `_root_ else `Extensions) ++ namespaceName
    let name := mkIdentFrom tag (home ++ tag.getId)
    let mut inputs := #[]
    let mut premises := #[]
    let mut varargs : Array Term := #[]
    for ((f, g), (h, t)) in (fs.zip gs).zip (hs.zip ts) do
      inputs := inputs.push (← `(bracketedBinder| {$f:ident : Src → $t}))
      let hyp ← if tends then `($head $g $f x) else `($head $f x)
      premises := premises.push (← `(bracketedBinder| ($h:ident : $hyp)))
      if tends then
        inputs := inputs.push (← `(bracketedBinder| {$g:ident : Index → Src → $t}))
        varargs := varargs.push (← `($g i y))

    let fx ← fs.mapM fun f => `($f x)
    let fy ← fs.mapM fun f => `($f y)
    let fixed ← `(fun y => $op $fy*)
    let result ← if tends then `($head (fun i y => $op $varargs*) $fixed x)
      else `($head $fixed x)
    let result ← conditional fx result

    let combined ← fold (hs.map fun h => (h : Term)) fun a b => `($prod $a $b)
    let atTuple ← `($aux $order _ $xs*)
    let value ← if pred.isSome then
      `(fun hcond => $post $combined ($atTuple hcond))
    else
      `($post $combined $atTuple)
    let reg := if namespaceName == ``ContDiffAt then some tag.raw else none
    `(command| $[@[%$reg ap_reg]]? theorem $name $inputs:bracketedBinder* $premises:bracketedBinder*
          $bs:bracketedBinder* : $result := $value)

  let d ← d.mapM fun _ => do
    wrap ``DifferentiableAt false (← `(DifferentiableAt ℝ)) (← `(DifferentiableAt.prodMk))
      (← `(diffPost)) (← `(1))
  let d := d.getD ⟨mkNullNode #[]⟩
  let cd ← wrap ``ContDiffAt false (← `(ContDiffAt ℝ k)) (← `(ContDiffAt.prodMk))
    (← `(cdPost)) (← `(k))
  let tc ← wrap ``TendsCAt true (← `(TendsCAt k l)) (← `(TendsCAt.prodMk))
    (← `(TendsCAt.post)) (← `(k))

  `(section
      $cmd:command
      variable {Src : Type*} [NormedAddCommGroup Src] [NormedSpace ℝ Src] {x : Src}
      $d:command
      variable {k : ℕ∞ω}
      $cd:command
      variable {Index : Type*} {l : Filter Index}
      $tc:command
    end)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Reg
