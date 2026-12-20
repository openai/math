module

public import OAI.NumberTheory.HeckeWeil.Flats.Wire.Bus

namespace OAI.NumberTheory.HeckeWeil.Flats

open Lean Elab

public meta section

scoped elab "bus_range% " f:term : term => do
  let e ← Term.elabTerm f none
  let ty ← Meta.whnf (← Meta.inferType e)
  unless ty.isForall && !ty.bindingBody!.hasLooseBVars do throwError "expected function type"
  instantiateMVars ty.bindingBody!

scoped syntax (name := deriveBus) "derive_bus " term (" only " ident)? : command

open Command

partial def bundleSyntax (p t h : Term) (fields : Array Ident) :
    CommandElabM (Term × Array Term × Array Term) := do
  if hsize : fields.size = 1 then
    let f := fields[0]
    return (← `(($p).$f:ident), #[t], #[h])
  if fields.isEmpty then throwError "derive_bus: no fields"
  let m := fields.size / 2
  let (a, x, r) ← bundleSyntax p (← `(($t).1)) (← `(Cost.fst $h)) (fields.extract 0 m)
  let (b, y, s) ← bundleSyntax p (← `(($t).2)) (← `(Cost.snd $h)) (fields.extract m)
  return (← `(($a, $b)), x ++ y, r ++ s)

@[command_elab deriveBus]
def elabDeriveBus : CommandElab := fun stx => do
  let `(derive_bus $ty $[only $mode]?) := stx | throwUnsupportedSyntax
  let mode := (mode.map (·.getId.eraseMacroScopes)).getD `all
  unless [`all, `bus, `finite].contains mode do throwError "expected bus/finite/all"
  let name ← runTermElabM fun _ => do
    let e ← instantiateMVars (← Term.elabType ty)
    let some name := e.getAppFn.constName? | throwError "expected structure type"
    return name
  let some info := getStructureInfo? (← getEnv) name | throwError "not structure"
  let fields := info.fieldNames.map mkIdent
  let p := mkIdent (← MonadQuotation.addMacroScope `p)
  let t := mkIdent (← MonadQuotation.addMacroScope `t)
  let h := mkIdent (← MonadQuotation.addMacroScope `h)
  let (pair, args, proofs) ← bundleSyntax p t h fields
  let enc ← `(fun $p:ident : $ty => $pair)
  let prod ← `((bus_range% $enc))
  let dec ← `(fun $t:ident : $prod => (⟨$args,*⟩ : $ty))
  let eqv ← `(Equiv.mk $enc $dec (fun _ => rfl) (fun _ => rfl))
  let named (suffix : String) :=
    mkIdent <| (`_root_ ++ name) ++ Name.mkSimple suffix
  elabCommand (← `(
    instance $(named "bus"):ident : Bus $ty := Bus.equiv $eqv))
  let omitVars ← runTermElabM fun _ => do
    let t ← Term.elabType ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let t ← instantiateMVars t
    let bus ← Meta.synthInstance (mkApp (mkConst ``Bus) t)
    let used ← (collectFVars (collectFVars {} t) bus).addDependencies
    let mut os := []
    for (uid, var) in (← read).sectionFVars do
      unless used.fvarSet.contains var.fvarId! do os := uid :: os
    return os
  withScope (fun sc => { sc with omittedVars := omitVars, includedVars := [] }) do
    elabCommand (← `(
      @[oom_hint] lemma $(named "bus_width"):ident :
        width $ty = width $prod := rfl))
    elabCommand (← `(
      @[wire_rule] lemma $(named "bus_mk"):ident :
        Gates $dec 0 := Cost.own $prod))
    for f in fields, pf in proofs do
      elabCommand (← `(
        @[wire_rule] lemma $(named ("bus_proj_" ++ toString f.getId)):ident :
          Gates (fun $p:ident : $ty => ($p).$f:ident) 0 :=
          let $h:ident : Cost (.own $ty) $enc 0 := Cost.own $ty
          $pf))
  if mode != `bus then
    elabCommand (← `(
      instance $(named "bus_pin"):ident : Finite (Pin $ty) :=
        inferInstanceAs (Finite (Pin $prod))))
    elabCommand (← `(
      instance $(named "bus_finite"):ident : Finite $ty := Bus.finite $ty))
  if mode == `all then
    elabCommand (← `(
      instance $(named "bus_ready"):ident : Ready $ty :=
        Ready.equiv $eqv))

end
end OAI.NumberTheory.HeckeWeil.Flats
