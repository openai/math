import Lean

/-!
The transfer commands substitute registered counterparts in the statements and proofs of compact
tangle lemmas. Lean checks each transferred declaration against the hypotheses for tangles with
regular ends.
-/

namespace OAI.Geometry.Skein.TangleMovie.RegularEndTransfer

open Lean Elab Command

private abbrev Substitution := NameMap Name

initialize substitutions : SimplePersistentEnvExtension (Name × Name) Substitution ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun d (s,t) => d.insert s t
    addImportedFn := fun a => a.foldl (fun d b =>
                          b.foldl (fun z (s,t) => z.insert s t) d) ∅
  }

private def registerPair (s t : Name) : CommandElabM Unit := do
  if let some n := (substitutions.getState (←getEnv)).find? s then
    throwError "{s} already registered → {n}"
  modifyEnv fun e => substitutions.addEntry e (s,t)

private partial def replaceConstants (m : Substitution) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => (m.find? n).map (fun d=> .const d ls)
    | .proj n i f => (m.find? n).map (fun d=> .proj d i (replaceConstants m f))
    | _ => none

private def transferDecl (s t : Name) : CommandElabM Unit := do
  let env ← getEnv
  let info ← getConstInfo s
  if env.contains t || t.hasMacroScopes || isPrivateName t then
    throwError "Cannot use transfer target {t}"
  let r := replaceConstants (substitutions.getState env)
  match info with
  | .thmInfo v =>
      liftCoreM <| addDecl (.thmDecl
        { name := t, levelParams := v.levelParams,
          type := r v.type, value := r v.value })
  | .defnInfo v =>
      liftCoreM <| addDecl (.defnDecl
        { name := t, levelParams := v.levelParams, safety := .safe,
          hints := v.hints, type := r v.type, value := r v.value })
  | _ => throwError "{s} not a supported theorem/definition"
  registerPair s t

scoped syntax (name := substituteName) "regular_end_substitution " ident " => " ident : command
scoped syntax (name := transferLemma) "transfer_to_regular_ends " ident " => " ident : command

@[command_elab substituteName]
def elabSubstitution : CommandElab := fun stx => do
  let s ← resolveGlobalConstNoOverload stx[1]
  let t ← resolveGlobalConstNoOverload stx[3]
  registerPair s t

@[command_elab transferLemma]
def elabTransfer : CommandElab := fun stx => do
  let s ← resolveGlobalConstNoOverload stx[1]
  transferDecl s ((←getCurrNamespace) ++ stx[3].getId)

end OAI.Geometry.Skein.TangleMovie.RegularEndTransfer
