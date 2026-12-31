module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TokenSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict.Club

/-!
# Positive reflection tactic
-/

@[expose] public section

noncomputable section

open Set Function Filter Cardinal

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict

open scoped Ac
open Token

variable {R : Arith}

theorem rangesObj {s : Side} : Ranges fun (D : Set R.Token) x => Token.obj s x ∈ D :=
  Ranges.token (by intro _ _ e; cases e; rfl)

theorem arrInj {s : Side} {X Y : s.cat R} :
    Injective (@Token.arr R s X Y) := by intro _ _ e; cases e; rfl

theorem rangesArr {s : Side} {X Y : s.cat R} :
    Ranges fun D (f : Mor X Y) => Token.arr s f ∈ D :=
  Ranges.token arrInj

theorem sideSize : #Side ≤ 𝔠 := (mk_le_aleph0 ..).trans aleph0_lt_continuum.le

/- Walk the logical connectives under Reflects. Leaves obligations such
as more specialized guards (Ranges) or cardinal bounds. -/

open Lean Meta Elab Tactic

private meta partial def walk (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let go (n : Name) := g.apply (mkConst n)
  match t.getAppFn.constName? with
  | some ``Reflects =>
    let p := t.appArg!
    let step ←
      if p.isLambda && !p.bindingBody!.hasLooseBVars then pure ``Reflects.const
      else withLocalDeclD `D (← whnf (← inferType p)).bindingDomain! fun d => do
        let b := (mkApp p d).headBeta
        if b.isAppOf ``And then return ``Reflects.both
        if b.isAppOf ``Exists then return ``Reflects.ex
        if b.isForall then
          if ← isProp b.bindingDomain! then return ``Reflects.premise
          let body := b.bindingBody!
          if body.isAppOf ``Iff then return ``Reflects.guard_iff
          if body.isForall && body.bindingDomain!.containsFVar d.fvarId! then
            return ``Reflects.guard
          return ``Reflects.small
        return ``Reflects.memorial
    -- Unknown atoms: leave to caller.
    let some gs ← observing? (go step) | return [g]
    gs.flatMapM walk
  | some ``Ranges =>
    ((go ``rangesObj) <|> (go ``rangesArr)) <|> pure [g]
  | some ``LE.le => go ``sideSize <|> pure [g]
  | _ =>
    if t.isForall then walk (← g.intro1P).2
    else return [g]

elab "ec_reflect" : tactic => liftMetaTactic fun g => withReducible (walk g)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Restrict
