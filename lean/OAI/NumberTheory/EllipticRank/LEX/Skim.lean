module

public import OAI.NumberTheory.EllipticRank.LEX.Stamp

/-! Tactics and lemmas for manipulating explicit tests.
No native proof generation; builds ordinary Lean terms of applications. -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P : Ports} {Ω A : Type} {T U : Test P Ω} {d : ℝ}

lemma on_floor (T : Test P Ω) : 0 ≤ T := nonneg

lemma both {X : Test P Ω} (l : T ≤ X) (r : U ≤ X) : T + U ≤ X :=
  add_le.mpr ⟨l,r⟩

lemma subleft (X : Test P Ω) (l : T ≤ U) : T ≤ U + X := l.trans fst_le
lemma subright (X : Test P Ω) (l : T ≤ U) : T ≤ X + U := l.trans snd_le

lemma subtap {f : Ω → A} {e} (r : exact e f ≤ T) (l : d ≤ e) :
    exact d f ≤ T :=
  (exact_mono l).trans r

lemma tap_add [Add A] {f g : Ω → A}
    (l : exact d f ≤ T) (r : exact d g ≤ T) :
    exact d (f + g) ≤ T :=
  exact_le.mpr fun _ _ a => congrArg₂ (· + ·) (a.eq l) (a.eq r)

lemma tap_sub [Sub A] {f g : Ω → A}
    (l : exact d f ≤ T) (r : exact d g ≤ T) :
    exact d (f - g) ≤ T :=
  exact_le.mpr fun _ _ a => congrArg₂ (· - ·) (a.eq l) (a.eq r)

section
variable [AddCommGroup A]

lemma tap_of_add (g : Ω → A) {f}
    (l : exact d (f + g) ≤ T) (r : exact d g ≤ T) : exact d f ≤ T := by
  simpa using tap_sub l r

lemma tap_of_sum (f : Ω → A) {g}
    (l : exact d (f + g) ≤ T) (r : exact d f ≤ T) : exact d g ≤ T := by
  rw [add_comm] at l
  exact tap_of_add _ l r

lemma tap_of_sub (g : Ω → A) {f}
    (l : exact d (f - g) ≤ T) (r : exact d g ≤ T) : exact d f ≤ T := by
  simpa using tap_add l r

end

lemma Stitch.retain {X : Test P Ω} {Y : DeskTheory.Exact Ω}
    (l : T ≤ X) (r : T.solid.stamp 0 ≤ Y) : Stitch X Y T :=
  (show Stitch T (T.solid.stamp 0) T by simpa using stitch_dil T 1 0).up l r

lemma Stitch.retain_plain {X Y A : DeskTheory.Exact Ω}
    (l : A ≤ X) (r : A.stamp 0 ≤ Y) : Stitch X Y A :=
  retain l (by simpa)

end OAI.NumberTheory.RankCircuits.Flow.Test

public meta section

namespace OAI.NumberTheory.RankCircuits.Flow.Test.Skim
open Lean Meta Elab Tactic

/-- Children at an addition node; looks through local lets and abbrevs. -/
partial def kids (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let x ← whnfCore e.consumeMData
  if x.isAppOfArity ``HAdd.hAdd 6 || x.isAppOfArity ``Add.add 4 then
    return some (x.appFn!.appArg!, x.appArg!)
  if let some y ← unfoldDefinition? x then kids y else return none

partial def tap? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let x ← whnfCore e.consumeMData
  if x.isAppOfArity ``Test.exact 5 then
    return some (x.appFn!.appArg!, x.appArg!)
  if let some y ← unfoldDefinition? x then tap? y else return none

/-- Find an additive component `p` of `t` matching predicate and
prove `p ≤ t`. Rightmost match first. -/
partial def find? (t : Expr) (pred : Expr → MetaM Bool) :
    MetaM (Option (Expr × Expr)) := do
  if ← pred t then return some (t, ← mkAppM ``le_refl #[t])
  if let some (l,r) ← kids t then
    if let some (p,e) ← find? r pred then return some (p, ← mkAppM ``subright #[l,e])
    if let some (p,e) ← find? l pred then return some (p, ← mkAppM ``subleft #[r,e])
  return none

def findTap? (t f : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (p,e) ← find? t (fun u => do
    let some (_,g) ← tap? u | return false
    isDefEq f g) | return none
  let some (d,_) ← tap? p | return none
  return some (d,e)

/-- Prove mere containment up to tapping deeper; return side goals. -/
partial def prove (l t : Expr) : MetaM (Expr × List MVarId) := do
  if let some (_,e) ← find? t (isDefEq l) then return (e,[])

  if let some (a,b) ← kids l then
    let (e,r) ← prove a t
    let (f,s) ← prove b t
    return (← mkAppM ``both #[e,f], r ++ s)
  if let some (d,f) ← tap? l then
    if let some (u,e) ← findTap? t f then
      let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[d,u])
      return (← mkAppM ``subtap #[e,g], [g.mvarId!])
  let z ← mkNumeral (← inferType l) 0
  if ← isDefEq z l then
    return (← mkAppM ``Test.on_floor #[t],[])
  throwError "skim did not find {l} in {t}"

/-- Build a stitch by accumulating exact tap depths. -/
partial def sew (x y t : Expr) : MetaM (Expr × List MVarId) := do
  if let some (a,b) ← kids t then
    let (e,r) ← sew x y a
    let (f,s) ← sew x y b
    return (← mkAppM ``Stitch.add #[e,f], r ++ s)
  if let some (d,f) ← tap? t then
    let some (u,l) ← findTap? x f | throwError "skim did not find {f} in {x}"
    let some (v,r) ← findTap? y f | throwError "skim did not find {f} in {y}"
    let g ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[d,← mkAdd u v])
    return (← mkAppM ``Stitch.tap #[u,v,l,r,g], [g.mvarId!])
  -- opaque exact test: retain if possible.

  let (l,ls) ← prove t x
  let zero ← mkNumeral (mkConst ``Real) 0
  let (r,rs) ← prove (← mkAppM ``stamp #[t,zero]) y
  return (← mkAppM ``Stitch.retain_plain #[l,r], ls ++ rs)

/-- `skim`: solve an explicit test containment or stitch
using summands up to association and order. When stitching,
for each tap finds (rightmost) matching taps and sums depths;
for an opaque summand in a purely exact stitch looks for the
left summand retained via its zero stamp on right. In containment
prefers exact matches, else seeks a matching tap.

Leaves depth inequalities to be checked.
-/
elab (name := skimTac) &"skim" : tactic =>
  liftMetaTactic fun goal => goal.withContext <| withReducibleAndInstances do
    let t ← instantiateMVars (← goal.getType)
    let (e,gs) ←
      if t.isAppOfArity ``LE.le 4 then
        prove t.appFn!.appArg! t.appArg!
      else if t.isAppOfArity ``Stitch 6 then
        sew t.appFn!.appFn!.appArg! t.appFn!.appArg! t.appArg!
      else throwError "expected test inequality or stitch"
    unless ← isDefEq (← inferType e) t do throwError "skim type mismatch"
    goal.assign e
    return gs

end OAI.NumberTheory.RankCircuits.Flow.Test.Skim
