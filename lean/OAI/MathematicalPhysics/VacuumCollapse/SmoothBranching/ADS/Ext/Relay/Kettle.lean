module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCove
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Pier

/-!
# Laps between chambers

See `kettle` tactic below: wrapper translating halo notions for use
with the `kshore` solver.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Kettle

set_option autoImplicit false

public section

open Ultra ZoomCalc Room D.Geo Room.Zones Room.Polaris

open scoped D.Geo.Shore

theorem standard [Zoom] (x y : K) : LEstd x y ↔ Lap 1 x y := by
  constructor
  · intro h s hs
    rw [abs_one, mul_one]
    by_contra hn
    apply h
    exact ⟨s, hs, by kshore [hn]⟩
  · rintro h ⟨s, hs, hx⟩
    kshore [hs, hx, h]

theorem cap [Zoom] (x : K) (a : ℝ) : capped x a ↔ Lap 1 x (K.real a) := by
  constructor
  · intro h s hs
    rw [abs_one, mul_one]
    kshore [h (a + s) (lt_add_of_pos_right _ hs)]
  · intro h s hs
    kshore [h, hs]

theorem logic_if {p r q s : Prop} (a : p ↔ r) (b : q ↔ s) :
    (p → q) ↔ ¬ r ∨ s := by
  rw [a, b, imp_iff_not_or]

theorem logic_iff {p r q s : Prop} (a : p ↔ r) (b : q ↔ s) :
    (p ↔ q) ↔ (¬ r ∨ s) ∧ (¬ s ∨ r) := by
  rw [a, b, ← imp_iff_not_or, ← imp_iff_not_or]
  exact iff_iff_implies_and_implies

meta section
open Lean Meta Elab Tactic

private def both (name : Name) (p q : Expr)
    (h k : Expr × Expr) : MetaM (Expr × Expr) := do
  let pf := mkAppN (mkConst name) #[p, h.1, q, k.1, h.2, k.2]
  let some (_, out) := (← inferType pf).iff? | throwError "internal: expected iff"
  return (out, pf)

/-- Logic preprocessing: recurse on propositional operations, stopping at
laps and comparisons. -/
private partial def prepare (p : Expr) : MetaM (Expr × Expr) := withIncRecDepth do
  checkSystem "kettle"
  let p := p.headBeta.consumeMData
  if p.isAppOfArity ``capped 3 then return ← applyIff ``cap p
  if p.isAppOfArity ``LEstd 3 then return ← applyIff ``standard p
  if let some (x, y) := p.and? then
    return ← both ``and_congr x y (← prepare x) (← prepare y)
  if let some (x, y) := p.app2? ``Or then
    return ← both ``or_congr x y (← prepare x) (← prepare y)
  if let some x := p.not? then
    let (y, h) ← prepare x
    return (mkNot y, mkAppN (mkConst ``not_congr) #[x, y, h])
  if let some (x, y) := p.iff? then
    return ← both ``logic_iff x y (← prepare x) (← prepare y)
  if let .forallE _ x y _ := p then
    if !y.hasLooseBVars && (← isProp x) then
      return ← both ``logic_if x y (← prepare x) (← prepare y)
    throwError "expected logic: {p}"
  if [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Eq, ``Ne, ``Lap, ``LapEq, ``AtLeast, ``False].any p.isAppOf then
    return (p, mkApp (mkConst ``Iff.refl) p)
  let q ← whnfCore p
  if p != q then return ← prepare q
  if let some q ← unfoldDefinition? p then return ← prepare q
  throwError "unsupported proposition: {p}"
where
  applyIff (n : Name) (p : Expr) : MetaM (Expr × Expr) := do
    let pf := mkAppN (mkConst n) p.getAppArgs
    let some (_, out) := (← inferType pf).iff? | throwError "internal: expected iff"
    return (out, pf)

private def steep (h : Expr) : MetaM Expr := do
  let p ← instantiateMVars (← inferType h)
  if !(← isProp p) then return h
  if p.isAppOfArity ``High 4 then
    return ← mkAppM ``lap_unit #[h]
  let (q, e) ← prepare p
  if q == p then return h
  return mkAppN (mkConst ``Iff.mp) #[p, q, e, h]

scoped elab "steep_lap% " t:term : term => do
  steep (← Term.elabTermAndSynthesize t none)

private partial def steepAll (t : Term) : TacticM Term := withIncRecDepth do
  checkSystem "kettle"
  if let `($a * $b) := t then
    `($(← steepAll a) * (steep_lap% $b))
  else `((steep_lap% $t))

/-- Like `kshore`, with support for `capped` and `LEstd`.

Normalizes logical structure of goal and hints (`∧`, `∨`,
`¬`, `→`, `↔`) up to laps/comparisons. Also, a hint of the
form `High 0 x` (exact syntax; `x : K`) is accepted and converted
to `LapEq 1 x 0`. Unit hints unaffected.

```lean
open Ultra ADS ADS.ZoomCalc ADS.Ext ADS.Ext.Room
open Zones Polaris
variable [Zoom]
def pocket (q : ℝ) : Set K := {x | capped (max x 0) q}

example (x : K) (s t : ℝ) (h : s < t) (k : x ∈ pocket s) : x < K.real t := by
  kettle [k,h]

example (x : K) (s t : ℝ) (h : s < t) (k : capped x s) : LEstd x (K.real t) := by
  kettle [k,h]

example (x : K) : x ∈ (pocket 2 ∩ pocket 1) ↔ capped x 1 := by kettle

example (x y : K) (h : High 0 (x-y)) : capped x 0.2 ↔ capped y 0.2 := by kettle [h]

example (x y : K) (h : x ∈ pocket 1) (f : y ∈ Set.Icc 0 1) : capped (x*y) 2 := by
  have h : capped x 1 := by kettle [h]
  kettle [h*f]
```

Heuristic; for instance, a definition may not unfold in this normalization
(or may reduce too much). May need explicit unfolding. All the limitations of
`kshore` apply. Avoid large propositional formulas, nested `↔`, expensive
definitional equalities.
-/
scoped syntax &"kettle" (" (" &"units" " := " "[" term,* "]" ")")? (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| kettle $[(units := [$us,*])]? $[[$hs,*]]?) => do
    liftMetaTactic' fun g => g.withContext do
      let p ← instantiateMVars (← g.getType)
      unless ← isProp p do throwError "expected proposition"
      let (q, e) ← prepare p
      if q == p then return g
      return ← g.replaceTargetEq q (mkAppN (mkConst ``propext) #[p, q, e])
    let hs ← ((hs.map (·.getElems)).getD #[]).mapM steepAll
    evalTactic (← `(tactic| kshore $[(units := [$us,*])]? [$hs,*]))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Kettle
