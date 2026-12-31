module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Price arithmetic with pen fees

`penprice`: like `zprice`, taking the gaps in `Key.w` into account.
Use syntactically consistent widths, literal indices, key not depending
on the ultrafilter index.

`withKeyHints` can also be used programmatically with other variants of
the price tactic.

Recall `zprice` builds in the slot-supporting variant of `price`, as well
as valuations syntax. If only reasoning about **linear real arithmetic**
including `Key.w`, the lighter tactic here is `penfee` (`aprice` with
key support).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false

open Ultra ZoomCalc

namespace FeeTac

public section

theorem gap (k : Key) (i j : ℕ) (h : decide (i < j ∧ i < 1048575) = true) :
    (10 ^ 100) * k.w i ≤ k.w j :=
  k.gap i j (of_decide_eq_true h).1 (of_decide_eq_true h).2

theorem step (k : Key) (i j : ℕ) (h : decide (i < j) = true) :
    k.w i ≤ k.w j :=
  k.mono (of_decide_eq_true h).le

theorem tie (k : Key) (i j : ℕ) (h : decide (i = j) = true) :
    k.w i = k.w j :=
  of_decide_eq_true h ▸ rfl

end

meta section

open Lean Meta

/-- Read literal indices only. -/
private def index? (e : Expr) : MetaM (Option Nat) := do
  let x := e.consumeMData
  let val :=
    if x.isAppOfArity ``OfNat.ofNat 3 then x.appFn!.appArg!.consumeMData.rawNatLit?
    else x.rawNatLit?
  let some v := val | return none
  if v > 2^30 then return none
  if ← withTransparency .all (Auction.fitsDefEq e (mkRawNatLit v)) then
    return some v
  return none

/-- Inspect opaque tokens. Group by key syntactically. To reduce calls into
the price solver we ask for gaps just between consecutive slots found. -/
def hints (p : Auction.Problem) : MetaM (Array Expr) := do
  let mut hs := #[]
  let mut candidates := #[]
  for t in p.tokens do
    if !t.body.isAppOfArity ``Key.w 2 || t.body.hasLooseBVars then continue
    let k := t.body.appFn!.appArg!
    let e := t.body.appArg!
    if let some v ← index? e then
      candidates := candidates.push (v, k, e)
    else
      hs := hs.push (pos k e)
  let mut prev : Std.HashMap Expr (Nat × Expr) := {}
  for (j,k,f) in candidates.mergeSort (fun x y => x.1 ≤ y.1) do
    if let some (i,e) := prev[k]? then
      if e != f then
        let th := if i == j then ``tie else if i < 1048575 then ``gap else ``step
        hs := hs.push (mkApp4 (mkConst th) k e f (mkConst ``Grow.rflTrue))
    else
      hs := hs.push (pos k f)
    prev := prev.insert k (j,f)
  return hs
where pos k e := mkApp2 (mkConst ``Key.pos) k e

end
end FeeTac

public meta section

/-- Extend an auction backend with key fee support. Keep indices literal
and spelling of the key consistent. -/
def withKeyHints (o : Auction.Options) : Auction.Options where
  toSettings := { o.toSettings with rigid := fun n => n == ``Key.w || o.rigid n }
  backend p := do
    o.backend (← p.add (← FeeTac.hints p))

end

public section

/-- Like `zprice`, with key fee support. -/
scoped elab &"penprice" a:ZPrice.args : tactic => ZPrice.evalWith (withKeyHints priceOptions) a

/-- Like `aprice`, with key fee support. -/
scoped elab &"penfee" "[" hs:term,* "]" : tactic => Auction.evalWith (withKeyHints {}) hs.getElems

example (k : Key) :
    10^9 * (k.w 5000 + k.w 100000) + 10^9 * k.w 40 < k.w 110000 := by
  penfee []

example [Zoom] (k : Key) (x y z : KC)
    (hx : Price (-k.w 101000) x)
    (hy : Price (k.w 103000) y)
    (hz : Price (-k.w 101500) z) :
    High (k.w 102000) (y * (x - z)) := by
  penprice [hx, hy, hz]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
