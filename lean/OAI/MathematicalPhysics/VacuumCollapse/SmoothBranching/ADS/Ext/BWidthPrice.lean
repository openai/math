module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Arithmetic with widths on a page

`widthprice [h₁, ...]`: like `zprice`, including the valuation rules,
but **without** the backend slot rules (so the real arithmetic is
like `aprice`). Instead, knows:

* `Year.width` values are positive;
* they grow by factors ≥ `10^64` within one page.

Use consistent syntax for the year and page, literal indices
below `1048576`, and no dependence in these widths on the ultra-index.

`widthPriceOptions` can be used to extend other backends.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

open Ultra Ultra.Auction ZoomCalc

namespace WidthPrice

section
variable [Request] [Design] [Forecast]

set_option exponentiation.threshold 4096 in
public theorem gap (y : Year) (p : Year.Page) (i j : ℕ)
    (h : decide (i < j ∧ i < 1048575) = true) :
    y.width p i * 10^64 ≤ y.width p j := by
  have hb : (10 ^ 64 : ℕ) ≤ c 110 :=
    le_trans (by decide) ((Slot.base_step Request.k).le.trans (c_start (by decide)))
  obtain ⟨hi,hj⟩ := of_decide_eq_true h
  apply le_trans _ (y.width_gap p i j hi hj)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (y.width_pos p i).le

end

meta section
open Lean

def hints (p : Problem) : Array Expr := Id.run do
  let mut hs := #[]
  let mut groups : Array (Expr × Array Nat) := #[]
  for t in p.tokens do
    if t.body.hasLooseBVars || !(t.body.isAppOfArity ``Year.width 6) then continue
    hs := hs.push (mkAppN (mkConst ``Year.width_pos) t.body.getAppArgs)
    let page := t.body.appFn!
    let i := t.body.appArg!
    if let some n := i.nat? then
      if let some idx := groups.findIdx? (·.1 == page) then
        groups := groups.modify idx fun g => (g.1, g.2.push n)
      else
        groups := groups.push (page, #[n])
  for (page, indices) in groups do
    let mut prev := none
    for n in indices.qsort do
      if let some m := prev then
        if m < n && m < 1048575 then
          let h := mkAppN (mkConst ``gap) page.getAppArgs
          let rfl := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
          hs := hs.push (mkApp3 h (mkNatLit m) (mkNatLit n) rfl)
      prev := some n
  return hs

end
end WidthPrice

public meta section

def widthPriceOptions (o : Auction.Options := {}) : Auction.Options :=
  { o with backend := fun p => do o.backend (← p.add (WidthPrice.hints p)) }

/-- Like `zprice` but with single-page `Year.width` rules instead of slot handling. -/
scoped elab &"widthprice" a:ZPrice.args : tactic => ZPrice.evalWith (widthPriceOptions {}) a

end

example [Zoom] [Request] [Design] [Forecast] (y : Year) (j : Year.Rank)
    (k : K) (h : Price (y.aim j 6000 / 100) k) :
    High (y.aim j 5000 + y.aim j 3000) k := by
  widthprice [h]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
