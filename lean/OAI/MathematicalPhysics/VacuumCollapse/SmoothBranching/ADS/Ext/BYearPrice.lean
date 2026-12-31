module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Arithmetic with single-year prices

* `yearprice [h₁,...]`: like `eprice`, with extra rules on `Year`.
* `yearzprice [h₁,...]`: like `ezprice`, with the same extra rules.

In particular these combine the menu slots and **page width fees**, useful
for planning leases, checking angular movement. The additional rules:

* `y.x` positive.
* `y.width`: bounds and gaps for literal indices in a page.
* `y.p j`: rigid (put uniformly as `y.p j` or under abbreviations like
  `y.P`/`y.cheap`); gets coarse upper and lower bounds in terms of slots.

Everything is heuristic; in particular the versatility of the LP solver
comes with some overhead. Consider also cheaper tactics where applicable,
such as `widthprice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

open Ultra Ultra.Auction ZoomCalc

namespace YearPrice
variable [Request] [Design] [Forecast]

set_option exponentiation.threshold 4096 in
public theorem p_bounds (y : Year) (j : Year.Rank) :
    y.f * y.menu.v 234.5 ≤ y.p j ∧
    y.p j ≤ y.f * y.menu.v 234.5 * c 100 := by
  have h : 0 ≤ y.f * y.menu.v 234.5 :=
    mul_nonneg y.f_pos.le (Nat.cast_nonneg _)
  constructor
  · exact le_mul_of_one_le_right h (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  · refine mul_le_mul_of_nonneg_left ?_ h
    have n : ((10 : ℕ) ^ 32)^j.val ≤ c 100 :=
      calc
        _ ≤ (10^32)^32 := Nat.pow_le_pow_right (by decide) j.isLt.le
        _ ≤ _ := le_trans (by decide) ((Slot.base_step _).le.trans (c_start (by decide)))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr n

public theorem gap (y : Year) (p : Year.Page) (i j : ℕ)
    (h : decide (i < j ∧ i < 1048575) = true) :
    y.width p i * c 110 ≤ y.width p j :=
  y.width_gap p i j (of_decide_eq_true h).1 (of_decide_eq_true h).2

meta section
open Lean

/- Collect neighboring indices as in WidthPrice, here with full slot gap. -/

def hints (p : Problem) : Array Expr := Id.run do
  let mut years := #[]
  let mut pages := #[]
  let mut widths : List (Expr × Nat) := []
  let mut out := #[]
  for t in p.tokens do
    let e := t.body
    if e.hasLooseBVars then continue
    let width := e.isAppOfArity ``Year.width 6
    let price := e.isAppOfArity ``Year.p 5
    if !width && !price && !(e.isAppOfArity ``Year.x 4) then continue
    let args := e.getAppArgs
    let year := args.extract 0 4
    if !years.contains year then
      years := years.push year
      out := out.push (mkAppN (mkConst ``Year.pos) year)
    if price then out := out.push (mkAppN (mkConst ``p_bounds) args)
    if width then
      out := out.push (mkAppN (mkConst ``Year.width_bounds) args)
      if let some n := e.appArg!.nat? then
        let page := e.appFn!
        if !pages.contains page then pages := pages.push page
        widths := (page,n) :: widths
  for page in pages do
    let ns := widths.filterMap (fun w => if w.1 == page then some w.2 else none)
    let ns := ns.mergeSort
    for (a,b) in ns.zip (ns.drop 1) do
      if a < b && a < 1048575 then
        let proof := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
        let args := page.getAppArgs ++ #[mkNatLit a, mkNatLit b, proof]
        out := out.push (mkAppN (mkConst ``gap) args)
  return out

end
end YearPrice

public meta section

def yearPriceOptions : Auction.Options :=
  { menuPriceOptions with
    rigid := fun n => n == ``Year.p || menuPriceOptions.rigid n
    backend := fun p => do menuPriceOptions.backend (← p.add (YearPrice.hints p)) }

/-- Like `eprice`, with single-year rules. -/
scoped elab &"yearprice" "[" hs:term,* "]" : tactic => evalWith yearPriceOptions hs.getElems

/-- Like `ezprice`, with single-year rules. -/
scoped elab &"yearzprice" a:ZPrice.args : tactic => ZPrice.evalWith yearPriceOptions a

end

variable [Request] [Design] [Forecast] (y : Year) (j : Year.Rank)

example : y.B0 ≤ y.aim j 20 := by yearprice []

example : y.aim j 150000 + y.steps * y.step < y.aim j 150001 := by yearprice []

example : y.Bwave < y.p j := by yearprice []

example : y.P j < y.cap := by yearprice []

example : 24 * y.p j + y.x * c 157 + y.f * y.menu.v 222 < 52 * y.p j / 2 := by yearprice []

example [Zoom] (f g : K) (hf : Price (y.aim j 20) f)
    (hg : Price (-y.aim j 10) g) : High y.x (f*g) := by yearzprice [hf,hg]

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
