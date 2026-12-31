module

public import OAI.NumberTheory.Langlands.LedgerProject
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Offer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatRankCC

/-! # Companion agreements attached to any return -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open ScorePair Ledger Arith

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
    {B : Base} [B.R.Full] [HaveCanSpec]
    {k : ℕ} {m : o.Axes} {W : o.Width} {r : ℝ}
    {Y : B.R.Bundle} {p : ScorePair (M.Slab (T.K k) m W) Y.Cut}
    (e : M.Return B k m W r Y p)
    (n : ℕ) (v : FinPlace (T.K n))

include e
local notation "X" => tape (T.K k) m W
local notation "S" => M.ar n
local notation "c" => (B.place (T.K n) v.toPlace)

theorem Return.send_eq_iff [Win.RoomAPI] {x y x' y'} (hx : p.rel x y) (hx' : p.rel x' y') :
    let Q := ((S).rooms (M.shift n) v X).prism
    let U := (c).canSpec.prism Y
    Q.send x = Q.send x' ↔ U.send y = U.send y' := by
  have : ((B.pal (T.K n)).spec v).Good := HaveCanSpec.good c
  exact (e.resonant n).send_eq_iff v ((S).rooms (M.shift n) v X) hx hx'

theorem Return.above {u w} (h : p.cut u w) :
    (p.above h).Costs (aftCost ((S).d X) u) (aftCost Y.d w) ∧
    (p.above h).Bills (over ((S).prefixVista v X) u).bill
      (fun y b => (over ((c).canSpec.prefixVista Y) w).bill y b / (c).weight) := by
  have : ((B.pal (T.K n)).spec v).Good := HaveCanSpec.good c
  exact ⟨(e.resonant n).aft_costs h,(e.resonant n).aft_bills h v⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
