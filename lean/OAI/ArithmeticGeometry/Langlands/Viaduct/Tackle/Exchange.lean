module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Modification
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Degree.DegreeProfit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ProfitTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import Mathlib.Tactic.Ring

/-!
# The exchange rate of local gains

Assuming individual gains total to a modification degree, extract optimizer,
supermodularity and product bounds. We evaluate profit rather than integrating
to a second moment. See ret:additive convolution.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle

open NumberTheory.Langlands

open Carrier ArithmeticIntersections Arith

variable {R : Arith} [Full R] {V T : R.Bundle}

/-- Local totals g add to original degree to become the modified
degree, with a change of intercept (strike s). -/
def Exchange (g : V.Cut → ℝ) (s : ℝ) (L : Form V.gen) : Prop :=
  ∀ x : V.Cut, L.d x = V.d x + ↑(g x + s * rk x)

/-- Same change of intercept, stated against a Degree. -/
def DegreeExchange (g : V.Cut → ℝ) (s : ℝ) (D : Degree V.Cut) : Prop :=
  ∀ x : V.Cut, D x = V.d x + ↑(g x + s * rk x)

section Degree

variable {g : V.Cut → ℝ} {s : ℝ} {D : Degree V.Cut} (ex : DegreeExchange g s D)
include ex

omit [Full R] in
private lemma net_at {x : V.Cut} (hx : Paid x) (r : ℝ) :
    D.net (s+r) x = ↑(net g x - r * rk x) := by
  unfold Degree.net
  rw [ex x, hx.eq, ← EReal.coe_add, ← EReal.coe_sub]
  congr 1
  unfold net
  ring

omit [Full R] in
private lemma net_zero {x : V.Cut} (hx : Paid x) : D.net s x = net g x := by
  simpa only [add_zero, zero_mul, sub_zero] using net_at ex hx 0

private lemma net_le' {x : V.Cut} (hx : Paid x) (r : ℝ) :
    net g x - r * rk x ≤ D.profit (s+r) :=
  EReal.coe_le_coe_iff.mp <| (net_at ex hx r).symm.le.trans (D.net_le_profit ..)

private lemma hits_profit (r : ℝ) :
    ∃ x : V.Cut, Paid x ∧ net g x - r * rk x = D.profit (s+r) := by
  let x := D.hn.ge (s+r)
  have d : D.net (s+r) x = ↑(D.profit (s+r)) := D.net_hn_ge (s+r)
  have hx : Paid x := by
    refine Bundle.d_ne_bot.mp fun bad => ?_
    unfold Degree.net at d
    rw [ex x, bad, EReal.bot_add, EReal.bot_sub] at d
    exact (EReal.bot_lt_coe _).ne d
  rw [net_at ex hx] at d
  exact ⟨x, hx, EReal.coe_eq_coe_iff.mp d⟩

private lemma venue_of : Venue g where
  super {x y} hx hy := by
    have h := D.net_supermod s x y
    rw [net_zero ex hx, net_zero ex hy, net_zero ex (hx.sup hy), net_zero ex (hx.inf hy),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  wins r := by
    obtain ⟨x,hx,d⟩ := hits_profit ex r
    exact ⟨x, hx, fun _ hy => (net_le' ex hy r).trans d.ge⟩

private lemma net_le {x : V.Cut} (hx : Paid x) : net g x ≤ D.profit s := by
  simpa using net_le' ex hx 0

private lemma wins_net {x : V.Cut} (hx : Wins g 0 x) :
    net g x = D.profit s := by
  obtain ⟨y,hy,d⟩ := hits_profit ex 0
  exact (net_le ex hx.1).antisymm (by simpa using d.ge.trans (hx.2 y hy))

end Degree

variable {g : V.Cut → ℝ} {h : T.Cut → ℝ} {j : (V.tensor T).Cut → ℝ} {s t : ℝ}
  {L : Form V.gen} {M : Form T.gen}

private lemma toRep (ex : Exchange g s L) : DegreeExchange g s L.rep.degree := ex

lemma Exchange.venue (ex : Exchange g s L) : Venue g := venue_of (toRep ex)

lemma Exchange.accepts (ex : Exchange g s L) (ey : Exchange h t M)
    (ez : Exchange j (s+t) (L.tensor M)) : Accepts g h j := by
  have e : DegreeExchange j (s+t) (L.rep.tensor M.rep).degree := by
    intro x
    rw [Bundle.degree_apply, ← Bundle.d_form]
    exact ez x
  intro x y hx hy z hz
  rw [wins_net (toRep ex) hx, wins_net (toRep ey) hy]
  exact (net_le e hz).trans (L.rep.profit_tensor_le M.rep s t)

end OAI.ArithmeticGeometry.Langlands.Viaduct.Tackle
