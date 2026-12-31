module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Launch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Rent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Match
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Probe.AsymLE

/-!
Net price of the realization and a fresh incarnation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

namespace Run

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}
variable [Fintype I] [Fintype J] [Fintype W] [Finite L]
variable {r : Config I J W} {t : Tape I L (QpBar p)} {a : Apt N}
variable {c : LocalScene p N} {m n : ℕ} (x : Run r t a c m n)

def fare (_x : Run r t a c m n) := r.fare c.frame.m n
def net := (bill c x.kit .one).shift (-(x.fare) : ℝ)

variable [Engine] [Nontrivial N]

omit [Nontrivial N] in
lemma net_eq (y : Run r t a c m n) : x.net = y.net := by
  unfold net fare
  rw [← x.match_bill,← y.match_bill]

/-- No station oscillator in the given kit. -/
def Clean (K : Kit c.s p N L) : Prop :=
  Disjoint K.osc.dom (x.station 0).osc.dom

include x in
lemma fresh_copy (K : Kit c.s p N L) :
    ∃ y : Run r t a c m n, y.Clean K := by
  obtain ⟨e,he⟩ := Pad.exists_names (Wire I J) K.osc.dom
  obtain ⟨y,hy⟩ := launch x.hr x.ht a c m x.long e
  refine ⟨y,Finset.disjoint_left.mpr fun o ho hs => ?_⟩
  rw [station_dom,hy] at hs
  obtain ⟨w,rfl⟩ := hs
  exact he w ho

omit [Nontrivial N] in
lemma net_index : x.net * (r.index a c L).val = x.net := by
  rw [net, mul_comm,Probe.mul_shift,Config.index, absorb_slates x.kit_good Stamp.legal_one
    (x.stock.ge.trans ((x.core_station 0).trans x.station_kit).stock)]

variable {x} {K : Kit c.s p N L} {P : Probe c.D.data L}

omit [Engine] [Nontrivial N] in
lemma Clean.compat (h : x.Clean K) : K.Compat (x.station 0) :=
  (Kit.empty_apart.mpr h).compat Kit.empty_sub Kit.empty_sub

lemma Clean.payoff (h : x.Clean K) (hg : K.Good) {b : ℝ}
    (hc : Charge c P (K.union (x.station 0)) x.dry (r.maskFee + b)) :
    total c P K .one * x.net ≤
      (total c P K .one * (r.index a c L).val).shift b := by
  have hk := hc.local_bound Stamp.legal_one
  have h' : Disjoint K.osc.dom x.kit.osc.dom := h
  rw [← Kit.union_add, ← kit, total_union_one hg x.kit_good h' Stamp.legal_one,
    total_union_one hg (x.station_good 0) h Stamp.legal_one, x.price_station,
    Probe.mul_shift,Probe.shift_shift] at hk
  rw [net,Probe.mul_shift,Probe.shift_le_iff,Probe.shift_shift]
  rw [← EReal.coe_neg,neg_neg, add_comm (b:EReal),← EReal.coe_add,fare,Config.fare,add_assoc]
  rwa [← EReal.coe_add] at hk

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
