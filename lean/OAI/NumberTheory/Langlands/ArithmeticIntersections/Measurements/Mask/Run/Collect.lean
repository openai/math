module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Soak
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Rent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Profit

/-!
Collecting the refund after central upgrades.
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

/-- Improved central requests. -/
def harvest : Set (Offer c.s p N L) :=
  ⋃ k : Slot I J, full c.frame (0,0) (x.U k.1 k.2.1 k.2.2) 0

def boost (B : ℝ) : Pad (Slot I J) :=
  {x.strip B with center := fun _ => 0}

variable {B : ℝ}

lemma boost_good (h : r.Tall B n) : (x.boost B).Good where
  portGood := (x.strip_good B).portGood
  active := (x.strip_good B).active
  row := (x.strip_good B).row
  center k := h k.1 k.2.1 k.2.2

lemma boost_fresh : (x.boost B).Fresh x.core := x.fresh B

variable [Nontrivial N] [Process] [Helpers] [StripAPI] [GateAPI]

lemma boost_cost (h : r.Tall B n) :
    (x.boost B).cost c = r.stripRent c.frame.m n + r.profit B n := by
  rw [← x.price_strip B, ← sub_eq_iff_eq_add', (x.boost_good h).cost_eq,
    (x.strip_good B).cost_eq,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    ← Finset.sum_sub_distrib,Fintype.sum_prod_type]
  unfold Config.profit
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [boost,strip,depth,add_sub_add_left_eq_sub,x.center B]
lemma collect (h : r.Tall B n) :
    (1 : Probe c.D.data L).shift (↑(r.rent c.frame.m n + r.profit B n)) ≤
      bill c ((x.soaked B).add x.harvest) .one := by
  refine le_trans (b := bill c ((x.boost B).over c x.core) .one) ?_ (bill_mono rfl ?_)
  · rw [((x.boost_good h).bounded c 1 x.good x.boost_fresh).receipt,
      x.boost_cost h,x.cost,Probe.shift_shift,← EReal.coe_add, ← add_assoc]
    exact Probe.shift_mono (State.one_le _) le_rfl
  · rintro _ (ha|ha)
    · exact .inl (.inl (.inl ha))
    · exact .inr ha

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
