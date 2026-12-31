module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Fare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Run.Station
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Wedge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Receipt

/-!
Station price.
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

open _root_.MeasureTheory

variable (B : ℝ)

include x in
lemma center (i s j) (b : ℝ) :
    centerIncrement (port r n B (i,s,j)) 0 b =
      wedge (r.lo s) (r.hi s) (r.d i s j - B) (r.span n) b := by
  refine centerIncrement_eq_wedge x.long.span.le ?_ _
  cases s <;> simp [port,depth,Config.lo,Config.hi,sub_eq_add_neg]

include x in
lemma price_port (i s j) :
    cutPrice c.frame (port r n B (i,s,j)) +
        centerIncrement (port r n B (i,s,j)) 0 (r.d i s j - B) =
      r.span n * Config.stripRate r.near r.far c.frame.m s := by
  rw [Config.stripRate,mul_add]
  apply congrArg₂ (· + ·)
  · rw [cutPrice,x.hi,x.lo,show r.span n - -r.span n = r.span n * 2 by ring]
    dsimp only [port]
    rw [show _ - _ = r.span n * (r.near + r.far) by ring, mul_left_comm (c.frame.m : ℝ),
      mul_div_mul_left _ _ x.long.span.ne', mul_assoc]
  · rw [x.center B, wedge,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [sub_self,zero_sub,← mul_neg,posPart_def,mul_max_of_nonneg _ _ x.long.span.le,mul_zero]
    cases s
    · simp only [Config.lo,Config.hi, Bool.false_eq_true, ite_false]
      rw [max_comm (-r.far-z.im)]; ring_nf
    · rfl

variable [Nontrivial N] [Process] [Helpers] [StripAPI] [GateAPI]

lemma price_strip : (x.strip B).cost c = r.stripRent c.frame.m n := by
  rw [(x.strip_good B).cost_eq, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type,Config.stripRent]
  simp only [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun j _ => x.price_port B i s j

lemma price_station :
    bill c (x.station B) .one = (r.index a c L).val.shift (r.rent c.frame.m n) := by
  rw [station, ((x.strip_good B).bounded c 1 x.good (x.fresh B)).receipt,
    x.cost, x.price_strip, Probe.shift_shift, ← EReal.coe_add]
  rfl

end Run

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
