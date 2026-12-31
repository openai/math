module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Fund
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Robust

/-!
Broad-to-narrow bounds. Broad costs, which compare whole probes, may
be tested with desk backgrounds and even a purchased passive input.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L M : Type}


variable [Finite L]
variable {c : LocalScene p N} {K J H : Kit c.s p N L}
variable {B : Set Var} {P : Policy c L} {e : Equiv.Perm Var} {S : Set (Offer c.s p N L)}
variable {d : Desk c L} {a b r : ℝ}
variable {x y : Probe c.D.data L} {z : State c.D.data L}

namespace Desk

lemma payment_one (d : Desk c L) : d.payment 1 = d.base.price := by simp [payment]

lemma payment_eq (d : Desk c L) :
    d.payment x = (d.bg * total c (x.pull d.g) d.H d.T).price := by
  unfold payment base total
  rw [mul_assoc,mul_comm _ (x.pull d.g)]

private lemma pay_le {I : Type} [Finite I] {D : ProbeData} {x y : Probe D I}
    (h : x ≤ y.shift a) (Q) :
    (Q*x).price ≤ (Q*y).price + (a : EReal) := by
  rw [← Probe.price_shift,← Probe.mul_shift]
  exact Probe.price_mono (mul_le_mul' le_rfl h)

variable [Process] [Helpers]

lemma Tests.bounded (hd : d.Tests P B K) (h : Bounded c x K J a b)
    (q : d.Open K J) :
    d.payment x + (a : EReal) ≤ (d.after J).payment x ∧
    (d.after J).payment x ≤ d.payment x + (b : EReal) := by
  obtain ⟨l,u⟩ := (h.rename d.e).bounds d.g hd.good hd.sub q hd.legal
  rw [payment_eq,payment_eq]
  refine ⟨?_,pay_le u _⟩
  rw [← Probe.price_shift,← Probe.mul_shift]
  exact Probe.price_mono (mul_le_mul' le_rfl l)

lemma Tests.through (hd : d.Tests P B K) (h : Through c 1 K x b) :
    d.payment x ≤ d.base.price + (b : EReal) := by
  have k := (h.rename d.e) d.g hd.good hd.sub hd.legal
  rw [Probe.pull_one] at k
  simp only [total,one_mul] at k
  rw [payment,base,total,mul_assoc]
  exact pay_le k _

end Desk

variable [Process] [Helpers]

lemma Fund.of_through (h : Through c 1 K x b) : Fund P B K x b :=
  fun _ hd => hd.through h

lemma Band.of_bounded (h : Bounded c 1 K J a b) (ap : Append c K J) :
    Band P B K J a b where
  source := h.source
  target := h.target
  sub := h.sub
  append := ap
  bounds hd q := by
    rw [← Desk.payment_one,← Desk.payment_one]
    exact hd.bounded h q

lemma Buy.of_charge (h : Charge c 1 K S b) (ap : Program c K S) :
    Buy P B K S b :=
  Band.of_bounded h.bounded (.add ap)

/-- Spend on a passive state after which stock is cheaper. Does not
require the allowed contexts to include passive augmentations. -/
lemma Fund.buy (h : Fund P B K z.val a) (k : Charge c z.val K S b)
    (ap : Program c K S) :
    Buy P B K S (a+b) :=
  Buy.of_bound k.good k.target (.add ap) fun d hd =>
    calc
      _ = _ := (Desk.payment_one _).symm
      _ ≤ (d.after (K.add S)).payment z.val := Desk.payment_mono z.one_le
      _ ≤ d.payment z.val + (b : EReal) := (hd.bounded k.bounded .add).2
      _ ≤ _ := by rw [EReal.coe_add,← add_assoc]; exact add_le_add (h d hd) le_rfl

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
